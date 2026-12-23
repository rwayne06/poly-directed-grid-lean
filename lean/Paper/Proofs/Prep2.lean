import Paper.Statements.Prep
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Statements.Anchor
import Paper.Statements.Time
import Paper.Lib.Linkages
import Paper.Lib.Prep2
import Paper.Lib.PrelimDigraphs
import Paper.Lib.AnchorPrep1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Proofs of the claims of Sections 8.2-8.4 (`sec:prep-conn`, `sec:prep-open`, `sec:prep-closed`)

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of
`X` uses (the proof rule). Its docstring names the lines of `main.tex` and every place where the
hypotheses differ from the results that the paper's proof cites: hypotheses that the paper uses tacitly
(added) and cited results that the formal proof does not need. Helpers (general facts on lists, finite
sets, walks, subgraphs and finite product measures) are in `Paper.Lib.Prep2`.
-/

open Paper.Defs Paper.Statements MeasureTheory ProbabilityTheory


/-! ### Section 8.2 (`sec:prep-conn`): connected or independent -/

/-- Proof of `lem_prep_conn.step_1` (lines 5628-5629), from `prop_mader`: a non-empty subgraph `H` of `Ξ` with `2|E(H)| ≥ 4q₀|V(H)|` would contain a `q₀`-connected subgraph (Mader, applied to the graph `H.coe` on `V(H)`, and transported back to `Ξ`); the handshake lemma then gives a vertex of degree at most `4q₀ - 1`. -/
theorem Paper.Proofs.lem_prep_conn.step_1 (hM : Paper.Statements.prop_mader) :
    Paper.Statements.lem_prep_conn.step_1 := by
  intro V _ D I J d hst hd hno H hH
  classical
  have hq : 1 ≤ I.q0 := by have := hst.1; unfold PrepInput.q0 prepQ0; omega
  have hcardV : Fintype.card H.verts = H.verts.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hE : H.coe.edgeFinset.card = H.edgeSet.ncard := by
    rw [← Paper.Lib.Prep2.ncard_edgeSet_coe, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hpos : 0 < Fintype.card H.verts := by
    rw [hcardV]; exact Set.ncard_pos (Set.toFinite _) |>.2 hH
  have hA : 2 * H.edgeSet.ncard < 4 * I.q0 * H.verts.ncard := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨H', hH'⟩ := hM H.verts H.coe I.q0 hq hpos (by rw [hcardV, hE]; exact hcon)
    exact hno ⟨_, Paper.Lib.Prep2.isQConnected_coeSubgraph hH'⟩
  refine ⟨hA, ?_⟩
  by_contra hcon
  push Not at hcon
  have hdeg : ∀ v : H.verts, 4 * I.q0 ≤ H.coe.degree v := by
    intro v
    have h1 := hcon v.1 v.2
    have h2 : (H.neighborSet v.1).ncard = H.coe.degree v := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_congr (SimpleGraph.Subgraph.coeNeighborSetEquiv v),
        Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    omega
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H.coe
  have hle : 4 * I.q0 * Fintype.card H.verts ≤ ∑ v, H.coe.degree v := by
    calc 4 * I.q0 * Fintype.card H.verts = ∑ _v : H.verts, 4 * I.q0 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v, H.coe.degree v := Finset.sum_le_sum (fun v _ => hdeg v)
  have hle' : 4 * I.q0 * Fintype.card H.verts ≤ 2 * H.coe.edgeFinset.card :=
    le_of_le_of_eq hle (by convert hsum)
  rw [hE, hcardV] at hle'
  omega

/-- Proof of `lem_prep_conn.step_2` (lines 5630-5632), from `obs_greedy` with `d = 4q₀ - 1` (`q₀ ≥ 1`). -/
theorem Paper.Proofs.lem_prep_conn.step_2 (hG : Paper.Statements.obs_greedy) : Paper.Statements.lem_prep_conn.step_2 := by
  intro V _ D I J d hst hd hdeg
  obtain ⟨hn, hg, -⟩ := hst
  obtain ⟨-, S, hS, hcard⟩ := hG (Fin I.r) (d.Xi I) (4 * I.q0 - 1) hdeg
  refine ⟨S, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases h : a = b
    · subst h; exact (d.Xi I).irrefl hab
    · exact hS ha hb h hab
  · have hq : 1 ≤ I.q0 := by unfold PrepInput.q0 prepQ0; omega
    have : ((4 * I.q0 - 1 : ℕ) : ℝ) + 1 = 4 * (I.q0 : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, Fintype.card_fin] at hcard
    exact hcard

/-- Proof of `lem_prep_conn.step_2_param` (line 5631): `r/(4q₀) = 8q₀N_I/(4q₀) = 2N_I` by row (R3). No hypothesis: `lem_prep_size` is not needed, as `q₀ = n + g > 0` is immediate. -/
theorem Paper.Proofs.lem_prep_conn.step_2_param : Paper.Statements.lem_prep_conn.step_2_param := by
  intro n g w ℓ hn hg hw hℓ
  have hq : (0:ℝ) < prepQ0 n g := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold prepQ0; push_cast; positivity
  unfold prepR
  push_cast
  field_simp
  ring


/-! ### Section 8.3 (`sec:prep-open`): the open outcome -/

/-- Proof of `lem_prep_open_system` (lines 5647-5687), assembled from its steps 1, 2, 7 and 8, as in the paper. -/
theorem Paper.Proofs.lem_prep_open_system
    (h1 : Paper.Statements.lem_prep_open_system.step_1) (h2 : Paper.Statements.lem_prep_open_system.step_2)
    (h7 : Paper.Statements.lem_prep_open_system.step_7) (h8 : Paper.Statements.lem_prep_open_system.step_8) :
    Paper.Statements.lem_prep_open_system := by
  intro V _ D I J d hst hd ⟨Ξ', hΞ'⟩
  classical
  obtain ⟨u, hu, huv⟩ := h1 V D I J d hst hd Ξ' hΞ'
  have hos : IsOpenSetting D I J d Ξ' u := ⟨hst, hd, hΞ', hu, huv⟩
  obtain ⟨N, hN, hNS, hXX, -⟩ := h2 V D I J d Ξ' u hos
  refine ⟨N, hNS, fun h => ⟨_, (hN h).1, (hN h).2.1⟩, ?_⟩
  have h7' := h7 V D I J d Ξ' u hos
  choose C hC using h7'
  refine ⟨fun hh => if h : hh ∈ J then C hh h else ∅, hst.2.1, hst.2.2.2.2.1.1, ?_⟩
  intro ij hij
  simp only [hij, ↓reduceDIte]
  obtain ⟨hCl, hCc, hCm⟩ := hC ij hij
  refine ⟨h8 V D I J d Ξ' u hos ij hij _ hCl, ?_, hCc, ?_⟩
  · rw [(hN ij.1).2.2.2.2, (hN ij.2).2.2.2.1]; exact hCl
  · rw [hXX]; exact hCm

/-- Proof of `lem_prep_open_system.carriers` (remark at lines 5472-5473 for the proof of `lem:prep-open-system`), assembled from the same steps 1, 2, 7 and 8; step 2 also gives that every arrival precedes every departure. -/
theorem Paper.Proofs.lem_prep_open_system.carriers
    (h1 : Paper.Statements.lem_prep_open_system.step_1) (h2 : Paper.Statements.lem_prep_open_system.step_2)
    (h7 : Paper.Statements.lem_prep_open_system.step_7) (h8 : Paper.Statements.lem_prep_open_system.step_8) :
    Paper.Statements.lem_prep_open_system.carriers := by
  intro V _ D I J d hst hd ⟨Ξ', hΞ'⟩
  classical
  obtain ⟨u, hu, huv⟩ := h1 V D I J d hst hd Ξ' hΞ'
  have hos : IsOpenSetting D I J d Ξ' u := ⟨hst, hd, hΞ', hu, huv⟩
  obtain ⟨N, hN, hNS, hXX, hprec⟩ := h2 V D I J d Ξ' u hos
  refine ⟨N, hNS, fun h => ⟨_, (hN h).1, (hN h).2.1, hprec h⟩, ?_⟩
  have h7' := h7 V D I J d Ξ' u hos
  choose C hC using h7'
  refine ⟨fun hh => if h : hh ∈ J then C hh h else ∅, hst.2.1, hst.2.2.2.2.1.1, ?_⟩
  intro ij hij
  simp only [hij, ↓reduceDIte]
  obtain ⟨hCl, hCc, hCm⟩ := hC ij hij
  refine ⟨h8 V D I J d Ξ' u hos ij hij _ hCl, ?_, hCc, ?_⟩
  · rw [(hN ij.1).2.2.2.2, (hN ij.2).2.2.2.1]; exact hCl
  · rw [hXX]; exact hCm

/-- Proof of `lem_prep_open_system.step_1` (lines 5647-5648): `|V(Ξ')| > q₀ = n + g ≥ n`. No hypothesis (arithmetic). -/
theorem Paper.Proofs.lem_prep_open_system.step_1 : Paper.Statements.lem_prep_open_system.step_1 := by
  intro V _ D I J d hst hd Ξ' hΞ'
  classical
  obtain ⟨hlt, -⟩ := hΞ'
  set T := Ξ'.verts.toFinset with hT
  have hTc : T.card = Ξ'.verts.ncard := by rw [hT, Set.ncard_eq_toFinset_card']
  have hnT : I.n ≤ T.card := by
    rw [hTc]; unfold PrepInput.q0 prepQ0 at hlt; omega
  obtain ⟨s, hsT, hs⟩ := Finset.exists_subset_card_eq hnT
  refine ⟨fun h => (s.equivFin.symm (Fin.cast hs.symm h)).1, ?_, ?_⟩
  · intro a b hab
    have := Subtype.val_injective hab
    have := s.equivFin.symm.injective this
    exact Fin.cast_injective _ this
  · intro h
    have := hsT (s.equivFin.symm (Fin.cast hs.symm h)).2
    simpa [hT] using this

/-- Proof of `lem_prep_open_system.step_2` (lines 5649-5652), from `eq_prep_ear`, `par_prep_select.W_pm`, `sec_prep_ears.segments_blocks` and `sec_prep_ears.segments_disjoint`. The claim `obs_subpath.i` is not needed: reachability inside `W_{u_h}` uses its subpaths `W[x, z_h]` and `W[z_h, y]`. Tacit uses (Section 3.1 claims, hypotheses): `sec_prelim_digraphs.subpath_wd` ("within `D_h`, every arrival can reach ... `z_h`, and `z_h` can reach every departure": the subpaths `W[x, z_h]`, `W[z_h, y]` of the path `D_h` are paths from `x` to `z_h` and from `z_h` to `y`) and `sec_prelim_digraphs.path_subgraph` ("the paths `D_1,…,D_n` form a node system": a path, regarded as a subgraph, is a subgraph of `D`). -/
theorem Paper.Proofs.lem_prep_open_system.step_2 (hear : Paper.Statements.eq_prep_ear)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_prep_open_system.step_2 := by
  intro V _ D I J d Ξ' u hos
  classical
  obtain ⟨hst, hd, -, hu, -⟩ := hos
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  -- facts about the chosen segment `t`
  have hcn : ∀ t : Fin I.r, d.chosen t.val < I.ng := fun t => hsc.1 t.val t.2
  have hpath : ∀ t : Fin I.r, IsPath D (d.cseg I t.val) := fun t => ((hsb V D I J hst).2.1 _ (hcn t)).1
  have hsplit : ∀ t : Fin I.r, d.cseg I t.val = d.wminus I t.val ++ d.lightBlock I t.val ++ d.wplus I t.val :=
    fun t => (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc t.val t.2).1
  have hwne : ∀ t : Fin I.r, d.wminus I t.val ≠ [] := by
    intro t h
    have hinf := (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc t.val t.2).2.1
    have hbp := ((hsb V D I J hst).2.2.2.1 _ (hcn t) 0 (Nat.zero_le _)).1
    unfold PrepData.wminus at h
    rw [h] at hinf
    exact Paper.Lib.IsPath.ne_nil hbp (List.eq_nil_of_infix_nil hinf)
  have hnd : ∀ t : Fin I.r, (d.wminus I t.val ++ d.lightBlock I t.val ++ d.wplus I t.val).Nodup :=
    fun t => (hsplit t) ▸ (hpath t).2
  have hmemM : ∀ t : Fin I.r, ∀ v ∈ d.wminus I t.val, v ∈ d.cseg I t.val := by
    intro t v hv; rw [hsplit t]; simp [hv]
  have hmemP : ∀ t : Fin I.r, ∀ v ∈ d.wplus I t.val, v ∈ d.cseg I t.val := by
    intro t v hv; rw [hsplit t]; simp [hv]
  have harr : ∀ t : Fin I.r, ∀ v ∈ ends (d.ears t.val), v ∈ d.wminus I t.val := by
    intro t v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_ends.1 hv
    obtain ⟨x, y, -, hy, -, -, hym⟩ := hear V D I J d hst hd t.val t.2 e he
    rw [Paper.Lib.EndsAt.unique hve hy]; exact hym
  have hdep : ∀ t : Fin I.r, ∀ v ∈ starts (d.ears t.val), v ∈ d.wplus I t.val := by
    intro t v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_starts.1 hv
    obtain ⟨x, y, hx, -, -, hxm, -⟩ := hear V D I J d hst hd t.val t.2 e he
    rw [Paper.Lib.StartsAt.unique hve hx]; exact hxm
  have hprec : ∀ t : Fin I.r, ∀ x ∈ d.wminus I t.val, ∀ y ∈ d.wplus I t.val,
      Precedes (d.cseg I t.val) x y := by
    intro t x hx y hy
    rw [hsplit t]; exact Paper.Lib.Prep2.precedes_append₃ (hnd t) hx hy
  let N : NodeSystem V I.n :=
    { carrier := fun h => listGraph (d.cseg I (u h).val)
      root := fun h => (d.wminus I (u h).val).getLast (hwne (u h))
      arr := fun h => ends (d.ears (u h).val)
      dep := fun h => starts (d.ears (u h).val) }
  have hrootM : ∀ h, N.root h ∈ d.wminus I (u h).val := fun h => List.getLast_mem _
  have hrootE : ∀ h, EndsAt (d.wminus I (u h).val) (N.root h) :=
    fun h => Paper.Lib.endsAt_getLast (hwne (u h))
  -- reachability inside the carrier
  have hreach : ∀ h, ∀ x ∈ d.cseg I (u h).val, ∀ y, (x = y ∨ Precedes (d.cseg I (u h).val) x y) →
      Reachable (listGraph (d.cseg I (u h).val)) x y := by
    intro h x hx y hxy
    have hP : IsPath (listGraph (d.cseg I (u h).val)) (d.cseg I (u h).val) :=
      ⟨Paper.Lib.IsWalk.isWalk_listGraph (hpath (u h)).1, (hpath (u h)).2⟩
    exact ⟨_, Paper.Lib.IsPath.subpath hsw hP hx hxy,
      Paper.Lib.startsAt_subpath' hsw (hpath (u h)).2 hx hxy,
      Paper.Lib.endsAt_subpath' hsw (hpath (u h)).2 hx hxy⟩
  refine ⟨N, fun h => ⟨hpath (u h), rfl, hrootE h, rfl, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨by have := hst.1; omega, fun h => Paper.Lib.IsPath.listGraph_isSubgraph hps (hpath (u h)),
      fun h h' hne => ?_, fun h => ⟨?_, ?_, ?_⟩, fun h v hv => ?_, fun h v hv => ?_⟩
    · show Disjoint (listGraph (d.cseg I (u h).val)).verts (listGraph (d.cseg I (u h').val)).verts
      have hne' : (u h).val ≠ (u h').val := fun e => hne (hu (Fin.ext e))
      exact (hsd V D I J hst).1 _ (hcn (u h)) _ (hcn (u h'))
        ((hsc.2 _ (u h).2 _ (u h').2 hne').1)
    · exact List.mem_toFinset.2 (hmemM (u h) _ (hrootM h))
    · intro v hv; exact List.mem_toFinset.2 (hmemM (u h) _ (harr (u h) v hv))
    · intro v hv; exact List.mem_toFinset.2 (hmemP (u h) _ (hdep (u h) v hv))
    · have hvM := harr (u h) v hv
      apply hreach h v (hmemM (u h) _ hvM)
      by_cases hvr : v = N.root h
      · exact Or.inl hvr
      · right
        have := Paper.Lib.EndsAt.precedes (hrootE h) hvM hvr
        rw [hsplit (u h), List.append_assoc]
        exact Paper.Lib.Precedes.of_infix (List.infix_append [] _ _) this
    · exact hreach h _ (hmemM (u h) _ (hrootM h)) v
        (Or.inr (hprec (u h) _ (hrootM h) v (hdep (u h) v hv)))
  · unfold NodeSystem.XX PrepData.WW
    rw [Finset.image_biUnion]
    rfl
  · intro h x hx y hy
    exact hprec (u h) x (harr (u h) x hx) y (hdep (u h) y hy)

/-- Proof of `lem_prep_open_system.step_3` (lines 5655-5659), from `prop_menger` (in `D_U`) and `sec_prelim_digraphs.trim_linkage`. Tacit hypotheses added: `eq_prep_ear`, `par_prep_select.W_pm` and `sec_prep_ears.segments_disjoint` give `S ∩ T = ∅`, and `sec_prep_ears.ears_disjoint` (ears are paths of `D`) gives `S, T ⊆ V(D_U)`, both needed by `prop_menger` and `def:trim`. -/
theorem Paper.Proofs.lem_prep_open_system.step_3 (hmen : Paper.Statements.prop_menger)
    (htl : Paper.Statements.sec_prelim_digraphs.trim_linkage) (hear : Paper.Statements.eq_prep_ear)
    (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hed : Paper.Statements.sec_prep_ears.ears_disjoint) :
    Paper.Statements.lem_prep_open_system.step_3 := by
  intro V _ D I J d Ξ' u hos i j hi hj hij hY
  classical
  obtain ⟨hst, hd, -, -, -⟩ := hos
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  set S := starts (d.ears i.val) with hS
  set T := ends (d.ears j.val) with hT
  set W := d.WW I (Finset.univ.image u) with hW
  set DU := D.deleteVerts (W \ (S ∪ T)) with hDU
  -- `S` and `T` are disjoint
  have hsplit : ∀ t : Fin I.r, d.cseg I t.val = d.wminus I t.val ++ d.lightBlock I t.val ++ d.wplus I t.val :=
    fun t => (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc t.val t.2).1
  have hSW : ∀ v ∈ S, v ∈ d.cseg I i.val := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_starts.1 hv
    obtain ⟨x, y, hx, -, -, hxm, -⟩ := hear V D I J d hst hd i.val i.2 e he
    rw [Paper.Lib.StartsAt.unique hve hx, hsplit i]; simp [hxm]
  have hTW : ∀ v ∈ T, v ∈ d.cseg I j.val := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_ends.1 hv
    obtain ⟨x, y, -, hy, -, -, hym⟩ := hear V D I J d hst hd j.val j.2 e he
    rw [Paper.Lib.EndsAt.unique hve hy, hsplit j]; simp [hym]
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hsegd := (hsd V D I J hst).1 _ (hsc.1 _ i.2) _ (hsc.1 _ j.2) (hsc.2 _ i.2 _ j.2 hij').1
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    exact Finset.disjoint_left.1 hsegd (List.mem_toFinset.2 (hSW v hvS)) (List.mem_toFinset.2 (hTW v hvT))
  -- `S, T ⊆ V(D_U)`
  have hSD : S ⊆ DU.verts := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_starts.1 hv
    have hvD : v ∈ D.verts :=
      Paper.Lib.IsPath.mem_verts ((hed V D I J d hst hd i.val i.2).1 e he) (Paper.Lib.StartsAt.mem hve)
    rw [hDU, Paper.Lib.Digraph.deleteVerts_verts]
    simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
    exact ⟨hvD, fun _ => Or.inl hv⟩
  have hTD : T ⊆ DU.verts := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_ends.1 hv
    have hvD : v ∈ D.verts :=
      Paper.Lib.IsPath.mem_verts ((hed V D I J d hst hd j.val j.2).1 e he) (Paper.Lib.EndsAt.mem hve)
    rw [hDU, Paper.Lib.Digraph.deleteVerts_verts]
    simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not]
    exact ⟨hvD, fun _ => Or.inr hv⟩
  -- Menger
  obtain ⟨R, hR, hRc⟩ := (hmen V DU S T I.g hSD hTD).2 (by
    intro Z _ hZ
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨Q, hQ, hQST⟩ := hY Z hlt
    exact hZ Q hQ hQST)
  obtain ⟨hL, hLc, hLm⟩ := htl V DU S T R hST hR
  refine ⟨R, hR, hRc, hL, by rw [hLc, hRc], hLm, ?_⟩
  intro Q hQ v hv hvW
  apply hLm Q hQ v hv
  have hvDU : v ∈ DU.verts := Paper.Lib.IsPath.mem_verts (hL.1.1 Q hQ) hv
  rw [hDU, Paper.Lib.Digraph.deleteVerts_verts] at hvDU
  simp only [Finset.mem_sdiff, Finset.mem_union, not_and, not_not] at hvDU
  exact Finset.mem_union.2 (hvDU.2 hvW)

/-- Proof of `lem_prep_open_system.step_4` (lines 5661-5664), from `sec_prep_ears.segments_disjoint` (each vertex of `Y` lies on the segment of at most one relay) and `lem_prep_open_system.step_4_param` (`n-2+|Y| < q₀`); the path is read off the connectivity of `Ξ'` minus the deleted vertices. -/
theorem Paper.Proofs.lem_prep_open_system.step_4
    (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hp4 : Paper.Statements.lem_prep_open_system.step_4_param) :
    Paper.Statements.lem_prep_open_system.step_4 := by
  intro V _ D I J d Ξ' u hos i j hi hj hij Y hY
  classical
  obtain ⟨hst, hd, hq, hu, huv⟩ := hos
  have hsc := hd.2.2.1
  set U := Finset.univ.image u with hU
  have hUv : ∀ y ∈ U, y ∈ Ξ'.verts := by
    intro y hy; obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hy; exact huv h
  set R := Finset.univ.filter (fun y : Fin I.r => y ∈ Ξ'.verts ∧ y ∉ U ∧
    ¬ Disjoint (d.cseg I y.val).toFinset Y) with hR
  set X : Finset (Fin I.r) := (U.erase i).erase j ∪ R with hX
  have hRc : R.card ≤ Y.card := by
    refine le_trans (Finset.card_le_card ?_)
      (Paper.Lib.Prep2.card_filter_not_disjoint_le_of_pairwise (s := Finset.univ)
        (f := fun y : Fin I.r => (d.cseg I y.val).toFinset) ?_ Y)
    · intro y hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2.2.2⟩
    · intro a _ b _ hab
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      exact (hsd V D I J hst).1 _ (hsc.1 _ a.2) _ (hsc.1 _ b.2) (hsc.2 _ a.2 _ b.2 hab').1
  have hUc : U.card = I.n := by
    rw [hU, Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
  have hjU : j ∈ U.erase i := Finset.mem_erase.2 ⟨fun h => hij h.symm, hj⟩
  have hUe : ((U.erase i).erase j).card = I.n - 2 := by
    rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem hi, hUc]; omega
  have hXc : (X : Set (Fin I.r)).ncard < I.q0 := by
    rw [Set.ncard_coe_finset]
    have : X.card ≤ ((U.erase i).erase j).card + R.card := hX ▸ Finset.card_union_le _ _
    have h4 := hp4 I.n I.g hst.1 hst.2.1 Y.card hY
    unfold PrepInput.q0; omega
  have hXv : (X : Set (Fin I.r)) ⊆ Ξ'.verts := by
    intro y hy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with h | h
    · exact hUv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
    · exact (Finset.mem_filter.1 h).2.1
  have hconn := hq.2 _ hXv hXc
  have hnotX : ∀ y ∈ U, y = i ∨ y = j → y ∉ X := by
    intro y hyU hyij hyX
    rcases Finset.mem_union.1 hyX with h | h
    · rcases hyij with rfl | rfl
      · exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
      · exact (Finset.mem_erase.1 h).1 rfl
    · exact (Finset.mem_filter.1 h).2.2.1 hyU
  have hiH : i ∈ (Ξ'.deleteVerts (X : Set (Fin I.r))).verts :=
    ⟨hUv i hi, by simpa using hnotX i hi (Or.inl rfl)⟩
  have hjH : j ∈ (Ξ'.deleteVerts (X : Set (Fin I.r))).verts :=
    ⟨hUv j hj, by simpa using hnotX j hj (Or.inr rfl)⟩
  obtain ⟨x, hx1, hx2, hxn, hxc, hxv⟩ := Paper.Lib.Prep2.exists_list_of_connected hconn hiH hjH
  refine ⟨x, hx1, hx2, hxn,
    hxc.imp (fun a b h => (SimpleGraph.Subgraph.deleteVerts_adj.1 h).2.2.2.2), ?_⟩
  intro y hy
  have hyx : y ∈ x := List.mem_of_mem_drop (List.mem_of_mem_dropLast hy)
  have hyin : y ∈ innerVerts x := List.mem_toFinset.2 hy
  rw [Paper.Lib.mem_innerVerts_iff hxn] at hyin
  obtain ⟨hyv, hyX⟩ := hxv y hyx
  have hyX' : y ∉ X := by simpa using hyX
  have hyU : y ∉ U := by
    intro hyU
    apply hyX'
    apply Finset.mem_union_left
    refine Finset.mem_erase.2 ⟨fun h => hyin.2.2 (h ▸ hx2), Finset.mem_erase.2 ⟨?_, hyU⟩⟩
    exact fun h => hyin.2.1 (h ▸ hx1)
  refine ⟨hyv, hyU, ?_⟩
  by_contra hdis
  exact hyX' (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyv, hyU, hdis⟩))

/-- Proof of `lem_prep_open_system.step_4_param` (line 5663): `n - 2 + y < n + g` for `y < g`. No hypothesis. -/
theorem Paper.Proofs.lem_prep_open_system.step_4_param : Paper.Statements.lem_prep_open_system.step_4_param := by
  intro n g hn hg y hy
  unfold prepQ0; omega

/-- Proof of `lem_prep_open_system.step_5_meet_Y` (line 5666), from `sec_prep_ears.ears_disjoint` ("the ears of `Ear_x` are pairwise disjoint"): pairwise disjoint sets meeting `Y` contain distinct vertices of `Y` (a general helper). -/
theorem Paper.Proofs.lem_prep_open_system.step_5_meet_Y (hed : Paper.Statements.sec_prep_ears.ears_disjoint) :
    Paper.Statements.lem_prep_open_system.step_5_meet_Y := by
  intro V _ D I J d Ξ' u hos x Y _
  obtain ⟨hst, hd, -, -, -⟩ := hos
  exact Paper.Lib.Prep2.card_filter_not_disjoint_le (hed V D I J d hst hd x.val x.2).2 Y

/-- Proof of `lem_prep_open_system.step_5_bad_pairs` (lines 5667-5669), from `lem_prep_open_system.step_5_meet_Y` (at most `|Y|` ears of each of `Ear_x`, `Ear_y` meet `Y`): with `|Ear_x| = |Ear_y| = F` (the choice of the ears), at most `|Y|F + F|Y| = 2F|Y| < 2Fg` pairs contain an ear that meets `Y`. Tacit hypothesis added: `lem_prep_size` (`F > 0`, for the strict inequality). -/
theorem Paper.Proofs.lem_prep_open_system.step_5_bad_pairs
    (h5m : Paper.Statements.lem_prep_open_system.step_5_meet_Y) (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_open_system.step_5_bad_pairs := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d Ξ' u hos x y _ Y hY
  classical
  have hos' := hos
  obtain ⟨hst, hd, -, -, -⟩ := hos'
  have ⟨hn, hg, hw, hℓ, _⟩ := hst
  have hF0 : 0 < I.F := (hS1 I.n I.g I.w I.ℓ hn hg hw hℓ).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hec := hd.2.2.2
  set Ex := d.ears x.val with hEx
  set Ey := d.ears y.val with hEy
  have hExc : Ex.card = I.F := (hec x.val x.2).1
  have hEyc : Ey.card = I.F := (hec y.val y.2).1
  have hsub : (Ex ×ˢ Ey).filter (fun p => ¬ Disjoint p.1.toFinset Y ∨ ¬ Disjoint p.2.toFinset Y) ⊆
      (Ex.filter (fun e => ¬ Disjoint e.toFinset Y)) ×ˢ Ey ∪
        Ex ×ˢ (Ey.filter (fun e => ¬ Disjoint e.toFinset Y)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    rcases h3 with h3 | h3
    · exact Finset.mem_union_left _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨h1, h3⟩, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.2 ⟨h1, Finset.mem_filter.2 ⟨h2, h3⟩⟩)
  have h1 := h5m V D I J d Ξ' u hos x Y hY
  have h2 := h5m V D I J d Ξ' u hos y Y hY
  have hlt : 2 * I.F * Y.card < 2 * I.F * I.g := Nat.mul_lt_mul_of_pos_left hY (by omega)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = _ := by rw [Finset.card_product, Finset.card_product]
    _ ≤ Y.card * I.F + I.F * Y.card := by
        rw [hExc, hEyc]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_left _ h2)
    _ = 2 * I.F * Y.card := by ring
    _ < 2 * I.F * I.g := hlt

/-- Proof of `lem_prep_open_system.step_5` (lines 5666-5671), from `lem_prep_open_system.step_5_bad_pairs` (fewer than `2Fg` pairs contain an ear meeting `Y`), `lem_prep_open_system.step_5_param` (`2Fg ≤ ρ₀F²`, so more pairs meet than contain an ear meeting `Y`), `eq_prep_ear` and `sec_prep_ears.segments_disjoint` (`v ∉ 𝕎`). Tacit hypotheses added: `lem_prep_size` (`N_I > 0`, so that `ρ₀ = 1/(4N_I)`) and `par_prep_select.W_pm` (the ends of an ear lie on its segment, for `v ∉ 𝕎`). -/
theorem Paper.Proofs.lem_prep_open_system.step_5
    (hear : Paper.Statements.eq_prep_ear) (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hp5 : Paper.Statements.lem_prep_open_system.step_5_param)
    (hPS : Paper.Statements.lem_prep_size) (hpm : Paper.Statements.par_prep_select.W_pm)
    (hbad : Paper.Statements.lem_prep_open_system.step_5_bad_pairs) :
    Paper.Statements.lem_prep_open_system.step_5 := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d Ξ' u hos x y hxy Y hY
  classical
  have hos' := hos
  obtain ⟨hst, hd, -, -, -⟩ := hos'
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  have ⟨hn, hg, hw, hℓ, _⟩ := hst
  have hS1' := hS1 I.n I.g I.w I.ℓ hn hg hw hℓ
  have hNI0 : 0 < I.NI := hS1'.2.2.2.2.2.1
  have hadj := Ξ'.adj_sub hxy
  simp only [PrepData.Xi, PrepInput.Xi, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨hxy', hrel⟩ := hadj
  set Ex := d.ears x.val with hEx
  set Ey := d.ears y.val with hEy
  have hk : I.F ^ 2 ≤ 4 * I.NI * (meetPairs Ex Ey).card := by
    rcases hrel with h | h
    · exact h
    · have : (meetPairs Ey Ex).card = (meetPairs Ex Ey).card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro p hp
          simp only [meetPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
          obtain ⟨⟨h1, h2⟩, v, hv1, hv2⟩ := hp
          exact ⟨⟨h2, h1⟩, v, hv2, hv1⟩
        · intro p _ q _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2 h.1
        · intro q hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [meetPairs, Finset.mem_filter, Finset.mem_product] at hq ⊢
          obtain ⟨⟨h1, h2⟩, v, hv1, hv2⟩ := hq
          exact ⟨⟨h2, h1⟩, v, hv2, hv1⟩
      rw [← this]; exact h
  -- the pairs that contain an ear meeting `Y`
  set B := (meetPairs Ex Ey).filter (fun p => ¬ Disjoint p.1.toFinset Y ∨ ¬ Disjoint p.2.toFinset Y)
  have hB : B.card < 2 * I.F * I.g := by
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (hbad V D I J d Ξ' u hos x y hxy Y hY)
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    have := hp.1
    simp only [meetPairs, Finset.mem_filter] at this
    exact this.1
  have hkg : 2 * I.F * I.g ≤ (meetPairs Ex Ey).card := by
    have h5 := hp5 I.n I.g I.w I.ℓ hn hg hw hℓ
    have hN : (0 : ℝ) < I.NI := by exact_mod_cast hNI0
    have hk' : ((I.F : ℝ)) ^ 2 ≤ 4 * I.NI * (meetPairs Ex Ey).card := by exact_mod_cast hk
    have : (2 * I.F * I.g : ℝ) ≤ (meetPairs Ex Ey).card := by
      have h5' : 2 * (I.F : ℝ) * I.g ≤ prepRho0 I.n I.g I.w I.ℓ * (I.F : ℝ) ^ 2 := h5
      unfold prepRho0 at h5'
      have : 1 / (4 * (prepNI I.n I.g I.w I.ℓ : ℝ)) * (I.F : ℝ) ^ 2 ≤ (meetPairs Ex Ey).card := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by unfold PrepInput.NI at hN; positivity)]
        unfold PrepInput.NI at hk'; linarith
      linarith
    exact_mod_cast this
  have hBlt : B.card < (meetPairs Ex Ey).card := by omega
  obtain ⟨p, hp, hpB⟩ := Finset.exists_mem_notMem_of_card_lt_card hBlt
  have hp' := hp
  simp only [meetPairs, Finset.mem_filter, Finset.mem_product] at hp'
  obtain ⟨⟨he, he'⟩, v, hv1, hv2⟩ := hp'
  simp only [B, Finset.mem_filter, not_and, not_or, not_not] at hpB
  obtain ⟨hd1, hd2⟩ := hpB hp
  refine ⟨p.1, he, p.2, he', hd1, hd2, v, hv1, hv2, ?_⟩
  -- `v` lies outside `𝕎`
  intro hvW
  have hsplit : ∀ t : Fin I.r, d.cseg I t.val = d.wminus I t.val ++ d.lightBlock I t.val ++ d.wplus I t.val :=
    fun t => (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc t.val t.2).1
  have hon : ∀ t : Fin I.r, ∀ e ∈ d.ears t.val, ∀ w ∈ e, w ∈ d.WWall I → w ∈ d.cseg I t.val := by
    intro t e het w hwe hwW
    obtain ⟨a, b, ha, hb, hint, ham, hbm⟩ := hear V D I J d hst hd t.val t.2 e het
    have : w ∈ e.toFinset ∩ d.WWall I := Finset.mem_inter.2 ⟨List.mem_toFinset.2 hwe, hwW⟩
    rw [hint] at this
    rcases Finset.mem_insert.1 this with rfl | h
    · rw [hsplit t]; simp [ham]
    · rw [Finset.mem_singleton.1 h, hsplit t]; simp [hbm]
  have hx' : x.val ≠ y.val := fun h => hxy' (Fin.ext h)
  have hsegd := (hsd V D I J hst).1 _ (hsc.1 _ x.2) _ (hsc.1 _ y.2)
    (hsc.2 _ x.2 _ y.2 hx').1
  exact Finset.disjoint_left.1 hsegd (List.mem_toFinset.2 (hon x p.1 he v hv1 hvW))
    (List.mem_toFinset.2 (hon y p.2 he' v hv2 hvW))

/-- Proof of `lem_prep_open_system.step_5_param` (line 5669): `2Fg ≤ F²/(4N_I)` follows from `8gN_I ≤ F` (`eq_prep_thresholds`) and `N_I > 0` (`lem_prep_size`). -/
theorem Paper.Proofs.lem_prep_open_system.step_5_param (hPS : Paper.Statements.lem_prep_size) (hT : Paper.Statements.eq_prep_thresholds) : Paper.Statements.lem_prep_open_system.step_5_param := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, hNI, -⟩ := hS1 n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, h8, -⟩ := hT n g w ℓ hn hg hw hℓ
  have hN0 : (0:ℝ) < prepNI n g w ℓ := by exact_mod_cast hNI
  have h8' : (8 * g * prepNI n g w ℓ : ℝ) ≤ prepF n g w ℓ := by exact_mod_cast h8
  unfold prepRho0
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hF : (0:ℝ) ≤ prepF n g w ℓ := by positivity
  nlinarith

/-- Proof of `lem_prep_open_system.step_6` (lines 5673-5679), from `eq_prep_ear`, `par_prep_select.W_pm` and `obs_walk_path`: the walk along the ears and the relay segments is built by induction along `x`. Tacit hypotheses added, all used in the paper's sentence "it meets `𝕎(U)` only in its first and last vertices, since the segments that it traverses belong to relays": `sec_prep_ears.ears_disjoint` (ears are paths of `D`), `sec_prep_ears.segments_blocks` (segments are paths of `D`) and `sec_prep_ears.segments_disjoint` (a relay segment avoids `𝕎(U)`). Tacit uses of Section 3.1 claims (hypotheses): `sec_prelim_digraphs.subpath_wd` (the pieces "`e_0` to `v_0`", "`e'_s` from `v_{s-1}` to its end", "`W_{x_s}` forward to the start of `e_s`" are subpaths, hence paths with these ends) and `sec_prelim_digraphs.concat_wd` (the pieces concatenate to a walk from `S` to `T`). -/
theorem Paper.Proofs.lem_prep_open_system.step_6 (hear : Paper.Statements.eq_prep_ear)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hwp : Paper.Statements.obs_walk_path)
    (hed : Paper.Statements.sec_prep_ears.ears_disjoint)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_prep_open_system.step_6 := by
  intro V _ D I J d Ξ' u hos i j hi hj hij Y hY x hx1 hx2 hxn hxc hxin hpair
  classical
  obtain ⟨hst, hd, -, hu, huv⟩ := hos
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  set U := Finset.univ.image u with hU
  set Wu := d.WW I U with hWu
  set S := starts (d.ears i.val) with hS
  set T := ends (d.ears j.val) with hT
  set F := (D.deleteVerts (Wu \ (S ∪ T))).deleteVerts Y with hF
  have hinF : ∀ W : List V, IsWalk D W → (∀ z ∈ W, z ∉ Wu ∨ z ∈ S ∪ T) → (∀ z ∈ W, z ∉ Y) →
      IsWalk F W := by
    intro W hW h1 h2
    rw [hF, Paper.Lib.isWalk_deleteVerts_iff, Paper.Lib.isWalk_deleteVerts_iff]
    refine ⟨⟨hW, fun z hz hzX => ?_⟩, h2⟩
    rcases h1 z hz with h | h
    · exact h (Finset.mem_sdiff.1 hzX).1
    · exact (Finset.mem_sdiff.1 hzX).2 h
  -- facts about segments and ears
  have hcn : ∀ t : Fin I.r, d.chosen t.val < I.ng := fun t => hsc.1 t.val t.2
  have hpath : ∀ t : Fin I.r, IsPath D (d.cseg I t.val) := fun t => ((hsb V D I J hst).2.1 _ (hcn t)).1
  have hsplit : ∀ t : Fin I.r, d.cseg I t.val = d.wminus I t.val ++ d.lightBlock I t.val ++ d.wplus I t.val :=
    fun t => (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc t.val t.2).1
  have hnd : ∀ t : Fin I.r, (d.wminus I t.val ++ d.lightBlock I t.val ++ d.wplus I t.val).Nodup :=
    fun t => (hsplit t) ▸ (hpath t).2
  have hMP : ∀ t : Fin I.r, Disjoint (d.wminus I t.val).toFinset (d.wplus I t.val).toFinset :=
    fun t => Paper.Lib.Prep2.disjoint_toFinset_of_nodup_append₃ (hnd t)
  have hmemM : ∀ t : Fin I.r, ∀ v ∈ d.wminus I t.val, v ∈ d.cseg I t.val := by
    intro t v hv; rw [hsplit t]; simp [hv]
  have hmemP : ∀ t : Fin I.r, ∀ v ∈ d.wplus I t.val, v ∈ d.cseg I t.val := by
    intro t v hv; rw [hsplit t]; simp [hv]
  have hWuW : Wu ⊆ d.WWall I := by
    intro z hz
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hz
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, ht⟩
  have hrelay : ∀ b : Fin I.r, b ∉ U → Disjoint (d.cseg I b.val).toFinset Wu := by
    intro b hb
    rw [Finset.disjoint_left]
    intro z hz hzW
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.1 hzW
    have hbt : b.val ≠ t.val := fun h => hb (Fin.ext h ▸ ht)
    exact Finset.disjoint_left.1 ((hsd V D I J hst).1 _ (hcn b) _ (hcn t)
      (hsc.2 _ b.2 _ t.2 hbt).1) hz hzt
  have hinU : ∀ y ∈ (x.drop 1).dropLast, y ∉ U := fun y hy => (hxin y hy).2.1
  -- the walk along each edge
  have hedge : ∀ a b, [a, b] <:+: x → ∃ s t W, s ∈ starts (d.ears a.val) ∧ t ∈ ends (d.ears b.val) ∧
      IsWalk F W ∧ StartsAt W s ∧ EndsAt W t := by
    intro a b hab
    obtain ⟨e, he, e', he', hdY, hdY', v, hve, hve', hvW⟩ := hpair a b hab
    obtain ⟨s, y, hs, hy, hint, hsP, hyM⟩ := hear V D I J d hst hd a.val a.2 e he
    obtain ⟨s', t, hs', ht, hint', hsP', htM⟩ := hear V D I J d hst hd b.val b.2 e' he'
    have hep : IsPath D e := (hed V D I J d hst hd a.val a.2).1 e he
    have hep' : IsPath D e' := (hed V D I J d hst hd b.val b.2).1 e' he'
    have hsW : s ∈ d.WWall I := by
      have : s ∈ e.toFinset ∩ d.WWall I := by rw [hint]; simp
      exact (Finset.mem_inter.1 this).2
    have hyW : y ∈ d.WWall I := by
      have : y ∈ e.toFinset ∩ d.WWall I := by rw [hint]; simp
      exact (Finset.mem_inter.1 this).2
    have hs'W : s' ∈ d.WWall I := by
      have : s' ∈ e'.toFinset ∩ d.WWall I := by rw [hint']; simp
      exact (Finset.mem_inter.1 this).2
    have htW : t ∈ d.WWall I := by
      have : t ∈ e'.toFinset ∩ d.WWall I := by rw [hint']; simp
      exact (Finset.mem_inter.1 this).2
    have hsv : s ≠ v := fun h => hvW (h ▸ hsW)
    have hyv : y ≠ v := fun h => hvW (h ▸ hyW)
    have hs'v : s' ≠ v := fun h => hvW (h ▸ hs'W)
    have htv : t ≠ v := fun h => hvW (h ▸ htW)
    have hsy : s ≠ y := fun h => Finset.disjoint_left.1 (hMP a) (List.mem_toFinset.2 (h ▸ hyM))
      (List.mem_toFinset.2 hsP)
    have hs't : s' ≠ t := fun h => Finset.disjoint_left.1 (hMP b) (List.mem_toFinset.2 (h ▸ htM))
      (List.mem_toFinset.2 hsP')
    have hpre1 : s = v ∨ Precedes e s v :=
      Or.inr (Paper.Lib.StartsAt.precedes hs hve hsv)
    have hpre2 : v = t ∨ Precedes e' v t :=
      Or.inr (Paper.Lib.EndsAt.precedes ht hve' htv.symm)
    have hse : s ∈ e := Paper.Lib.StartsAt.mem hs
    have hW1 := Paper.Lib.IsPath.subpath hsw hep hse hpre1
    have hW2 := Paper.Lib.IsPath.subpath hsw hep' hve' hpre2
    have hW1s := Paper.Lib.startsAt_subpath' hsw hep.2 hse hpre1
    have hW1e := Paper.Lib.endsAt_subpath' hsw hep.2 hse hpre1
    have hW2s := Paper.Lib.startsAt_subpath' hsw hep'.2 hve' hpre2
    have hW2e := Paper.Lib.endsAt_subpath' hsw hep'.2 hve' hpre2
    -- the first piece avoids `𝕎(U) ∖ (S ∪ T)` and `Y`
    have hF1 : IsWalk F (subpath e s v) := by
      apply hinF _ hW1.1
      · intro z hz
        by_cases hzW : z ∈ Wu
        · right
          have hzI : z ∈ e.toFinset ∩ d.WWall I :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath hz), hWuW hzW⟩
          rw [hint] at hzI
          rcases Finset.mem_insert.1 hzI with rfl | hzy
          · rcases Paper.Lib.Prep2.head_or_inner_of_infix₂ hab with hai | hai
            · rw [hx1] at hai; cases hai
              exact Finset.mem_union_left _ (Paper.Lib.mem_starts_of_startsAt he hs)
            · exact absurd hzW (Finset.disjoint_left.1 (hrelay a (hinU a hai))
                (List.mem_toFinset.2 (hmemP a _ hsP)))
          · rw [Finset.mem_singleton.1 hzy] at hz
            exfalso
            rcases (Paper.Lib.mem_subpath_iff_precedes hep.2 hse hpre1).1 hz with h | h | ⟨-, h⟩
            · exact hsy h.symm
            · exact hyv h
            · exact Paper.Lib.Precedes.asymm hep.2 h (Paper.Lib.EndsAt.precedes hy hve hyv.symm)
        · left; exact hzW
      · intro z hz hzY
        exact Finset.disjoint_left.1 hdY (List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath hz)) hzY
    have hF2 : IsWalk F (subpath e' v t) := by
      apply hinF _ hW2.1
      · intro z hz
        by_cases hzW : z ∈ Wu
        · right
          have hzI : z ∈ e'.toFinset ∩ d.WWall I :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath hz), hWuW hzW⟩
          rw [hint'] at hzI
          rcases Finset.mem_insert.1 hzI with rfl | hzt
          · exfalso
            rcases (Paper.Lib.mem_subpath_iff_precedes hep'.2 hve' hpre2).1 hz with h | h | ⟨h, -⟩
            · exact hs'v h
            · exact hs't h
            · exact Paper.Lib.Precedes.asymm hep'.2 h (Paper.Lib.StartsAt.precedes hs' hve' hs'v)
          · rw [Finset.mem_singleton.1 hzt] at hzW ⊢
            rcases Paper.Lib.Prep2.last_or_inner_of_infix₂ hab with hbj | hbj
            · rw [hx2] at hbj; cases hbj
              exact Finset.mem_union_right _ (Paper.Lib.mem_ends_of_endsAt he' ht)
            · exact absurd hzW (Finset.disjoint_left.1 (hrelay b (hinU b hbj))
                (List.mem_toFinset.2 (hmemM b _ htM)))
        · left; exact hzW
      · intro z hz hzY
        exact Finset.disjoint_left.1 hdY' (List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath hz)) hzY
    exact ⟨s, t, concat (subpath e s v) (subpath e' v t), Paper.Lib.mem_starts_of_startsAt he hs,
      Paper.Lib.mem_ends_of_endsAt he' ht, Paper.Lib.IsWalk.concat hcw hF1 hF2 hW1e hW2s,
      Paper.Lib.StartsAt.concat hcw hF1 hF2 hW1e hW2s hW1s,
      Paper.Lib.EndsAt.concat hcw hF1 hF2 hW1e hW2s hW2e⟩
  -- the walk along each inner relay
  have hnode : ∀ a b c, [a, b, c] <:+: x → ∀ t s, t ∈ ends (d.ears b.val) → s ∈ starts (d.ears b.val) →
      ∃ W, IsWalk F W ∧ StartsAt W t ∧ EndsAt W s := by
    intro a b c habc t s ht hs
    have hb := Paper.Lib.Prep2.mem_inner_of_infix₃ habc
    obtain ⟨-, hbU, hbY⟩ := hxin b hb
    obtain ⟨e, he, het⟩ := Paper.Lib.mem_ends.1 ht
    obtain ⟨-, y, -, hy, -, -, hyM⟩ := hear V D I J d hst hd b.val b.2 e he
    rw [Paper.Lib.EndsAt.unique het hy] at ht ⊢
    obtain ⟨e', he', hes⟩ := Paper.Lib.mem_starts.1 hs
    obtain ⟨x', -, hx', -, -, hxP, -⟩ := hear V D I J d hst hd b.val b.2 e' he'
    rw [Paper.Lib.StartsAt.unique hes hx'] at hs ⊢
    have hpre : y = x' ∨ Precedes (d.cseg I b.val) y x' := by
      right; rw [hsplit b]; exact Paper.Lib.Prep2.precedes_append₃ (hnd b) hyM hxP
    have hyW := hmemM b _ hyM
    refine ⟨subpath (d.cseg I b.val) y x', ?_, Paper.Lib.startsAt_subpath' hsw (hpath b).2 hyW hpre,
      Paper.Lib.endsAt_subpath' hsw (hpath b).2 hyW hpre⟩
    apply hinF _ (Paper.Lib.IsPath.subpath hsw (hpath b) hyW hpre).1
    · intro z hz; left
      exact Finset.disjoint_left.1 (hrelay b hbU) (List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath hz))
    · intro z hz hzY
      exact Finset.disjoint_left.1 hbY (List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath hz)) hzY
  -- assemble along `x`
  match x, hx1, hx2, hedge, hnode with
  | [], hx1, _, _, _ => cases hx1
  | [a], hx1, hx2, _, _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx1 hx2
    exact absurd (hx1.symm.trans hx2) hij
  | a :: b :: rest, hx1, hx2, hedge, hnode =>
    obtain ⟨s, t, W, z, hs, hz, ht, hW, hWs, hWt⟩ := Paper.Lib.Prep2.exists_walk_along hcw
      (F := F) (fun a s => s ∈ starts (d.ears a.val)) (fun b t => t ∈ ends (d.ears b.val)) rest a b
      hedge hnode
    simp only [List.head?_cons, Option.some.injEq] at hx1
    subst hx1
    rw [hx2] at hz; cases hz
    obtain ⟨Q, hQ, hQs, hQt, -, -⟩ := hwp V F W s t hW hWs hWt
    exact ⟨Q, hQ, ⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩

/-- Proof of `lem_prep_open_system.step_7` (lines 5680-5681), assembled from steps 3, 4, 5 and 6 with `(i,j) = (u_h, u_{h'})`. The trims of step 3 form a linkage of `D_U`, hence of `D` (`D_U` is a subgraph of `D`). -/
theorem Paper.Proofs.lem_prep_open_system.step_7
    (h3 : Paper.Statements.lem_prep_open_system.step_3)
    (h4 : Paper.Statements.lem_prep_open_system.step_4)
    (h5 : Paper.Statements.lem_prep_open_system.step_5)
    (h6 : Paper.Statements.lem_prep_open_system.step_6) :
    Paper.Statements.lem_prep_open_system.step_7 := by
  intro V _ D I J d Ξ' u hos hh hhJ
  have hne : u hh.1 ≠ u hh.2 := by
    intro h
    exact hos.1.2.2.2.2.1.1 hh hhJ (hos.2.2.2.1 h)
  have hi : u hh.1 ∈ Finset.univ.image u := Finset.mem_image_of_mem u (Finset.mem_univ _)
  have hj : u hh.2 ∈ Finset.univ.image u := Finset.mem_image_of_mem u (Finset.mem_univ _)
  obtain ⟨R, -, -, hL, hLc, -, hLW⟩ := h3 V D I J d Ξ' u hos (u hh.1) (u hh.2) hi hj hne (by
    intro Y hY
    obtain ⟨x, hx1, hx2, hxn, hxc, hxin⟩ := h4 V D I J d Ξ' u hos (u hh.1) (u hh.2) hi hj hne Y hY
    apply h6 V D I J d Ξ' u hos (u hh.1) (u hh.2) hi hj hne Y hY x hx1 hx2 hxn hxc hxin
    intro a b hab
    have hadj : Ξ'.Adj a b :=
      (Paper.Lib.isChain_iff_listArcs.1 hxc) (a, b) (Paper.Lib.mem_listArcs_iff_infix.2 hab)
    exact h5 V D I J d Ξ' u hos a b hadj Y hY)
  exact ⟨_, Paper.Lib.IsXYLinkage.mono (Paper.Lib.deleteVerts_isSubgraph D _) hL, hLc, hLW⟩

/-- Proof of `lem_prep_open_system.step_8_ears_subpaths` (lines 5684-5685). An ear is the trim `Q[x,y]` of a remaining path `Q` of the back-linkage (the choice of the ears): `def_trim.wd`, with the hypotheses of `def:trim` from `def_trim.starts_in`, `sec_prep_ears.remaining_ends` (`Q` starts in `W^+` and ends in `W^-`), `par_prep_select.W_pm` and `sec_prep_ears.segments_blocks` (`W^+ ∩ W^- = ∅`, as `W = W^- X W^+` has no repeated vertex); distinct ears are trims of distinct paths, since the trim of a path is determined by the path. The paths of the back-linkage start and end in `A` by its definition. -/
theorem Paper.Proofs.lem_prep_open_system.step_8_ears_subpaths
    (htw : Paper.Statements.def_trim.wd) (hts : Paper.Statements.def_trim.starts_in)
    (hre : Paper.Statements.sec_prep_ears.remaining_ends) (hpm : Paper.Statements.par_prep_select.W_pm)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.lem_prep_open_system.step_8_ears_subpaths := by
  intro V _ D I J d Ξ' u hos t
  classical
  obtain ⟨hst, hd, -, -, -⟩ := hos
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd
  have hcn : d.chosen t.val < I.ng := hsc.1 t.val t.2
  -- every ear is the trim `Q[x,y]` of a remaining path `Q` of the back-linkage
  have hear : ∀ e ∈ d.ears t.val, ∃ Q ∈ d.backLink (d.chosen t.val),
      e = trim Q (d.wplus I t.val).toFinset (d.wminus I t.val).toFinset ∧
      ∃ x y, Precedes Q x y ∧ e = subpath Q x y := by
    intro e he
    obtain ⟨Q, hQ, rfl⟩ := (hec t.val t.2).2 e he
    have hQL : Q ∈ d.backLink (d.chosen t.val) := (Finset.mem_filter.1 hQ).1
    refine ⟨Q, hQL, rfl, ?_⟩
    have hQp : IsPath D Q := (hbl (d.chosen t.val) hcn).1.1 Q hQL
    obtain ⟨-, -, ⟨x, hx, hxQ⟩, ⟨y, hy, hyQ⟩⟩ := hre V D I J hst d.backLink d.light d.chosen hbl hlb hsc
      t.val t.2 Q hQ
    have hseg := (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc t.val t.2).1
    have hnd : (I.seg (d.chosen t.val)).Nodup := ((hsb V D I J hst).2.1 _ hcn).1.2
    rw [hseg] at hnd
    have hdisj : Disjoint (d.wplus I t.val).toFinset (d.wminus I t.val).toFinset :=
      (Paper.Lib.Prep2.disjoint_toFinset_of_nodup_append₃ hnd).symm
    have hTH := hts V D Q _ _ hQp hdisj ⟨x, List.mem_toFinset.2 hx, hxQ⟩
      ⟨y, Paper.Lib.EndsAt.mem hyQ, List.mem_toFinset.2 hy⟩
    obtain ⟨a, b, -, -, -, -, hab, htrim⟩ := htw V D Q _ _ x hQp hTH hxQ
    exact ⟨a, b, hab, htrim⟩
  choose! q hqL hqtrim hqsub using hear
  have hL := hbl _ hcn
  refine ⟨⟨q, fun e he => ⟨hqL e he, hqsub e he⟩, ?_⟩, ?_⟩
  · intro e he e' he' hee'
    rw [hqtrim e (Finset.mem_coe.1 he), hqtrim e' (Finset.mem_coe.1 he'), hee']
  · intro Q hQ
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsLinkage.ne_nil hL.1 hQ)
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsLinkage.ne_nil hL.1 hQ)
    refine ⟨⟨x, ?_, hx⟩, ⟨y, ?_, hy⟩⟩
    · have := hL.2.2.1 ▸ Paper.Lib.mem_starts_of_startsAt hQ hx
      exact (Finset.mem_inter.1 this).1
    · have := hL.2.2.2.1 ▸ Paper.Lib.mem_ends_of_endsAt hQ hy
      exact (Finset.mem_inter.1 this).1

/-- Proof of `lem_prep_open_system.step_8` (lines 5683-5686), from `item_H3` with `𝓠₁ = 𝓛_{u_h}` and `𝓠₂ = 𝓛_{u_{h'}}`, and `lem_prep_open_system.step_8_ears_subpaths` ("Distinct ears of a segment are subpaths of distinct paths of its back-linkage, and the paths of the back-linkage start and end in `A`"): the starts of `𝓒_{hh'}` are starts of ears of `u_h`, hence lie on the paths of `𝓛_{u_h}` that carry these ears, and two of them on the same path are starts of the same ear; likewise for the ends. -/
theorem Paper.Proofs.lem_prep_open_system.step_8 (hH3 : Paper.Statements.item_H3)
    (h8e : Paper.Statements.lem_prep_open_system.step_8_ears_subpaths) :
    Paper.Statements.lem_prep_open_system.step_8 := by
  intro V _ D I J d Ξ' u hos hh hhJ C hC
  classical
  have hos' := hos
  obtain ⟨hst, hd, -, -, -⟩ := hos'
  have hP := hst.2.2.2.2.2.1
  have hAP := hst.2.2.2.2.2.2.1
  have hlinked := hst.2.2.2.2.2.2.2.1
  have hAD : I.A ⊆ D.verts := fun a ha => Paper.Lib.IsPath.mem_verts hP (List.mem_toFinset.1 (hAP ha))
  obtain ⟨hbl, -, hsc, -⟩ := hd
  have hL : ∀ t : Fin I.r, IsLinkage D (d.backLink (d.chosen t.val)) :=
    fun t => (hbl _ (hsc.1 t.val t.2)).1
  have huniq : ∀ t : Fin I.r, ∀ Q ∈ d.backLink (d.chosen t.val), ∀ Q' ∈ d.backLink (d.chosen t.val),
      ∀ v ∈ Q, v ∈ Q' → Q = Q' := by
    intro t Q hQ Q' hQ' v hv hv'
    by_contra hQQ
    exact Finset.disjoint_left.1 ((hL t).2 hQ hQ' hQQ) (List.mem_toFinset.2 hv)
      (List.mem_toFinset.2 hv')
  obtain ⟨⟨q1, hq1, hinj1⟩, hA1⟩ := h8e V D I J d Ξ' u hos (u hh.1)
  obtain ⟨⟨q2, hq2, hinj2⟩, hA2⟩ := h8e V D I J d Ξ' u hos (u hh.2)
  have hon1 : ∀ e ∈ d.ears (u hh.1).val, ∀ v ∈ e, v ∈ q1 e := by
    intro e he v hv
    obtain ⟨-, x, y, -, hxy⟩ := hq1 e he
    rw [hxy] at hv
    exact Paper.Lib.mem_of_mem_subpath hv
  have hon2 : ∀ e ∈ d.ears (u hh.2).val, ∀ v ∈ e, v ∈ q2 e := by
    intro e he v hv
    obtain ⟨-, x, y, -, hxy⟩ := hq2 e he
    rw [hxy] at hv
    exact Paper.Lib.mem_of_mem_subpath hv
  have hCs := Paper.Lib.IsXYLinkage.starts_subset hC
  have hCe := Paper.Lib.IsXYLinkage.ends_subset hC
  refine hH3 V D I.A hAD hlinked (d.backLink (d.chosen (u hh.1).val))
    (d.backLink (d.chosen (u hh.2).val)) C (hL _) (fun Q hQ => (hA1 Q hQ).1) (hL _)
    (fun Q hQ => (hA2 Q hQ).2) hC.1 ?_ ?_ ?_ ?_ |>.1
  · intro v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_starts.1 (hCs hv)
    exact ⟨q1 e, (hq1 e he).1, hon1 e he v (Paper.Lib.StartsAt.mem hve)⟩
  · intro Q hQ a ha b hb haQ hbQ
    obtain ⟨e1, he1, hae⟩ := Paper.Lib.mem_starts.1 (hCs ha)
    obtain ⟨e2, he2, hbe⟩ := Paper.Lib.mem_starts.1 (hCs hb)
    have e1Q := huniq _ _ (hq1 e1 he1).1 Q hQ a (hon1 e1 he1 a (Paper.Lib.StartsAt.mem hae)) haQ
    have e2Q := huniq _ _ (hq1 e2 he2).1 Q hQ b (hon1 e2 he2 b (Paper.Lib.StartsAt.mem hbe)) hbQ
    have : e1 = e2 := hinj1 (Finset.mem_coe.2 he1) (Finset.mem_coe.2 he2) (e1Q.trans e2Q.symm)
    subst this
    exact Paper.Lib.StartsAt.unique hae hbe
  · intro v hv
    obtain ⟨e, he, hve⟩ := Paper.Lib.mem_ends.1 (hCe hv)
    exact ⟨q2 e, (hq2 e he).1, hon2 e he v (Paper.Lib.EndsAt.mem hve)⟩
  · intro Q hQ a ha b hb haQ hbQ
    obtain ⟨e1, he1, hae⟩ := Paper.Lib.mem_ends.1 (hCe ha)
    obtain ⟨e2, he2, hbe⟩ := Paper.Lib.mem_ends.1 (hCe hb)
    have e1Q := huniq _ _ (hq2 e1 he1).1 Q hQ a (hon2 e1 he1 a (Paper.Lib.EndsAt.mem hae)) haQ
    have e2Q := huniq _ _ (hq2 e2 he2).1 Q hQ b (hon2 e2 he2 b (Paper.Lib.EndsAt.mem hbe)) hbQ
    have : e1 = e2 := hinj2 (Finset.mem_coe.2 he1) (Finset.mem_coe.2 he2) (e1Q.trans e2Q.symm)
    subst this
    exact Paper.Lib.EndsAt.unique hae hbe


/-! ### Section 8.4 (`sec:prep-closed`): disjoint cycles through light blocks (`lem:prep-cycles`) -/

/-- Proof of `lem_prep_cycles` (lines 5704-5718), assembled from steps 2, 3 and 4. -/
theorem Paper.Proofs.lem_prep_cycles
    (h2 : Paper.Statements.lem_prep_cycles.step_2) (h3 : Paper.Statements.lem_prep_cycles.step_3) (h4 : Paper.Statements.lem_prep_cycles.step_4) :
    Paper.Statements.lem_prep_cycles := by
  intro V _ D I J d hst hd S hS hSc
  obtain ⟨ω, hω, -, S', hS'S, hS'c, hdisj⟩ := h2 V D I J d hst hd S hS hSc
  have hmem : ∀ b ∈ S', ω b ∈ d.ears b := by
    intro b hb
    have := Fintype.mem_piFinset.1 hω b
    simpa [hS'S hb] using this
  refine ⟨S', hS'S, hS'c, ω, ?_, ?_⟩
  · intro b hb
    obtain ⟨-, hcyc, hsub⟩ := h3 V D I J d hst hd S hS hSc S' hS'S hS'c ω hmem hdisj b hb
    exact ⟨hmem b hb, hcyc, hsub⟩
  · exact h4 V D I J d hst hd S hS hSc S' hS'S hS'c ω hmem hdisj

/-- Proof of `lem_prep_cycles.step_1a` (lines 5705-5706): among the choices of ears, the proportion of those whose ears at `b` and `c` meet is `k/F²`, where `k` is the number of meeting pairs of `Ear_b × Ear_c`; non-adjacency in `Ξ` gives `4N_I k < F²`. Hypothesis `lem_prep_size` (`N_I > 0`). -/
theorem Paper.Proofs.lem_prep_cycles.step_1a (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_cycles.step_1a := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d hst hd S hS hSc b hb c hc hbc
  classical
  have ⟨hn, hg, hw, hℓ, _⟩ := hst
  have hNI0 : 0 < I.NI := (hS1 I.n I.g I.w I.ℓ hn hg hw hℓ).2.2.2.2.2.1
  set t : Fin I.r → Finset (List V) := fun a => if a ∈ S then d.ears a.val else {[]} with ht
  have hΩ : d.earChoices I S = Fintype.piFinset t := rfl
  have htb : t b = d.ears b.val := by simp [ht, hb]
  have htc : t c = d.ears c.val := by simp [ht, hc]
  have hFb : (t b).card = I.F := by rw [htb]; exact (hd.2.2.2 b.val b.2).1
  have hFc : (t c).card = I.F := by rw [htc]; exact (hd.2.2.2 c.val c.2).1
  set M := ∏ a, (if a = c then 1 else if a = b then 1 else (t a).card) with hM
  have hfib : ∀ p ∈ t b ×ˢ t c,
      ((Fintype.piFinset t).filter (fun ω => ω b = p.1 ∧ ω c = p.2)).card = M := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact Paper.Lib.Prep2.card_piFinset_filter_two t hbc h1 h2
  set k := (meetPairs (t b) (t c)).card with hk
  -- the number of choices whose ears at `b` and `c` meet
  have hcount : ((Fintype.piFinset t).filter (fun ω => ∃ v ∈ ω b, v ∈ ω c)).card = k * M := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ω => (ω b, ω c)) (t := meetPairs (t b) (t c))]
    · rw [Finset.sum_const_nat (m := M)]
      intro p hp
      rw [Finset.filter_filter]
      have hp' := Finset.mem_filter.1 hp
      rw [← hfib p hp'.1]
      congr 1
      apply Finset.filter_congr
      intro ω _
      constructor
      · rintro ⟨-, h⟩; simp only [Prod.ext_iff] at h; exact h
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by simp [h1, h2]⟩
        rw [h1, h2]; exact hp'.2
    · intro ω hω
      obtain ⟨hω1, hω2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hω)
      rw [Fintype.mem_piFinset] at hω1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hω1 b, hω1 c⟩, hω2⟩)
  have htotal : (Fintype.piFinset t).card = I.F * I.F * M := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ω => (ω b, ω c)) (t := t b ×ˢ t c)]
    · rw [Finset.sum_const_nat (m := M), Finset.card_product, hFb, hFc]
      intro p hp
      rw [← hfib p hp]
      congr 1
    · intro ω hω
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hω
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hω b, hω c⟩)
  -- non-adjacency in `Ξ`
  have hna := hS b hb c hc
  simp only [PrepData.Xi, PrepInput.Xi, SimpleGraph.fromRel_adj, ne_eq, not_and, not_or] at hna
  have hkF : 4 * I.NI * k < I.F ^ 2 := by
    have := (hna hbc).1
    rw [not_le] at this
    rw [hk, ← htb, ← htc] at *
    simpa [htb, htc] using this
  rw [hΩ, hcount, htotal]
  have hρ : I.rho0 = 1 / (4 * (I.NI : ℝ)) := rfl
  rw [hρ]
  by_cases hM0 : M = 0
  · simp [hM0]; positivity
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
    have hFn : 0 < I.F := by
      rcases Nat.eq_zero_or_pos I.F with h | h
      · rw [h] at hkF; omega
      · exact h
    have hF : (0 : ℝ) < I.F := by exact_mod_cast hFn
    have hkF' : (4 * I.NI * k : ℝ) < (I.F : ℝ) ^ 2 := by exact_mod_cast hkF
    have hden : (0 : ℝ) < ((I.F * I.F * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hFn hFn) (Nat.pos_of_ne_zero hM0)
    rw [div_lt_div_iff₀ hden (by positivity)]
    push_cast
    nlinarith

/-- Proof of `lem_prep_cycles.step_1b` (lines 5707-5710), from `lem_prep_cycles.step_1a`, summed over the pairs `b < c` of `I` (at most `C(2N_I,2)` pairs, at least one, as `N_I > 0` by `lem_prep_size`). The claim `sec_prelim_textbook.linearity_expectation` is not needed: the expectation is the average over the finite set of choices, and its linearity is the exchange of two finite sums. -/
theorem Paper.Proofs.lem_prep_cycles.step_1b (h1a : Paper.Statements.lem_prep_cycles.step_1a)
    (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_cycles.step_1b := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d hst hd S hS hSc
  classical
  have ⟨hn, hg, hw, hℓ, _⟩ := hst
  have hNI0 : 0 < I.NI := (hS1 I.n I.g I.w I.ℓ hn hg hw hℓ).2.2.2.2.2.1
  set Ω := d.earChoices I S with hΩ
  set P0 := (S ×ˢ S).filter (fun bc : Fin I.r × Fin I.r => bc.1 < bc.2) with hP0
  have key : ∀ ω : Fin I.r → List V, ((earMeetPairs S ω).card : ℝ) =
      ∑ bc ∈ P0, (if (∃ v ∈ ω bc.1, v ∈ ω bc.2) then (1 : ℝ) else 0) := by
    intro ω
    have : earMeetPairs S ω = P0.filter (fun bc => ∃ v ∈ ω bc.1, v ∈ ω bc.2) := by
      rw [hP0, Finset.filter_filter]; rfl
    rw [this, Finset.card_filter]; push_cast; rfl
  have hswap : (∑ ω ∈ Ω, ((earMeetPairs S ω).card : ℝ)) =
      ∑ bc ∈ P0, ((Ω.filter (fun ω => ∃ v ∈ ω bc.1, v ∈ ω bc.2)).card : ℝ) := by
    simp_rw [key]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun bc _ => ?_)
    rw [Finset.card_filter]; push_cast; rfl
  rw [hswap, Finset.sum_div]
  -- there is at least one pair
  have hP0ne : P0.Nonempty := by
    have h2 : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, h⟩⟩
    · exact ⟨(b, a), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, ha⟩, h⟩⟩
  have hlt : ∑ bc ∈ P0, ((Ω.filter (fun ω => ∃ v ∈ ω bc.1, v ∈ ω bc.2)).card : ℝ) / Ω.card <
      ∑ _bc ∈ P0, I.rho0 := by
    apply Finset.sum_lt_sum_of_nonempty hP0ne
    intro bc hbc
    obtain ⟨hbc1, hbc2⟩ := Finset.mem_filter.1 hbc
    obtain ⟨hb, hc⟩ := Finset.mem_product.1 hbc1
    exact h1a V D I J d hst hd S hS hSc bc.1 hb bc.2 hc (ne_of_lt hbc2)
  refine lt_of_lt_of_le hlt ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hρ : 0 ≤ I.rho0 := by unfold PrepInput.rho0 prepRho0; positivity
  apply mul_le_mul_of_nonneg_right _ hρ
  rw [← hSc]
  have : P0.card ≤ (S.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun bc => ({bc.1, bc.2} : Finset (Fin I.r)))
    · intro bc hbc
      obtain ⟨hbc1, hbc2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hbc)
      obtain ⟨hb, hc⟩ := Finset.mem_product.1 hbc1
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption, ?_⟩
      rw [Finset.card_pair (ne_of_lt hbc2)]
    · intro p hp q hq hpq
      obtain ⟨-, hp2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
      obtain ⟨-, hq2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      simp only at hpq
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin I.r)) := hpq ▸ by simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin I.r)) := hpq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have e1 : p.1 = q.1 := by
        rcases h1 with h | h
        · exact h
        · exfalso
          rcases h2 with h' | h'
          · rw [h, h'] at hp2; exact lt_asymm hp2 hq2
          · rw [h, h'] at hp2; exact lt_irrefl _ hp2
      have e2 : p.2 = q.2 := by
        rcases h2 with h | h
        · exfalso
          rcases h1 with h' | h'
          · rw [h', h] at hp2; exact lt_irrefl _ hp2
          · rw [h', h] at hp2; exact lt_asymm hp2 hq2
        · exact h
      exact Prod.ext e1 e2
  rw [Finset.card_powersetCard] at this
  exact_mod_cast this

/-- Proof of `lem_prep_cycles.step_1_param` (line 5709): `C(2N_I,2)/(4N_I) = (2N_I-1)/4 < N_I/2`, with `N_I > 0` from `lem_prep_size`. -/
theorem Paper.Proofs.lem_prep_cycles.step_1_param (hPS : Paper.Statements.lem_prep_size) : Paper.Statements.lem_prep_cycles.step_1_param := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨-, -, -, -, -, hNI, -⟩ := hS1 n g w ℓ hn hg hw hℓ
  set N := prepNI n g w ℓ with hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hNI
  unfold prepRho0
  rw [← hN]
  constructor
  · rw [Nat.cast_choose_two]
    push_cast
    field_simp
  · linarith

/-- Proof of `lem_prep_cycles.step_2` (lines 5711-5713), from `lem_prep_cycles.step_1b` and `lem_prep_cycles.step_1_param`: some choice is at most the average, and one index of each meeting pair is deleted. Tacit hypothesis added: `lem_prep_size` (`F > 0`, so that there are choices). -/
theorem Paper.Proofs.lem_prep_cycles.step_2 (h1b : Paper.Statements.lem_prep_cycles.step_1b)
    (h1p : Paper.Statements.lem_prep_cycles.step_1_param)
    (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_cycles.step_2 := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d hst hd S hS hSc
  classical
  have ⟨hn, hg, hw, hℓ, _⟩ := hst
  have hF0 : 0 < I.F := (hS1 I.n I.g I.w I.ℓ hn hg hw hℓ).2.2.2.2.2.2.2.2.2.2.2.2.1
  have havg := h1b V D I J d hst hd S hS hSc
  obtain ⟨hp1, hp2⟩ := h1p I.n I.g I.w I.ℓ hn hg hw hℓ
  have hlt : (∑ ω ∈ d.earChoices I S, ((earMeetPairs S ω).card : ℝ)) / (d.earChoices I S).card <
      (I.NI : ℝ) / 2 := by
    have : ((2 * I.NI).choose 2 : ℝ) * I.rho0 = (2 * (I.NI : ℝ) - 1) / 4 := hp1
    linarith
  have hne : (d.earChoices I S).Nonempty := by
    unfold PrepData.earChoices
    rw [Fintype.piFinset_nonempty]
    intro b
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte]
      rw [← Finset.card_pos, (hd.2.2.2 b.val b.2).1]; exact hF0
    · simp [hb]
  -- a choice with fewer than `N_I/2` meeting pairs
  obtain ⟨ω, hω, hωlt⟩ : ∃ ω ∈ d.earChoices I S, ((earMeetPairs S ω).card : ℝ) < (I.NI : ℝ) / 2 := by
    by_contra hcon
    push Not at hcon
    have hsum := Finset.card_nsmul_le_sum (d.earChoices I S) (fun ω => ((earMeetPairs S ω).card : ℝ))
      ((I.NI : ℝ) / 2) hcon
    have hc : (0 : ℝ) < (d.earChoices I S).card := by exact_mod_cast hne.card_pos
    rw [nsmul_eq_mul] at hsum
    rw [div_lt_iff₀ hc] at hlt
    linarith
  refine ⟨ω, hω, hωlt, ?_⟩
  -- delete the first index of each meeting pair
  set T := (earMeetPairs S ω).image Prod.fst with hT
  refine ⟨S \ T, Finset.sdiff_subset, ?_, ?_⟩
  · have hTc : T.card ≤ (earMeetPairs S ω).card := Finset.card_image_le
    have hTr : (T.card : ℝ) < (I.NI : ℝ) / 2 := lt_of_le_of_lt (by exact_mod_cast hTc) hωlt
    have hTN : T.card ≤ I.NI := by
      have : (T.card : ℝ) ≤ I.NI := by
        have : (0 : ℝ) ≤ I.NI := by positivity
        linarith
      exact_mod_cast this
    have := Finset.le_card_sdiff T S
    omega
  · intro b hb c hc hbc
    rw [Finset.disjoint_left]
    intro v hvb hvc
    have hbS := (Finset.mem_sdiff.1 hb).1
    have hcS := (Finset.mem_sdiff.1 hc).1
    rcases lt_or_gt_of_ne hbc with h | h
    · apply (Finset.mem_sdiff.1 hb).2
      refine Finset.mem_image.2 ⟨(b, c), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hbS, hcS⟩, h,
        v, List.mem_toFinset.1 hvb, List.mem_toFinset.1 hvc⟩
    · apply (Finset.mem_sdiff.1 hc).2
      refine Finset.mem_image.2 ⟨(c, b), ?_, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hcS, hbS⟩, h,
        v, List.mem_toFinset.1 hvc, List.mem_toFinset.1 hvb⟩

/-- Proof of `lem_prep_cycles.step_3` (lines 5715-5716), from `eq_prep_ear`, `par_prep_select.W_pm` and `sec_prep_ears.segments_blocks` (`P[en(e_b),st(e_b)] = W_b[en(e_b),st(e_b)]` runs through `X_b`). Tacit hypothesis added: `sec_prep_ears.ears_disjoint` (the ear `e_b` is a path of `D`, so `C_b` is a cycle of `D`). Tacit uses of Section 3.1 claims (hypotheses): `sec_prelim_digraphs.subpath_wd` (the subpath `P[en(e_b),st(e_b)]` is a path from `en(e_b)` to `st(e_b)`) and `sec_prelim_digraphs.concat_wd` (followed by `e_b`, it is a closed walk, which gives the cycle `C_b`). -/
theorem Paper.Proofs.lem_prep_cycles.step_3 (hear : Paper.Statements.eq_prep_ear)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hed : Paper.Statements.sec_prep_ears.ears_disjoint)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_prep_cycles.step_3 := by
  intro V _ D I J d hst hd S hS hSc S' hS'S hS'c e he hdisj b hb
  classical
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  have heb : e b ∈ d.ears b.val := he b hb
  obtain ⟨x, y, hx, hy, hint, hxP, hyM⟩ := hear V D I J d hst hd b.val b.2 (e b) heb
  have hep : IsPath D (e b) := (hed V D I J d hst hd b.val b.2).1 _ heb
  have hcn : d.chosen b.val < I.ng := hsc.1 b.val b.2
  obtain ⟨hWp, hWP⟩ : IsPath D (d.cseg I b.val) ∧ d.cseg I b.val <:+: I.P :=
    (hsb V D I J hst).2.1 _ hcn
  have hsplit : d.cseg I b.val = d.wminus I b.val ++ d.lightBlock I b.val ++ d.wplus I b.val :=
    (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc b.val b.2).1
  have hPn : I.P.Nodup := hst.2.2.2.2.2.1.2
  have hyW : y ∈ d.cseg I b.val := by rw [hsplit]; simp [hyM]
  have hxW : x ∈ d.cseg I b.val := by rw [hsplit]; simp [hxP]
  have hnd : (d.wminus I b.val ++ d.lightBlock I b.val ++ d.wplus I b.val).Nodup := hsplit ▸ hWp.2
  have hpre : Precedes (d.cseg I b.val) y x := by
    rw [hsplit]; exact Paper.Lib.Prep2.precedes_append₃ hnd hyM hxP
  have hL : subpath I.P y x = subpath (d.cseg I b.val) y x :=
    Paper.Lib.Prep2.subpath_of_infix hWP hPn hyW hxW
  have hLp : IsPath D (subpath I.P y x) := hL ▸ Paper.Lib.IsPath.subpath hsw hWp hyW (Or.inr hpre)
  have hLs : StartsAt (subpath I.P y x) y :=
    hL ▸ Paper.Lib.startsAt_subpath' hsw hWp.2 hyW (Or.inr hpre)
  have hLe : EndsAt (subpath I.P y x) x := hL ▸ Paper.Lib.endsAt_subpath' hsw hWp.2 hyW (Or.inr hpre)
  have hLW : ∀ z ∈ subpath I.P y x, z ∈ d.cseg I b.val :=
    fun z hz => Paper.Lib.mem_of_mem_subpath (hL ▸ hz)
  have hXL : d.lightBlock I b.val <:+: subpath I.P y x := by
    rw [hL, hsplit]; exact Paper.Lib.Prep2.infix_subpath_append₃ hnd hyM hxP
  have hWW : ∀ z ∈ d.cseg I b.val, z ∈ d.WWall I := fun z hz =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, List.mem_toFinset.2 hz⟩
  have hxe : x ∈ e b := Paper.Lib.StartsAt.mem hx
  have hye : y ∈ e b := Paper.Lib.EndsAt.mem hy
  have hinter : (subpath I.P y x).toFinset ∩ (e b).toFinset = {x, y} := by
    ext z
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hzL, hze⟩
      have hzI : z ∈ (e b).toFinset ∩ d.WWall I :=
        Finset.mem_inter.2 ⟨List.mem_toFinset.2 hze, hWW z (hLW z hzL)⟩
      rw [hint] at hzI; simpa using hzI
    · rintro (rfl | rfl)
      · exact ⟨Paper.Lib.EndsAt.mem hLe, hxe⟩
      · exact ⟨Paper.Lib.StartsAt.mem hLs, hye⟩
  have hxy : y ≠ x := hpre.1
  -- the cycle `C_b`
  have hcE : EndsAt (concat (subpath I.P y x) (e b)) y :=
    Paper.Lib.EndsAt.concat hcw hLp.1 hep.1 hLe hx hy
  have hcW : IsWalk D (concat (subpath I.P y x) (e b)) :=
    Paper.Lib.IsWalk.concat hcw hLp.1 hep.1 hLe hx
  set C := (concat (subpath I.P y x) (e b)).dropLast with hC
  have hCy : concat (subpath I.P y x) (e b) = C ++ [y] := Paper.Lib.EndsAt.eq_dropLast_append hcE
  have hetl : (e b).tail ≠ [] := by
    intro h
    have := Paper.Lib.StartsAt.eq_cons hx
    rw [h] at this
    rw [this] at hy
    simp [EndsAt] at hy
    exact hxy hy.symm
  have hCeq : C = subpath I.P y x ++ (e b).tail.dropLast := by
    rw [hC, Paper.Lib.concat_eq, List.dropLast_append_of_ne_nil hetl]
  have hen := hep.2
  rw [Paper.Lib.StartsAt.eq_cons hx] at hen
  have hxt : x ∉ (e b).tail := (List.nodup_cons.1 hen).1
  have htn : (e b).tail.Nodup := (List.nodup_cons.1 hen).2
  have hty : EndsAt (e b).tail y := by
    have := hy
    rw [Paper.Lib.StartsAt.eq_cons hx] at this
    exact (Paper.Lib.endsAt_cons_of_ne_nil hetl).1 this
  have htsplit := Paper.Lib.EndsAt.eq_dropLast_append hty
  have hyt : y ∉ (e b).tail.dropLast := by
    have h' := htn; rw [htsplit] at h'
    exact fun h => List.disjoint_of_nodup_append h' h (List.mem_singleton_self _)
  have hCn : C.Nodup := by
    rw [hCeq, List.nodup_append]
    refine ⟨hLp.2, htn.sublist (List.dropLast_sublist _), ?_⟩
    intro z hz w hw hzw
    subst hzw
    have hzi : z ∈ (subpath I.P y x).toFinset ∩ (e b).toFinset := Finset.mem_inter.2
      ⟨List.mem_toFinset.2 hz, List.mem_toFinset.2
        (List.mem_of_mem_tail (List.mem_of_mem_dropLast hw))⟩
    rw [hinter] at hzi
    rcases Finset.mem_insert.1 hzi with rfl | h
    · exact hxt (List.mem_of_mem_dropLast hw)
    · rw [Finset.mem_singleton.1 h] at hw; exact hyt hw
  have hL2 : 2 ≤ (subpath I.P y x).length := by
    have h1 := Paper.Lib.StartsAt.eq_cons hLs
    rcases hT : (subpath I.P y x).tail with _ | ⟨c, T⟩
    · rw [hT] at h1; rw [h1] at hLe; simp [EndsAt] at hLe; exact absurd hLe hxy
    · rw [h1, hT]; simp
  have hC2 : 2 ≤ C.length := by rw [hCeq, List.length_append]; omega
  have hCs : StartsAt C y := by
    rw [hCeq]; exact Paper.Lib.StartsAt.append hLs _
  obtain ⟨hcyc, hcg⟩ := Paper.Lib.Prep2.isCycle_of_walk_append hCs hC2 hCn (hCy ▸ hcW)
  have hEC : earCycleGraph I.P (e b) = (listGraph (subpath I.P y x)).union (listGraph (e b)) :=
    Paper.Lib.Prep2.earCycleGraph_eq hx hy
  refine ⟨⟨x, y, hx, hy, hXL, hinter⟩, ⟨C, hcyc, ?_⟩, ?_⟩
  · rw [hcg, ← hCy, Paper.Lib.Prep2.listGraph_concat hLe hx, hEC]
  · rw [hEC]
    exact Paper.Lib.IsSubgraph.trans (Paper.Lib.listGraph_isSubgraph_of_infix hXL)
      (Paper.Lib.isSubgraph_union_left _ _)

/-- Proof of `lem_prep_cycles.step_4` (line 5717), from `sec_prep_ears.segments_disjoint` and `sec_prep_ears.ears_miss`. Tacit hypotheses added: `eq_prep_ear`, `par_prep_select.W_pm` and `sec_prep_ears.segments_blocks` give `V(C_b) ⊆ V(W_b) ∪ V(e_b)`. -/
theorem Paper.Proofs.lem_prep_cycles.step_4 (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (hem : Paper.Statements.sec_prep_ears.ears_miss) (hear : Paper.Statements.eq_prep_ear)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.lem_prep_cycles.step_4 := by
  intro V _ D I J d hst hd S hS hSc S' hS'S hS'c e he hdisj b hb c hc hbc
  classical
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  have hPn : I.P.Nodup := hst.2.2.2.2.2.1.2
  -- the vertices of `C_b` lie on `W_b` or on `e_b`
  have hsub : ∀ a ∈ S', ∀ z ∈ (earCycleGraph I.P (e a)).verts, z ∈ d.cseg I a.val ∨ z ∈ e a := by
    intro a ha z hz
    obtain ⟨x, y, hx, hy, -, hxP, hyM⟩ := hear V D I J d hst hd a.val a.2 (e a) (he a ha)
    have hcn : d.chosen a.val < I.ng := hsc.1 a.val a.2
    obtain ⟨hWp, hWP⟩ : IsPath D (d.cseg I a.val) ∧ d.cseg I a.val <:+: I.P :=
      (hsb V D I J hst).2.1 _ hcn
    have hsplit : d.cseg I a.val = d.wminus I a.val ++ d.lightBlock I a.val ++ d.wplus I a.val :=
      (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc a.val a.2).1
    have hyW : y ∈ d.cseg I a.val := by rw [hsplit]; simp [hyM]
    have hxW : x ∈ d.cseg I a.val := by rw [hsplit]; simp [hxP]
    rw [Paper.Lib.Prep2.earCycleGraph_eq hx hy, Paper.Lib.Digraph.union_verts, Finset.mem_union,
      Paper.Lib.listGraph_verts, Paper.Lib.listGraph_verts, List.mem_toFinset, List.mem_toFinset,
      Paper.Lib.Prep2.subpath_of_infix hWP hPn hyW hxW] at hz
    rcases hz with hz | hz
    · exact Or.inl (Paper.Lib.mem_of_mem_subpath hz)
    · exact Or.inr hz
  have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hWd := (hsd V D I J hst).1 _ (hsc.1 _ b.2) _ (hsc.1 _ c.2) (hsc.2 _ b.2 _ c.2 hbc').1
  have hmb := (hem V D I J d hst hd b.val b.2 (e b) (he b hb)).2 c.val c.2 (Ne.symm hbc')
  have hmc := (hem V D I J d hst hd c.val c.2 (e c) (he c hc)).2 b.val b.2 hbc'
  rw [VDisjoint, Finset.disjoint_left]
  intro z hzb hzc
  rcases hsub b hb z hzb with h1 | h1 <;> rcases hsub c hc z hzc with h2 | h2
  · exact Finset.disjoint_left.1 hWd (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  · exact Finset.disjoint_left.1 hmc (List.mem_toFinset.2 h2) (List.mem_toFinset.2 h1)
  · exact Finset.disjoint_left.1 hmb (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  · exact Finset.disjoint_left.1 (hdisj b hb c hc hbc) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)


/-! ### Section 8.4: the closed outcome (`lem:prep-closed`), up to the heavy cycles -/

/-- Proof of `lem_prep_closed` (lines 5733-5856), assembled from `lem_prep_cycles` and steps 5, 6, 10, 11, 12, 13 and 14. -/
theorem Paper.Proofs.lem_prep_closed
    (hcy : Paper.Statements.lem_prep_cycles) (h5 : Paper.Statements.lem_prep_closed.step_5) (h6 : Paper.Statements.lem_prep_closed.step_6)
    (h10 : Paper.Statements.lem_prep_closed.step_10) (h11 : Paper.Statements.lem_prep_closed.step_11)
    (h12 : Paper.Statements.lem_prep_closed.step_12) (h13 : Paper.Statements.lem_prep_closed.step_13)
    (h14 : Paper.Statements.lem_prep_closed.step_14) :
    Paper.Statements.lem_prep_closed := by
  intro V _ D I J d hst hd S hS hSc
  classical
  obtain ⟨S', hS'S, hS'c, e, he⟩ := hcy V D I J d hst hd S hS hSc
  have hcs : IsClosedSetting D I J d S S' e := ⟨hst, hd, hS, hSc, hS'S, hS'c, he⟩
  obtain ⟨Ab, hAb⟩ := h5 V D I J d S S' e hcs
  have h6' := h6 V D I J d S S' e hcs Ab hAb
  choose R hR using h6'
  let Rl : Fin I.r → Fin I.r → Finset (List V) := fun b c =>
    if h : b ∈ S' ∧ c ∈ S' ∧ b ≠ c then R b h.1 c h.2.1 h.2.2 else ∅
  have hRl : IsPortalLinkages D I S' e Ab Rl := by
    intro b hb c hc hbc
    have : b ∈ S' ∧ c ∈ S' ∧ b ≠ c := ⟨hb, hc, hbc⟩
    simp only [Rl, this, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    exact hR b hb c hc hbc
  obtain ⟨π, hπ⟩ := h10 V D I J d S S' e hcs Ab Rl hAb hRl
  obtain ⟨⟨N, hN, hNS⟩, -⟩ := h11 V D I J d S S' e hcs Ab Rl hAb hRl π hπ
  have h12' := h12 V D I J d S S' e hcs Ab Rl hAb hRl π hπ
  have hRet : ∀ ij ∈ J, ∃ Ret : Finset (List V), Ret ⊆ Rl (π ij.1).1 (π ij.2).1 \
      I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2 ∧
      Ret.card = I.g := by
    intro ij hij
    exact Finset.exists_subset_card_eq (h12' ij hij).2.2
  choose Ret hRet1 hRet2 using hRet
  refine ⟨N, hNS, fun i => ?_, ?_⟩
  · rw [(hN i).1]
    exact (he.1 (π i).1 (π i).2).2.1
  · refine ⟨fun ij => if h : ij ∈ J then linkTrim (Ret ij h)
        (earCycleGraph I.P (e (π ij.1).1)).verts (earCycleGraph I.P (e (π ij.2).1)).verts else ∅,
      hst.2.1, hst.2.2.2.2.1.1, ?_⟩
    intro ij hij
    simp only [hij, ↓reduceDIte]
    obtain ⟨hL, hLc, hLm⟩ := h13 V D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij (Ret ij hij)
      (hRet1 ij hij) (hRet2 ij hij)
    refine ⟨h14 V D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij (Ret ij hij) (hRet1 ij hij)
      (hRet2 ij hij), ?_, hLc, ?_⟩
    · rw [(hN ij.1).2.2, (hN ij.2).2.1]; exact hL
    · intro Q hQ v hv hvX
      apply hLm Q hQ v hv
      unfold NodeSystem.XX at hvX
      simpa [(hN _).1] using hvX

/-- Proof of `lem_prep_closed.carriers` (remark at lines 5472-5473 for the proof of `lem:prep-closed`), assembled from the same claims; step 11 gives `Arr_i = Dep_i = V(D_i)`. -/
theorem Paper.Proofs.lem_prep_closed.carriers
    (hcy : Paper.Statements.lem_prep_cycles) (h5 : Paper.Statements.lem_prep_closed.step_5) (h6 : Paper.Statements.lem_prep_closed.step_6)
    (h10 : Paper.Statements.lem_prep_closed.step_10) (h11 : Paper.Statements.lem_prep_closed.step_11)
    (h12 : Paper.Statements.lem_prep_closed.step_12) (h13 : Paper.Statements.lem_prep_closed.step_13)
    (h14 : Paper.Statements.lem_prep_closed.step_14) :
    Paper.Statements.lem_prep_closed.carriers := by
  intro V _ D I J d hst hd S hS hSc
  classical
  obtain ⟨S', hS'S, hS'c, e, he⟩ := hcy V D I J d hst hd S hS hSc
  have hcs : IsClosedSetting D I J d S S' e := ⟨hst, hd, hS, hSc, hS'S, hS'c, he⟩
  obtain ⟨Ab, hAb⟩ := h5 V D I J d S S' e hcs
  have h6' := h6 V D I J d S S' e hcs Ab hAb
  choose R hR using h6'
  let Rl : Fin I.r → Fin I.r → Finset (List V) := fun b c =>
    if h : b ∈ S' ∧ c ∈ S' ∧ b ≠ c then R b h.1 c h.2.1 h.2.2 else ∅
  have hRl : IsPortalLinkages D I S' e Ab Rl := by
    intro b hb c hc hbc
    have : b ∈ S' ∧ c ∈ S' ∧ b ≠ c := ⟨hb, hc, hbc⟩
    simp only [Rl, this, and_self, ne_eq, not_false_eq_true, ↓reduceDIte]
    exact hR b hb c hc hbc
  obtain ⟨π, hπ⟩ := h10 V D I J d S S' e hcs Ab Rl hAb hRl
  obtain ⟨⟨N, hN, hNS⟩, -⟩ := h11 V D I J d S S' e hcs Ab Rl hAb hRl π hπ
  have h12' := h12 V D I J d S S' e hcs Ab Rl hAb hRl π hπ
  have hRet : ∀ ij ∈ J, ∃ Ret : Finset (List V), Ret ⊆ Rl (π ij.1).1 (π ij.2).1 \
      I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2 ∧
      Ret.card = I.g := by
    intro ij hij
    exact Finset.exists_subset_card_eq (h12' ij hij).2.2
  choose Ret hRet1 hRet2 using hRet
  refine ⟨N, hNS, fun i => ?_, ?_⟩
  · obtain ⟨hc, ha, hdp⟩ := hN i
    refine ⟨?_, by rw [ha, hc], by rw [hdp, hc]⟩
    rw [hc]
    exact (he.1 (π i).1 (π i).2).2.1
  · refine ⟨fun ij => if h : ij ∈ J then linkTrim (Ret ij h)
        (earCycleGraph I.P (e (π ij.1).1)).verts (earCycleGraph I.P (e (π ij.2).1)).verts else ∅,
      hst.2.1, hst.2.2.2.2.1.1, ?_⟩
    intro ij hij
    simp only [hij, ↓reduceDIte]
    obtain ⟨hL, hLc, hLm⟩ := h13 V D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij (Ret ij hij)
      (hRet1 ij hij) (hRet2 ij hij)
    refine ⟨h14 V D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij (Ret ij hij) (hRet1 ij hij)
      (hRet2 ij hij), ?_, hLc, ?_⟩
    · rw [(hN ij.1).2.2, (hN ij.2).2.1]; exact hL
    · intro Q hQ v hv hvX
      apply hLm Q hQ v hv
      unfold NodeSystem.XX at hvX
      simpa [(hN _).1] using hvX

/-- Proof of `lem_prep_closed.step_2` (lines 5738-5739), from `eq_prep_ear` and `par_prep_select.W_pm`. Tacit hypotheses added: `sec_prep_ears.segments_blocks` (`P[en(e_b),s_b]` lies on `W_b`, so it meets `e_b` only in its ends) and `sec_prep_ears.ears_disjoint` (`e_b` is a path of `D`). Tacit uses of Section 3.1 claims (hypotheses): `sec_prelim_digraphs.subpath_wd` (`P[en(e_b),s_b]` is a path from `en(e_b)` to `s_b`, and so is its part `P[en(e_b),s_b^-]`) and `sec_prelim_digraphs.concat_wd` (`X'_b` is `e_b` followed by `P[en(e_b),s_b^-]`, a walk from `s_b` to `s_b^-`). -/
theorem Paper.Proofs.lem_prep_closed.step_2 (hear : Paper.Statements.eq_prep_ear)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hed : Paper.Statements.sec_prep_ears.ears_disjoint)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_prep_closed.step_2 := by
  intro V _ D I J d S S' e hcs b hb
  classical
  obtain ⟨hst, hd, -, -, -, -, he⟩ := hcs
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  have heb : e b ∈ d.ears b.val := (he.1 b hb).1
  obtain ⟨x, y', hx, hy', hint, hxP, hyM⟩ := hear V D I J d hst hd b.val b.2 (e b) heb
  have hep : IsPath D (e b) := (hed V D I J d hst hd b.val b.2).1 _ heb
  have hcn : d.chosen b.val < I.ng := hsc.1 b.val b.2
  obtain ⟨hWp, hWP⟩ : IsPath D (d.cseg I b.val) ∧ d.cseg I b.val <:+: I.P := (hsb V D I J hst).2.1 _ hcn
  have hsplit : d.cseg I b.val = d.wminus I b.val ++ d.lightBlock I b.val ++ d.wplus I b.val :=
    (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc b.val b.2).1
  have hPn : I.P.Nodup := hst.2.2.2.2.2.1.2
  have hyW : y' ∈ d.cseg I b.val := by rw [hsplit]; simp [hyM]
  have hxW : x ∈ d.cseg I b.val := by rw [hsplit]; simp [hxP]
  have hpre : Precedes (d.cseg I b.val) y' x := by
    have hnd := hWp.2; rw [hsplit] at hnd ⊢
    exact Paper.Lib.Prep2.precedes_append₃ hnd hyM hxP
  have hL : subpath I.P y' x = subpath (d.cseg I b.val) y' x :=
    Paper.Lib.Prep2.subpath_of_infix hWP hPn hyW hxW
  set L := subpath I.P y' x with hLdef
  have hLp : IsPath D L := hL ▸ Paper.Lib.IsPath.subpath hsw hWp hyW (Or.inr hpre)
  have hLs : StartsAt L y' := hL ▸ Paper.Lib.startsAt_subpath' hsw hWp.2 hyW (Or.inr hpre)
  have hLe : EndsAt L x := hL ▸ Paper.Lib.endsAt_subpath' hsw hWp.2 hyW (Or.inr hpre)
  have hLW : ∀ z ∈ L, z ∈ d.cseg I b.val := fun z hz => Paper.Lib.mem_of_mem_subpath (hL ▸ hz)
  have hxy : y' ≠ x := hpre.1
  set L' := L.dropLast with hL'
  have hLsplit : L = L' ++ [x] := Paper.Lib.EndsAt.eq_dropLast_append hLe
  have hL'ne : L' ≠ [] := by
    intro h; rw [h] at hLsplit; rw [hLsplit] at hLs; simp [StartsAt] at hLs; exact hxy hLs.symm
  have hL's : StartsAt L' y' := by
    rw [hLsplit, Paper.Lib.startsAt_append_of_ne_nil hL'ne] at hLs; exact hLs
  have hL'w : IsWalk D L' :=
    (Paper.Lib.PrelimDigraphs.isPath_of_infix hsw hLp (List.dropLast_prefix L).isInfix hL'ne).1
  have hLn : (L' ++ [x]).Nodup := hLsplit ▸ hLp.2
  have hx' : (e b).head? = some x := hx
  have hy'' : (e b).getLast? = some y' := hy'
  have hcut : cutCycle I.P (e b) = concat (e b) L' := by
    unfold cutCycle; rw [hx', hy'']; rfl
  have hWW : ∀ z ∈ d.cseg I b.val, z ∈ d.WWall I := fun z hz =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, List.mem_toFinset.2 hz⟩
  have hmem : ∀ z, z ∈ concat (e b) L' ↔ z ∈ e b ∨ z ∈ L' := fun z => Paper.Lib.mem_concat hy' hL's
  refine ⟨?_, ?_, x, ?_⟩
  · rw [hcut]
    refine ⟨Paper.Lib.IsWalk.concat hcw hep.1 hL'w hy' hL's, ?_⟩
    rw [Paper.Lib.concat_eq, List.nodup_append]
    have hL'n : L'.Nodup := List.Nodup.of_append_left hLn
    refine ⟨hep.2, hL'n.sublist (List.tail_sublist _), ?_⟩
    intro z hz w hw hzw
    subst hzw
    have hzL : z ∈ L := by rw [hLsplit]; exact List.mem_append_left _ (List.mem_of_mem_tail hw)
    have hzI : z ∈ (e b).toFinset ∩ d.WWall I :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 hz, hWW z (hLW z hzL)⟩
    rw [hint] at hzI
    rcases Finset.mem_insert.1 hzI with rfl | hzy
    · exact List.disjoint_of_nodup_append hLn (List.mem_of_mem_tail hw) (List.mem_singleton_self _)
    · rw [Finset.mem_singleton.1 hzy] at hw
      have := Paper.Lib.StartsAt.eq_cons hL's
      rw [this] at hL'n
      exact (List.nodup_cons.1 hL'n).1 hw
  · rw [hcut]
    ext z
    simp only [List.mem_toFinset, hmem, earCycleGraph, hx', hy'', Digraph.union,
      Finset.mem_union, Paper.Lib.mem_listGraph_verts]
    rw [← hLdef, hLsplit]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    · rintro ((h | rfl) | h)
      · exact Or.inr h
      · exact Or.inl (Paper.Lib.StartsAt.mem hx)
      · exact Or.inl h
  · obtain ⟨y0, hy0⟩ := Paper.Lib.exists_endsAt hL'ne
    refine ⟨y0, hx, hcut ▸ Paper.Lib.StartsAt.concat hcw hep.1 hL'w hy' hL's hx,
      hcut ▸ Paper.Lib.EndsAt.concat hcw hep.1 hL'w hy' hL's hy0, ?_⟩
    have h1 : L = L'.dropLast ++ [y0, x] := by
      rw [hLsplit, Paper.Lib.EndsAt.eq_dropLast_append hy0]; simp
    have h2 : [y0, x] <:+: L := by rw [h1]; exact ⟨L'.dropLast, [], by simp⟩
    exact h2.trans (Paper.Lib.subpath_infix _ _ _)

/-- Proof of `lem_prep_closed.step_3` (line 5740), from `lem_prep_closed.step_2` (`V(X'_b) = V(C_b)`) and the disjointness of the cycles. -/
theorem Paper.Proofs.lem_prep_closed.step_3 (h2 : Paper.Statements.lem_prep_closed.step_2) :
    Paper.Statements.lem_prep_closed.step_3 := by
  intro V _ D I J d S S' e hcs
  have hdisj : ∀ b ∈ S', ∀ c ∈ S', b ≠ c →
      Disjoint (cutCycle I.P (e b)).toFinset (cutCycle I.P (e c)).toFinset := by
    intro b hb c hc hbc
    rw [(h2 V D I J d S S' e hcs b hb).2.1, (h2 V D I J d S S' e hcs c hc).2.1]
    exact hcs.2.2.2.2.2.2.2 b hb c hc hbc
  refine ⟨⟨?_, ?_⟩, hdisj⟩
  · intro Q hQ
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hQ
    exact (h2 V D I J d S S' e hcs b hb).1
  · intro Q hQ Q' hQ' hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact hdisj b hb c hc (fun h => hne (h ▸ rfl))

/-- Proof of `lem_prep_closed.step_4_on_segment` (line 5742), from `eq_prep_ear` (`s_b ∈ W_b^+`), `par_prep_select.W_pm` (`W_b = W_b^- X_b W_b^+`: `W_b^+` lies after `X_b`, and `s_b` is not the first vertex of `W_b`, as `W_b^-` contains the block `X_{b,0}`) and `sec_prep_ears.segments_blocks` (`W_b` is a subpath of the path `P`, and `X_{b,0}` is a path; the predecessor of `s_b` on `P` is its predecessor on `W_b`, as `P` has no repeated vertex). -/
theorem Paper.Proofs.lem_prep_closed.step_4_on_segment (hear : Paper.Statements.eq_prep_ear)
    (hpm : Paper.Statements.par_prep_select.W_pm) (hsb : Paper.Statements.sec_prep_ears.segments_blocks) :
    Paper.Statements.lem_prep_closed.step_4_on_segment := by
  intro V _ D I J d S S' e hcs b hb x y hx hyx
  classical
  have hcs' := hcs
  obtain ⟨hst, hd, -, -, -, -, he⟩ := hcs'
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  have hP := hst.2.2.2.2.2.1
  have hcn : d.chosen b.val < I.ng := hsc.1 b.val b.2
  have hW : IsPath D (d.cseg I b.val) ∧ d.cseg I b.val <:+: I.P := (hsb V D I J hst).2.1 _ hcn
  have hsplit : d.cseg I b.val = d.wminus I b.val ++ d.lightBlock I b.val ++ d.wplus I b.val :=
    (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc b.val b.2).1
  obtain ⟨x', -, hx', -, -, hxP, -⟩ := hear V D I J d hst hd b.val b.2 (e b) (he.1 b hb).1
  rw [← Paper.Lib.StartsAt.unique hx hx'] at hxP
  have hxW : x ∈ d.cseg I b.val := by rw [hsplit]; simp [hxP]
  have hnot : ¬ StartsAt (d.cseg I b.val) x := by
    intro hs
    have hbp := ((hsb V D I J hst).2.2.2.1 _ hcn 0 (Nat.zero_le _)).1
    have hinf := (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc b.val b.2).2.1
    have hMne : d.wminus I b.val ≠ [] := by
      intro h; unfold PrepData.wminus at h; rw [h] at hinf
      exact Paper.Lib.IsPath.ne_nil hbp (List.eq_nil_of_infix_nil hinf)
    rw [hsplit, List.append_assoc, Paper.Lib.startsAt_append_of_ne_nil hMne] at hs
    have hnd := hW.1.2
    rw [hsplit] at hnd
    exact Finset.disjoint_left.1 (Paper.Lib.Prep2.disjoint_toFinset_of_nodup_append₃ hnd)
      (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hs)) (List.mem_toFinset.2 hxP)
  obtain ⟨y1, hy1⟩ := Paper.Lib.Prep2.exists_infix_pair_of_not_startsAt hxW hnot
  refine ⟨hxP, hxW, ?_⟩
  rw [Paper.Lib.Prep2.eq_of_infix_pair hP.2 hyx (hy1.trans hW.2)]
  exact hy1.subset (by simp)

/-- Proof of `lem_prep_closed.step_4` (lines 5741-5743), from `item_H3` with `𝓠₁ = 𝓠₂ = {W_b | b ∈ I'}`, with `sec_prep_ears.segments_blocks` (the segments are paths), `sec_prep_ears.segments_ends_in_A` (they start and end in `A`), `sec_prep_ears.segments_disjoint` (they are pairwise disjoint), `lem_prep_closed.step_4_on_segment` (`s_b` and `s_b^-` lie on `W_b`), `lem_prep_closed.step_2` (`X'_b` runs from `s_b` to `s_b^-`) and `lem_prep_closed.step_3` (`𝓩` is a linkage). -/
theorem Paper.Proofs.lem_prep_closed.step_4 (hH3 : Paper.Statements.item_H3)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hsA : Paper.Statements.sec_prep_ears.segments_ends_in_A)
    (hsd : Paper.Statements.sec_prep_ears.segments_disjoint)
    (h4s : Paper.Statements.lem_prep_closed.step_4_on_segment)
    (h2 : Paper.Statements.lem_prep_closed.step_2)
    (h3 : Paper.Statements.lem_prep_closed.step_3) :
    Paper.Statements.lem_prep_closed.step_4 := by
  intro V _ D I J d S S' e hcs
  classical
  have hcs' := hcs
  obtain ⟨hst, hd, -, -, -, -, -⟩ := hcs'
  have hd' := hd
  obtain ⟨-, -, hsc, -⟩ := hd'
  have hP := hst.2.2.2.2.2.1
  have hAD : I.A ⊆ D.verts :=
    fun a ha => Paper.Lib.IsPath.mem_verts hP (List.mem_toFinset.1 (hst.2.2.2.2.2.2.1 ha))
  have hlinked := hst.2.2.2.2.2.2.2.1
  have hcn : ∀ b : Fin I.r, d.chosen b.val < I.ng := fun b => hsc.1 b.val b.2
  have hW : ∀ b : Fin I.r, IsPath D (d.cseg I b.val) ∧ d.cseg I b.val <:+: I.P :=
    fun b => (hsb V D I J hst).2.1 _ (hcn b)
  -- distinct indices have disjoint segments
  have huniq : ∀ b c : Fin I.r, ∀ v, v ∈ d.cseg I b.val → v ∈ d.cseg I c.val → b = c := by
    intro b c v hb hc
    by_contra hbc
    have hbc' : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    exact Finset.disjoint_left.1 ((hsd V D I J hst).1 _ (hcn b) _ (hcn c) (hsc.2 _ b.2 _ c.2 hbc').1)
      (List.mem_toFinset.2 hb) (List.mem_toFinset.2 hc)
  -- the start and the end of `X'_b` lie on `W_b`
  have hF1 : ∀ b ∈ S', ∀ x, StartsAt (e b) x → x ∈ d.cseg I b.val := by
    intro b hb x hx
    obtain ⟨-, -, x0, y0, hx0, -, -, hyx⟩ := h2 V D I J d S S' e hcs b hb
    rw [Paper.Lib.StartsAt.unique hx hx0]
    exact (h4s V D I J d S S' e hcs b hb x0 y0 hx0 hyx).2.1
  have hF2 : ∀ b ∈ S', ∀ y, EndsAt (cutCycle I.P (e b)) y → y ∈ d.cseg I b.val := by
    intro b hb y hy
    obtain ⟨-, -, x0, y0, hx0, -, hy0, hyx⟩ := h2 V D I J d S S' e hcs b hb
    rw [Paper.Lib.EndsAt.unique hy hy0]
    exact (h4s V D I J d S S' e hcs b hb x0 y0 hx0 hyx).2.2
  have hF4 : ∀ v ∈ starts (zLink I.P S' e), ∃ b ∈ S', StartsAt (e b) v := by
    intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_starts.1 hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨-, -, x0, -, hx0, hcx0, -, -⟩ := h2 V D I J d S S' e hcs b hb
    exact ⟨b, hb, (Paper.Lib.StartsAt.unique hvQ hcx0) ▸ hx0⟩
  have hF5 : ∀ v ∈ ends (zLink I.P S' e), ∃ b ∈ S', EndsAt (cutCycle I.P (e b)) v := by
    intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := Paper.Lib.mem_ends.1 hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨b, hb, hvQ⟩
  set Qs := S'.image (fun b => d.cseg I b.val) with hQs
  have hQsL : IsLinkage D Qs := by
    refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hQ; exact (hW b).1
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      have hbc : b.val ≠ c.val := fun h => hne (by rw [h])
      exact (hsd V D I J hst).1 _ (hcn b) _ (hcn c) (hsc.2 _ b.2 _ c.2 hbc).1
  set q : V → List V := fun v =>
    if h : ∃ b, b ∈ S' ∧ v ∈ d.cseg I b.val then d.cseg I (Classical.choose h).val else [] with hqdef
  have hq : ∀ b ∈ S', ∀ v ∈ d.cseg I b.val, q v = d.cseg I b.val := by
    intro b hb v hv
    have h : ∃ b, b ∈ S' ∧ v ∈ d.cseg I b.val := ⟨b, hb, hv⟩
    simp only [hqdef, h, ↓reduceDIte]
    rw [huniq _ _ v (Classical.choose_spec h).2 hv]
  have hZ := (h3 V D I J d S S' e hcs).1
  obtain ⟨hanch, hheads, htails⟩ := hH3 V D I.A hAD hlinked Qs Qs (zLink I.P S' e) hQsL
    (by
      intro Q hQ
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hQ
      exact (hsA V D I J hst _ (hcn b)).1.1)
    hQsL
    (by
      intro Q hQ
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hQ
      exact (hsA V D I J hst _ (hcn b)).1.2)
    hZ
    (by
      intro v hv
      obtain ⟨b, hb, hvb⟩ := hF4 v hv
      exact ⟨_, Finset.mem_image_of_mem _ hb, hF1 b hb v hvb⟩)
    (by
      intro Q hQ u hu v hv huQ hvQ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨b1, hb1, hu1⟩ := hF4 u hu
      obtain ⟨b2, hb2, hv2⟩ := hF4 v hv
      have e1 := huniq _ _ u (hF1 b1 hb1 u hu1) huQ
      have e2 := huniq _ _ v (hF1 b2 hb2 v hv2) hvQ
      subst e1 e2
      exact Paper.Lib.StartsAt.unique hu1 hv2)
    (by
      intro v hv
      obtain ⟨b, hb, hvb⟩ := hF5 v hv
      exact ⟨_, Finset.mem_image_of_mem _ hb, hF2 b hb v hvb⟩)
    (by
      intro Q hQ u hu v hv huQ hvQ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨b1, hb1, hu1⟩ := hF5 u hu
      obtain ⟨b2, hb2, hv2⟩ := hF5 v hv
      have e1 := huniq _ _ u (hF2 b1 hb1 u hu1) huQ
      have e2 := huniq _ _ v (hF2 b2 hb2 v hv2) hvQ
      subst e1 e2
      exact Paper.Lib.EndsAt.unique hu1 hv2)
  refine ⟨hanch, ⟨fun v => densPrefixTo (q v) v, hheads q ?_, ?_⟩,
    ⟨fun v => densSuffixFrom (q v) v, htails q ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨b, hb, hvb⟩ := hF4 v hv
    rw [hq b hb v (hF1 b hb v hvb)]
    exact ⟨Finset.mem_image_of_mem _ hb, hF1 b hb v hvb⟩
  · intro b hb x hx
    simp only
    rw [hq b hb x (hF1 b hb x hx)]
  · intro v hv
    obtain ⟨b, hb, hvb⟩ := hF5 v hv
    rw [hq b hb v (hF2 b hb v hvb)]
    exact ⟨Finset.mem_image_of_mem _ hb, hF2 b hb v hvb⟩
  · intro b hb y hy
    simp only
    rw [hq b hb y (hF2 b hb y hy)]

/-- Proof of `lem_prep_closed.step_5` (lines 5744-5745), from `sec_prep_ears.segments_ends_in_A` (`|A ∩ V(X_b)| = 2F`) and `eq_prep_thresholds` (`m ≤ 8gN_I ≤ F`). -/
theorem Paper.Proofs.lem_prep_closed.step_5 (hA : Paper.Statements.sec_prep_ears.segments_ends_in_A)
    (hT : Paper.Statements.eq_prep_thresholds) :
    Paper.Statements.lem_prep_closed.step_5 := by
  intro V _ D I J d S S' e hcs
  obtain ⟨hn, hg, hw, hℓ, -⟩ := hcs.1
  obtain ⟨-, hlb, hsc, -⟩ := hcs.2.1
  obtain ⟨-, -, hNF, hmN⟩ := hT I.n I.g I.w I.ℓ hn hg hw hℓ
  have hex : ∀ b : Fin I.r, ∃ s : Finset V,
      s ⊆ I.A ∩ (d.lightBlock I b.val).toFinset ∧ s.card = I.m := by
    intro b
    have hcb : d.chosen b.val < I.ng := hsc.1 b.val b.2
    obtain ⟨hl1, hl2, -⟩ := hlb (d.chosen b.val) hcb
    have h2F := (hA V D I J hcs.1 (d.chosen b.val) hcb).2 (d.light (d.chosen b.val)) (by omega)
    apply Finset.exists_subset_card_eq
    unfold PrepData.lightBlock
    rw [h2F.2.2]
    have : I.m ≤ I.F := le_trans hmN hNF
    unfold PrepInput.m PrepInput.F at *
    omega
  choose Ab hAb using hex
  exact ⟨Ab, fun b _ => hAb b⟩

/-- Proof of `fig_prep_cut_cycle` (caption, lines 5810-5817), from `lem_prep_closed.step_2` (`X'_b` starts at `s_b`), `lem_prep_closed.step_4` (head and tail of `X'_b`), `eq_prep_ear`, `par_prep_select.W_pm` (`W_b = W_b^- X_b W_b^+`, so `X_b` lies on `P[en(e_b),s_b] = W_b[en(e_b),s_b]` between `en(e_b) ∈ W_b^-` and `s_b ∈ W_b^+`) and `sec_prep_ears.segments_ends_in_A`. Tacit hypotheses added: `sec_prep_ears.segments_blocks` (`P[en(e_b),s_b]` is a subpath of `W_b`) and `sec_prelim_digraphs.subpath_wd` (`P[en(e_b),s_b]` runs from `en(e_b)` to `s_b`). The figure belongs to the proof of `lem:prep-closed`, so the facts on `X_b` come from Section 8.1 and not from the steps of the proof of `lem:prep-cycles`. -/
theorem Paper.Proofs.fig_prep_cut_cycle (h2 : Paper.Statements.lem_prep_closed.step_2)
    (h4 : Paper.Statements.lem_prep_closed.step_4)
    (hear : Paper.Statements.eq_prep_ear) (hpm : Paper.Statements.par_prep_select.W_pm)
    (hsA : Paper.Statements.sec_prep_ears.segments_ends_in_A)
    (hsb : Paper.Statements.sec_prep_ears.segments_blocks)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.fig_prep_cut_cycle := by
  intro V _ D I J d S S' e hcs b hb x y' y hx hy' hy
  classical
  have hcs' := hcs
  obtain ⟨hst, hd, hS, hSc, hS'S, hS'c, he⟩ := hcs'
  have hd' := hd
  obtain ⟨hbl, hlb, hsc, hec⟩ := hd'
  have heb : e b ∈ d.ears b.val := (he.1 b hb).1
  obtain ⟨x0, y0, hx0, hy0, -, hxP, hyM⟩ := hear V D I J d hst hd b.val b.2 (e b) heb
  rw [← Paper.Lib.StartsAt.unique hx hx0] at hxP
  rw [← Paper.Lib.EndsAt.unique hy' hy0] at hyM
  have hcn : d.chosen b.val < I.ng := hsc.1 b.val b.2
  obtain ⟨hWp, hWP⟩ : IsPath D (d.cseg I b.val) ∧ d.cseg I b.val <:+: I.P :=
    (hsb V D I J hst).2.1 _ hcn
  have hsplit : d.cseg I b.val = d.wminus I b.val ++ d.lightBlock I b.val ++ d.wplus I b.val :=
    (hpm V D I J hst d.backLink d.light d.chosen hbl hlb hsc b.val b.2).1
  have hPn : I.P.Nodup := hst.2.2.2.2.2.1.2
  have hyW : y' ∈ d.cseg I b.val := by rw [hsplit]; simp [hyM]
  have hxW : x ∈ d.cseg I b.val := by rw [hsplit]; simp [hxP]
  have hnd : (d.wminus I b.val ++ d.lightBlock I b.val ++ d.wplus I b.val).Nodup := hsplit ▸ hWp.2
  have hpre : Precedes (d.cseg I b.val) y' x := by
    rw [hsplit]; exact Paper.Lib.Prep2.precedes_append₃ hnd hyM hxP
  have hL : subpath I.P y' x = subpath (d.cseg I b.val) y' x :=
    Paper.Lib.Prep2.subpath_of_infix hWP hPn hyW hxW
  -- the light block lies on `P[en(e_b),s_b] = W_b[en(e_b),s_b]`, hence on `X'_b`
  have hXL : d.lightBlock I b <:+: subpath I.P y' x := by
    rw [hL, hsplit]; exact Paper.Lib.Prep2.infix_subpath_append₃ hnd hyM hxP
  have hcut : cutCycle I.P (e b) = concat (e b) (subpath I.P y' x).dropLast :=
    Paper.Lib.Prep2.cutCycle_eq hx hy'
  set L := subpath I.P y' x with hLdef
  have hLs : StartsAt L y' := hL ▸ Paper.Lib.startsAt_subpath' hsw hWp.2 hyW (Or.inr hpre)
  have hLe : EndsAt L x := hL ▸ Paper.Lib.endsAt_subpath' hsw hWp.2 hyW (Or.inr hpre)
  have hLsplit : L = L.dropLast ++ [x] := Paper.Lib.EndsAt.eq_dropLast_append hLe
  have hL'ne : L.dropLast ≠ [] := by
    intro h; rw [h] at hLsplit; rw [hLsplit] at hLs; simp [StartsAt] at hLs; exact hpre.1 hLs.symm
  have hL's : StartsAt L.dropLast y' := by
    rw [hLsplit, Paper.Lib.startsAt_append_of_ne_nil hL'ne] at hLs; exact hLs
  have hLform : L = y' :: (L.dropLast.tail ++ [x]) := by
    conv_lhs => rw [hLsplit, Paper.Lib.StartsAt.eq_cons hL's]
    rfl
  have hyX : y' ∉ d.lightBlock I b.val := by
    intro h
    have := List.disjoint_of_nodup_append (List.Nodup.of_append_left hnd)
    exact this hyM h
  have hxX : x ∉ d.lightBlock I b.val := by
    intro h
    have := List.disjoint_of_nodup_append hnd
    exact this (List.mem_append_right _ h) hxP
  have hXM : d.lightBlock I b.val <:+: L.dropLast.tail := by
    rw [hLform] at hXL
    exact Paper.Lib.Prep2.infix_of_infix_cons_append hXL hyX hxX
  have hcs2 : StartsAt (cutCycle I.P (e b)) x := by
    obtain ⟨-, -, x2, -, hx2, hc2, -, -⟩ := h2 V D I J d S S' e hcs b hb
    rwa [Paper.Lib.StartsAt.unique hx hx2]
  have hZ : cutCycle I.P (e b) ∈ zLink I.P S' e := Finset.mem_image_of_mem _ hb
  obtain ⟨-, ⟨head, hhead, hheq⟩, ⟨tail, htail, hteq⟩⟩ := h4 V D I J d S S' e hcs
  have hxs : x ∈ starts (zLink I.P S' e) := Paper.Lib.mem_starts_of_startsAt hZ hcs2
  have hye : y ∈ ends (zLink I.P S' e) := Paper.Lib.mem_ends_of_endsAt hZ hy
  obtain ⟨-, ⟨a, ha, has⟩, hae⟩ := hhead.1 x hxs
  obtain ⟨-, hts, ⟨a', ha', hat⟩⟩ := htail.1 y hye
  rw [hheq b hb x hx] at has hae
  rw [hteq b hb y hy] at hts hat
  have hlb' := hlb (d.chosen b.val) hcn
  refine ⟨?_, ?_, ⟨(List.take_prefix _ _).isInfix, ⟨a, ha, has⟩, Paper.Lib.EndsAt.mem hae,
    Paper.Lib.StartsAt.mem hcs2⟩, ⟨(List.drop_suffix _ _).isInfix, ⟨a', ha', hat⟩,
    Paper.Lib.StartsAt.mem hts, Paper.Lib.EndsAt.mem hy⟩, ?_⟩
  · rw [hL]; exact Paper.Lib.subpath_infix _ _ _
  · rw [hcut, Paper.Lib.concat_eq]; exact hXM.trans ⟨e b, [], by simp⟩
  · exact ((hsA V D I J hst _ hcn).2 _ (by omega)).2.2

/-- Proof of `lem_prep_closed.step_6` (lines 5821-5822), from `lem_reroute_exists` (rerouting against `D(𝓩)`) and `lem_prep_closed.step_3` (`𝓩` is a linkage of `D`, so `D(𝓩)` is a subgraph of `D`; added). The claim `obs_full_linkage` is not needed (rerouting keeps the sets of starts and ends), nor `sec_prep_ears.segments_disjoint` (`A_b ∩ A_c = ∅` follows from the disjointness of the cycles `C_b ⊇ X_b ⊇ A_b`). Tacit use of a Section 3.1 claim (hypothesis): `sec_prelim_digraphs.path_subgraph` (the subgraph formed by the paths of `𝓩`, and by those of the linkage in `D`, is a subgraph of `D`, as `lem:reroute-exists` requires). -/
theorem Paper.Proofs.lem_prep_closed.step_6 (hRR : Paper.Statements.lem_reroute_exists)
    (h3 : Paper.Statements.lem_prep_closed.step_3)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_prep_closed.step_6 := by
  intro V _ D I J d S S' e hcs Ab hAb b hb c hc hbc
  have hlinked := hcs.1.2.2.2.2.2.2.2.1
  have hsub : ∀ x ∈ S', Ab x ⊆ (earCycleGraph I.P (e x)).verts := by
    intro x hx v hv
    apply ((hcs.2.2.2.2.2.2.1 x hx).2.2).1
    rw [Paper.Lib.mem_listGraph_verts]
    exact List.mem_toFinset.1 (Finset.mem_inter.1 ((hAb x hx).1 hv)).2
  have hdisj : Disjoint (Ab b) (Ab c) :=
    Finset.disjoint_of_subset_left (hsub b hb) (Finset.disjoint_of_subset_right (hsub c hc)
      (hcs.2.2.2.2.2.2.2 b hb c hc hbc))
  have hAbA : ∀ x ∈ S', Ab x ⊆ I.A := fun x hx v hv => (Finset.mem_inter.1 ((hAb x hx).1 hv)).1
  obtain ⟨R, hR, hRc⟩ := hlinked (Ab b) (hAbA b hb) (Ab c) (hAbA c hc) hdisj
    (by rw [(hAb b hb).2, (hAb c hc).2])
  have hG : (linkGraph (zLink I.P S' e)).IsSubgraph D :=
    Paper.Lib.linkGraph_isSubgraph hps fun Q hQ => (h3 V D I J d S S' e hcs).1.1 Q hQ
  obtain ⟨⟨R', hR'l, ⟨hR'c, hR's, hR'e⟩, hR'm⟩, -⟩ := hRR V D _ R hG hR.1
  have hU : (linkUnion R (linkGraph (zLink I.P S' e))).IsSubgraph D :=
    Paper.Lib.union_isSubgraph (Paper.Lib.IsLinkage.linkGraph_isSubgraph hps hR.1) hG
  refine ⟨R', ?_, by rw [hR'c, hRc, (hAb b hb).2], hR'm⟩
  rw [Paper.Lib.isXYLinkage_iff_starts_ends]
  refine ⟨Paper.Lib.IsLinkage.mono hU hR'l, ?_, ?_⟩
  · rw [hR's]; exact Paper.Lib.IsXYLinkage.starts_subset hR
  · rw [hR'e]; exact Paper.Lib.IsXYLinkage.ends_subset hR

/-- Proof of `lem_prep_closed.dense_hypotheses` (line 5824), from `lem_prep_closed.step_4`, `lem_prep_size` and `eq_prep_thresholds`. -/
theorem Paper.Proofs.lem_prep_closed.dense_hypotheses
    (h4 : Paper.Statements.lem_prep_closed.step_4) (hPS : Paper.Statements.lem_prep_size)
    (hT : Paper.Statements.eq_prep_thresholds) :
    Paper.Statements.lem_prep_closed.dense_hypotheses := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl b hb c hc hbc
  obtain ⟨hn, hg, hw, hℓ, -⟩ := hcs.1
  obtain ⟨hRX, hRc, hRm⟩ := hRl b hb c hc hbc
  have hS1' := hS1 I.n I.g I.w I.ℓ hn hg hw hℓ
  refine ⟨(h4 V D I J d S S' e hcs).1, hRX.1, hRm, hRc, ?_, ?_, hS1'.1, hS1'.2.1, ?_⟩
  · exact (Paper.Lib.IsXYLinkage.starts_subset hRX).trans
      (fun x hx => (Finset.mem_inter.1 ((hAb b hb).1 hx)).1)
  · exact (Paper.Lib.IsXYLinkage.ends_subset hRX).trans
      (fun x hx => (Finset.mem_inter.1 ((hAb c hc).1 hx)).1)
  · exact le_trans (le_max_right _ _) (hT I.n I.g I.w I.ℓ hn hg hw hℓ).1

/-- Proof of `eq_prep_heavy_cycles` (lines 5823-5828), by contradiction with the standing assumption "no good path": `lem_dense_anchored` applied to `𝓩` and `𝓡_{bc}` (hypotheses from `lem_prep_closed.dense_hypotheses`), with `γ(4w,δ₀) = γ₀` (`lem_prep_size`) and `b ↦ X'_b` injective (`lem_prep_closed.step_2`, `lem_prep_closed.step_3`). -/
theorem Paper.Proofs.eq_prep_heavy_cycles
    (hdh : Paper.Statements.lem_prep_closed.dense_hypotheses)
    (hda : Paper.Statements.lem_dense_anchored)
    (h2 : Paper.Statements.lem_prep_closed.step_2) (h3 : Paper.Statements.lem_prep_closed.step_3)
    (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.eq_prep_heavy_cycles := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl b hb c hc hbc
  classical
  obtain ⟨hn, hg, hw, hℓ, -, hP, hAP, hlinked, -, hngood⟩ := hcs.1
  obtain ⟨hanc, hRlin, hRmin, hRc, hRs, hRe, hδ, -, hnst⟩ := hdh V D I J d S S' e hcs Ab Rl hAb hRl
    b hb c hc hbc
  have hAD : I.A ⊆ D.verts := fun a ha => Paper.Lib.IsPath.mem_verts hP (List.mem_toFinset.1 (hAP ha))
  by_contra hcon
  rw [not_lt] at hcon
  apply hngood
  apply hda V D I.A hAD hlinked I.w I.ℓ I.delta0 hw hℓ hδ (zLink I.P S' e) (Rl b c) I.m hanc hRlin
    hRmin hRc hnst hRs hRe
  have hγ : densGamma (4 * I.w) (I.ℓ + 4) I.delta0 = (I.gamma0 : ℝ) :=
    (hS1 I.n I.g I.w I.ℓ hn hg hw hℓ).2.2.1
  rw [hγ]
  -- the map b ↦ X'_b is injective on S'
  have hinj : Set.InjOn (fun x => cutCycle I.P (e x)) (S' : Set (Fin I.r)) := by
    intro x hx y hy hxy
    by_contra hne
    have hdj := (h3 V D I J d S S' e hcs).2 x hx y hy hne
    have hpx := (h2 V D I J d S S' e hcs x hx).1
    obtain ⟨v, hv⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hpx)
    have hv1 : v ∈ (cutCycle I.P (e x)).toFinset := List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hv)
    have hv2 : v ∈ (cutCycle I.P (e y)).toFinset := by
      simp only at hxy; rw [← hxy]; exact hv1
    exact Finset.disjoint_left.1 hdj hv1 hv2
  have hsub : (I.heavySet S' e Rl b c).image (fun x => cutCycle I.P (e x)) ⊆
      (zLink I.P S' e).filter (fun Q => I.delta0 * I.m ≤ meetCount Q (Rl b c)) := by
    intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hxS, hxm⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hxS, ?_⟩
    have hn0 : (0 : ℝ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
    have hxm' : (I.m : ℝ) ≤ 2 * I.n * meetCount (cutCycle I.P (e x)) (Rl b c) := by
      exact_mod_cast hxm
    unfold PrepInput.delta0 prepDelta0
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hcard : (I.heavySet S' e Rl b c).card ≤
      ((zLink I.P S' e).filter (fun Q => I.delta0 * I.m ≤ meetCount Q (Rl b c))).card := by
    have hci := Finset.card_image_of_injOn (s := I.heavySet S' e Rl b c)
      (hinj.mono (fun x hx => (Finset.mem_filter.1 hx).1))
    rw [← hci]
    exact Finset.card_le_card hsub
  calc (I.gamma0 : ℝ) * I.m = ((I.gamma0 * I.m : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((I.heavySet S' e Rl b c).card : ℝ) := by exact_mod_cast hcon
    _ ≤ _ := by exact_mod_cast hcard


/-! ### Section 8.4: the random selection of the nodes -/

/-- Proof of `lem_prep_closed.step_8` (lines 5831-5836), from `eq_prep_heavy_cycles` and `lem_prep_size`: the selection measure is a product of uniform measures, the events are boxes, and their (conditional) probabilities are products (`Measure.pi_pi`). The claim `sec_prelim_textbook.independence_principle` is not needed: the independence of `π(k)` from `(π(i), π(j))` is built into the product measure. -/
theorem Paper.Proofs.lem_prep_closed.step_8 (hhc : Paper.Statements.eq_prep_heavy_cycles)
    (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_closed.step_8 := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl
  classical
  have ⟨hn, hg, hw, hℓ, ⟨hJd, _⟩, _⟩ := hcs.1
  have hS1' := hS1 I.n I.g I.w I.ℓ hn hg hw hℓ
  have hγ0 : 0 < I.gamma0 := hS1'.2.2.2.1
  have hm0 : 0 < I.m := hS1'.2.2.2.2.1
  have hNI : I.NI ≤ S'.card := hcs.2.2.2.2.2.1
  have hNIeq : I.NI = 128 * I.n * I.gamma0 * I.m := rfl
  have hS'pos : 0 < S'.card := by
    have : 0 < I.NI := by rw [hNIeq]; positivity
    omega
  have : Nonempty S' := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hS'pos; exact ⟨⟨x, hx⟩⟩
  set ν : Measure S' := uniformOn (Set.univ : Set S') with hν
  have hμ : prepSelectionMeasure I.n S' = Measure.pi (fun _ => ν) := rfl
  have hmeas : ∀ A : Set (Fin I.n → S'), MeasurableSet A := fun A => (Set.toFinite A).measurableSet
  have hν1 : ∀ x : S', ν {x} = 1 / S'.card := by
    intro x; rw [hν, uniformOn_univ, Measure.count_singleton, Fintype.card_coe]
  have hνu : ν Set.univ = 1 := measure_univ
  have hcard0 : (S'.card : ENNReal) ≠ 0 := by exact_mod_cast hS'pos.ne'
  have hν1ne : ∀ x : S', ν {x} ≠ 0 := by
    intro x; rw [hν1]; simp
  have hν1top : ∀ x : S', ν {x} ≠ ⊤ := by
    intro x; rw [hν1]; simp [hcard0]
  have hreal : (I.gamma0 * I.m : ℝ) / S'.card ≤ 1 / (128 * (I.n : ℝ)) := by
    have hn0 : (0 : ℝ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
    have hS' : (0 : ℝ) < S'.card := by exact_mod_cast hS'pos
    have hN : ((128 * I.n * I.gamma0 * I.m : ℕ) : ℝ) ≤ S'.card := by exact_mod_cast hNIeq ▸ hNI
    push_cast at hN
    rw [div_le_div_iff₀ hS' (by positivity)]
    nlinarith
  refine ⟨?_, hreal, ?_⟩
  · intro ij hij k hk1 hk2 b c
    have hne : ij.1 ≠ ij.2 := hJd ij hij
    set s : Set (Fin I.n → S') := {π | π ij.1 = b ∧ π ij.2 = c} with hs
    have hs' : s = Set.univ.pi (fun a => if a = ij.1 then {b} else if a = ij.2 then {c} else Set.univ) := by
      ext π
      simp only [hs, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
      constructor
      · rintro ⟨h1, h2⟩ a
        by_cases ha : a = ij.1
        · subst ha; simp [h1]
        · by_cases hb : a = ij.2
          · subst hb; simp [ha, h2]
          · simp [ha, hb]
      · intro h
        have h1 := h ij.1
        have h2 := h ij.2
        simp only [↓reduceIte, Set.mem_singleton_iff, hne.symm] at h1 h2
        exact ⟨h1, h2⟩
    have hμs : prepSelectionMeasure I.n S' s = ν {b} * ν {c} := by
      rw [hμ, hs', Measure.pi_pi]
      rw [show (fun a => ν (if a = ij.1 then {b} else if a = ij.2 then {c} else Set.univ)) =
          fun a => if a = ij.1 then ν {b} else if a = ij.2 then ν {c} else 1 by
        funext a; split_ifs <;> simp [hνu]]
      exact Paper.Lib.Prep2.prod_ite_two hne _ _
    rw [measureReal_def, cond_apply (hmeas s)]
    have h0 : (0 : ℝ) ≤ (I.gamma0 * I.m : ℝ) / S'.card := by positivity
    by_cases hbc : b = c
    · have : s ∩ prepEventSet S' (I.heavySet S' e Rl) (ij.1, ij.2, some k) = ∅ := by
        ext π
        simp only [hs, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩, h3, -⟩
        exact h3 (h1.trans (hbc.trans h2.symm))
      rw [this]; simpa using h0
    · set T : Finset S' := Finset.univ.filter (fun x : S' => x.val ∈ I.heavySet S' e Rl b.val c.val)
        with hT
      have hint : s ∩ prepEventSet S' (I.heavySet S' e Rl) (ij.1, ij.2, some k) =
          Set.univ.pi (fun a => if a = ij.1 then {b} else if a = ij.2 then {c}
            else if a = k then (T : Set S') else Set.univ) := by
        ext π
        simp only [hs, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff,
          prepEventSet]
        constructor
        · rintro ⟨⟨h1, h2⟩, -, h3⟩ a
          by_cases ha : a = ij.1
          · subst ha; simp [h1]
          · by_cases hb : a = ij.2
            · subst hb; simp [ha, h2]
            · by_cases hc : a = k
              · subst hc; simp [ha, hb, hT]; rw [h1, h2] at h3; exact h3
              · simp [ha, hb, hc]
        · intro h
          have h1 := h ij.1
          have h2 := h ij.2
          have h3 := h k
          simp only [↓reduceIte, Set.mem_singleton_iff, hne.symm, hk1, hk2] at h1 h2 h3
          simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h3
          refine ⟨⟨h1, h2⟩, ?_, ?_⟩
          · rw [h1, h2]; exact hbc
          · rw [h1, h2]; exact h3
      have hμi : prepSelectionMeasure I.n S'
          (s ∩ prepEventSet S' (I.heavySet S' e Rl) (ij.1, ij.2, some k)) =
          ν {b} * ν {c} * ν (T : Set S') := by
        rw [hint, hμ, Measure.pi_pi]
        rw [show (fun a => ν (if a = ij.1 then {b} else if a = ij.2 then {c}
            else if a = k then (T : Set S') else Set.univ)) =
            fun a => if a = ij.1 then ν {b} else if a = ij.2 then ν {c}
              else if a = k then ν (T : Set S') else 1 by
          funext a; split_ifs <;> simp [hνu]]
        exact Paper.Lib.Prep2.prod_ite_three hne hk1 hk2 _ _ _
      rw [hμs, hμi, ENNReal.inv_mul_cancel_left (mul_ne_zero (hν1ne b) (hν1ne c))
        (ENNReal.mul_ne_top (hν1top b) (hν1top c))]
      rw [hν, uniformOn_univ, Measure.count_apply_finset, Fintype.card_coe, ENNReal.toReal_div]
      simp only [ENNReal.toReal_natCast]
      have hbc' : b.val ≠ c.val := fun h => hbc (Subtype.ext h)
      have hH := hhc V D I J d S S' e hcs Ab Rl hAb hRl b.val b.2 c.val c.2 hbc'
      have hTc : T.card ≤ (I.heavySet S' e Rl b.val c.val).card := by
        apply Finset.card_le_card_of_injOn (fun x : S' => x.val)
        · intro x hx; simpa [hT] using hx
        · intro x _ y _ h; exact Subtype.ext h
      have hS' : (0 : ℝ) < S'.card := by exact_mod_cast hS'pos
      apply div_le_div_of_nonneg_right _ hS'.le
      have : (T.card : ℝ) < (I.gamma0 * I.m : ℕ) := by exact_mod_cast lt_of_le_of_lt hTc hH
      push_cast at this; linarith
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hU : prepEventSet S' (I.heavySet S' e Rl) (i, j, none) =
        ⋃ x : S', {π : Fin I.n → S' | π i = x ∧ π j = x} := by
      ext π; simp [prepEventSet]; exact eq_comm
    have hx : ∀ x : S', prepSelectionMeasure I.n S' {π : Fin I.n → S' | π i = x ∧ π j = x} =
        ν {x} * ν {x} := by
      intro x
      have : {π : Fin I.n → S' | π i = x ∧ π j = x} =
          Set.univ.pi (fun a => if a = i then {x} else if a = j then {x} else Set.univ) := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_imp_iff]
        constructor
        · rintro ⟨h1, h2⟩ a
          by_cases ha : a = i
          · subst ha; simp [h1]
          · by_cases hb : a = j
            · subst hb; simp [ha, h2]
            · simp [ha, hb]
        · intro h
          have h1 := h i
          have h2 := h j
          simp only [↓reduceIte, Set.mem_singleton_iff, hne.symm] at h1 h2
          exact ⟨h1, h2⟩
      rw [this, hμ, Measure.pi_pi]
      rw [show (fun a => ν (if a = i then {x} else if a = j then {x} else Set.univ)) =
          fun a => if a = i then ν {x} else if a = j then ν {x} else 1 by
        funext a; split_ifs <;> simp [hνu]]
      exact Paper.Lib.Prep2.prod_ite_two hne _ _
    rw [measureReal_def, hU, measure_iUnion (fun x y hxy => ?_) (fun x => hmeas _), tsum_fintype]
    · simp_rw [hx, hν1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hS' : (0 : ℝ) < S'.card := by exact_mod_cast hS'pos
      have h128 : 128 * (I.n : ℝ) ≤ S'.card := by
        have h1 : 128 * I.n ≤ I.NI := by
          rw [hNIeq]
          calc 128 * I.n = 128 * I.n * 1 * 1 := by ring
            _ ≤ 128 * I.n * I.gamma0 * I.m := by gcongr <;> omega
        exact_mod_cast h1.trans hNI
      have hn0 : (0 : ℝ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
      simp only [ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_one]
      rw [show (S'.card : ℝ) * (1 / S'.card * (1 / S'.card)) = 1 / S'.card by field_simp]
      exact one_div_le_one_div_of_le (by positivity) h128
    · rw [Function.onFun, Set.disjoint_left]
      rintro π ⟨h1, -⟩ ⟨h2, -⟩
      exact hxy (h1.symm.trans h2)

/-- Proof of `lem_prep_closed.step_9` (lines 5837-5839): counting from `IsPrepPairSet` (double counting for `2|𝒥| ≤ 3n`). No hypothesis. -/
theorem Paper.Proofs.lem_prep_closed.step_9 : Paper.Statements.lem_prep_closed.step_9 := by
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl
  classical
  have hJ : IsPrepPairSet I.n J := hcs.1.2.2.2.2.1
  have hn : 2 ≤ I.n := hcs.1.1
  -- `2|𝒥| ≤ 3n`: each index occurs in at most three pairs (double counting)
  have h2J : 2 * J.card ≤ 3 * I.n := by
    classical
    have h1 : ∑ h : Fin I.n, (J.filter (fun ij => ij.1 = h ∨ ij.2 = h)).card = 2 * J.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ij hij => ?_)
      rw [← Finset.card_filter]
      have : Finset.univ.filter (fun h : Fin I.n => ij.1 = h ∨ ij.2 = h) = {ij.1, ij.2} := by
        ext h; simp [eq_comm]
      rw [this, Finset.card_pair (hJ.1 ij hij), mul_one]
    have h2 : ∑ h : Fin I.n, (J.filter (fun ij => ij.1 = h ∨ ij.2 = h)).card ≤ ∑ _h : Fin I.n, 3 :=
      Finset.sum_le_sum (fun h _ => hJ.2 h)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  -- the number of events in which a node occurs
  have hcount : ∀ i : Fin I.n, ((prepEventLabels I.n J).filter (fun E => i ∈ prepEventVars E)).card ≤
      (I.n - 1) + 3 * (I.n - 2) + J.card := by
    intro i
    classical
    set L1 := ((Finset.univ : Finset (Fin I.n × Fin I.n)).filter (fun ij => ij.1 < ij.2)).image
        (fun ij => (ij.1, ij.2, (none : Option (Fin I.n)))) with hL1
    set L2 := ((J ×ˢ (Finset.univ : Finset (Fin I.n))).filter (fun x => x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2)).image
        (fun x => (x.1.1, x.1.2, some x.2)) with hL2
    have hlab : prepEventLabels I.n J = L1 ∪ L2 := rfl
    rw [hlab, Finset.filter_union]
    refine (Finset.card_union_le _ _).trans ?_
    -- collisions
    have hA : (L1.filter (fun E => i ∈ prepEventVars E)).card ≤ I.n - 1 := by
      have hsub : L1.filter (fun E => i ∈ prepEventVars E) ⊆
          ((Finset.univ : Finset (Fin I.n × Fin I.n)).filter (fun ij => ij.1 < ij.2 ∧
            (ij.1 = i ∨ ij.2 = i))).image (fun ij => (ij.1, ij.2, (none : Option (Fin I.n)))) := by
        intro E hE
        obtain ⟨hE1, hE2⟩ := Finset.mem_filter.1 hE
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hE1
        refine Finset.mem_image.2 ⟨ij, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hij).2, ?_⟩, rfl⟩
        simp only [prepEventVars, Finset.mem_insert, Finset.mem_singleton] at hE2
        rcases hE2 with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      have : ((Finset.univ : Finset (Fin I.n × Fin I.n)).filter (fun ij => ij.1 < ij.2 ∧
          (ij.1 = i ∨ ij.2 = i))).card ≤ (Finset.univ.erase i).card := by
        apply Finset.card_le_card_of_injOn (fun ij => if ij.1 = i then ij.2 else ij.1)
        · intro ij hij
          obtain ⟨-, hlt, h⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hij)
          rw [Finset.mem_coe, Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          by_cases h1 : ij.1 = i
          · simp only [h1, ↓reduceIte]; intro h2; rw [h1, h2] at hlt; exact lt_irrefl _ hlt
          · simp only [h1, ↓reduceIte]; exact h1
        · intro p hp q hq hpq
          obtain ⟨-, hp1, hp2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hp)
          obtain ⟨-, hq1, hq2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
          simp only at hpq
          by_cases a : p.1 = i <;> by_cases b : q.1 = i <;> simp only [a, b, ↓reduceIte] at hpq
          · exact Prod.ext (a.trans b.symm) hpq
          · rcases hq2 with h | h
            · exact absurd h b
            · exfalso; rw [← hpq] at hq1; rw [h, ← a] at hq1; exact lt_asymm hp1 hq1
          · rcases hp2 with h | h
            · exact absurd h a
            · exfalso; rw [hpq] at hp1; rw [h, ← b] at hp1; exact lt_asymm hp1 hq1
          · rcases hp2 with h | h
            · exact absurd h a
            · rcases hq2 with h' | h'
              · exact absurd h' b
              · exact Prod.ext hpq (h.trans h'.symm)
      simpa using this
    -- heavy events
    have hB : (L2.filter (fun E => i ∈ prepEventVars E)).card ≤ 3 * (I.n - 2) + J.card := by
      set X := (J ×ˢ (Finset.univ : Finset (Fin I.n))).filter (fun x => x.2 ≠ x.1.1 ∧ x.2 ≠ x.1.2)
      have hsub : L2.filter (fun E => i ∈ prepEventVars E) ⊆
          (X.filter (fun x => x.1.1 = i ∨ x.1.2 = i) ∪ X.filter (fun x => x.2 = i)).image
            (fun x => (x.1.1, x.1.2, some x.2)) := by
        intro E hE
        obtain ⟨hE1, hE2⟩ := Finset.mem_filter.1 hE
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hE1
        refine Finset.mem_image.2 ⟨x, ?_, rfl⟩
        simp only [prepEventVars, Finset.mem_insert, Finset.mem_singleton] at hE2
        rcases hE2 with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, Or.inl h.symm⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, Or.inr h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h.symm⟩)
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)))
      · -- third index ranges over at most `n - 2` values for each of at most three pairs
        have hsub2 : X.filter (fun x => x.1.1 = i ∨ x.1.2 = i) ⊆
            (J.filter (fun ij => ij.1 = i ∨ ij.2 = i)).biUnion (fun ij =>
              ((Finset.univ.erase ij.1).erase ij.2).image (fun k => (ij, k))) := by
          intro x hx
          obtain ⟨hxX, hxi⟩ := Finset.mem_filter.1 hx
          obtain ⟨hxJ, hk1, hk2⟩ := Finset.mem_filter.1 hxX
          refine Finset.mem_biUnion.2 ⟨x.1, Finset.mem_filter.2 ⟨(Finset.mem_product.1 hxJ).1, hxi⟩,
            Finset.mem_image.2 ⟨x.2, Finset.mem_erase.2 ⟨hk2, Finset.mem_erase.2 ⟨hk1,
              Finset.mem_univ _⟩⟩, rfl⟩⟩
        refine (Finset.card_le_card hsub2).trans (Finset.card_biUnion_le.trans ?_)
        have : ∀ ij ∈ J.filter (fun ij => ij.1 = i ∨ ij.2 = i),
            (((Finset.univ.erase ij.1).erase ij.2).image (fun k => (ij, k))).card ≤ I.n - 2 := by
          intro ij hij
          refine Finset.card_image_le.trans ?_
          have hne : ij.1 ≠ ij.2 := hJ.1 ij (Finset.mem_filter.1 hij).1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hJ.2 i)
      · -- the third index is `i`
        have : X.filter (fun x => x.2 = i) ⊆ J ×ˢ {i} := by
          intro x hx
          obtain ⟨hxX, hxi⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_product.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hxX).1).1,
            Finset.mem_singleton.2 hxi⟩
        refine (Finset.card_le_card this).trans ?_
        rw [Finset.card_product, Finset.card_singleton, mul_one]
    omega
  refine ⟨fun i => ?_, ?_, h2J, fun E hE => ⟨?_, ?_⟩, ?_⟩
  · have h := hcount i
    have hJr : (2 * J.card : ℝ) ≤ 3 * I.n := by exact_mod_cast h2J
    have h' : (((prepEventLabels I.n J).filter (fun E => i ∈ prepEventVars E)).card : ℝ) ≤
        ((I.n - 1 + 3 * (I.n - 2) + J.card : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith
  · have : (2 : ℝ) ≤ I.n := by exact_mod_cast hn
    linarith
  · obtain ⟨a, b, o⟩ := E
    cases o with
    | none => exact (Finset.card_insert_le _ _).trans (by simp)
    | some k =>
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (by simp)))
  · have hvars : (prepEventVars E).card ≤ 3 := by
      obtain ⟨a, b, o⟩ := E
      cases o with
      | none => exact (Finset.card_insert_le _ _).trans (by simp)
      | some k =>
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
    have hsub : (prepEventLabels I.n J).filter
        (fun E' => E' ≠ E ∧ ¬ Disjoint (prepEventVars E) (prepEventVars E')) ⊆
        (prepEventVars E).biUnion (fun v => (prepEventLabels I.n J).filter
          (fun E' => v ∈ prepEventVars E')) := by
      intro E' hE'
      obtain ⟨hE'1, -, hE'2⟩ := Finset.mem_filter.1 hE'
      rw [Finset.not_disjoint_iff] at hE'2
      obtain ⟨v, hv1, hv2⟩ := hE'2
      exact Finset.mem_biUnion.2 ⟨v, hv1, Finset.mem_filter.2 ⟨hE'1, hv2⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine (Finset.sum_le_sum (fun v _ => hcount v)).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
    calc (prepEventVars E).card * (I.n - 1 + 3 * (I.n - 2) + J.card)
        ≤ 3 * (I.n - 1 + 3 * (I.n - 2) + J.card) := Nat.mul_le_mul_right _ hvars
      _ ≤ 18 * I.n := by omega
  · intro E hE π π' hππ'
    obtain ⟨a, b, o⟩ := E
    cases o with
    | none =>
      have ha := hππ' a (by simp [prepEventVars])
      have hb := hππ' b (by simp [prepEventVars])
      show π a = π b ↔ π' a = π' b
      rw [ha, hb]
    | some k =>
      have ha := hππ' a (by simp [prepEventVars])
      have hb := hππ' b (by simp [prepEventVars])
      have hk := hππ' k (by simp [prepEventVars])
      show (π a ≠ π b ∧ (π k).val ∈ _) ↔ (π' a ≠ π' b ∧ (π' k).val ∈ _)
      rw [ha, hb, hk]

/-- Proof of `lem_prep_closed.step_9_indep` (line 5840), from `sec_prelim_textbook.independence_principle` (coordinates of the product measure), with `lem_prep_closed.step_9` (every event is determined by its variables, line 5839; added) and `lem_prep_size` (`I' ≠ ∅`, so that the selection measure is a probability measure; added). -/
theorem Paper.Proofs.lem_prep_closed.step_9_indep
    (hip : Paper.Statements.sec_prelim_textbook.independence_principle)
    (h9 : Paper.Statements.lem_prep_closed.step_9) (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_closed.step_9_indep := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl E hE
  classical
  have ⟨hn, hg, hw, hℓ, _⟩ := hcs.1
  have hS1' := hS1 I.n I.g I.w I.ℓ hn hg hw hℓ
  have hNI : I.NI ≤ S'.card := hcs.2.2.2.2.2.1
  have hS'pos : 0 < S'.card := lt_of_lt_of_le hS1'.2.2.2.2.2.1 hNI
  have : Nonempty S' := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hS'pos; exact ⟨⟨x, hx⟩⟩
  set μ := prepSelectionMeasure I.n S' with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]; unfold prepSelectionMeasure; infer_instance
  have hdet := (h9 V D I J d S S' e hcs Ab Rl hAb hRl).2.2.2.2
  set H := I.heavySet S' e Rl with hH
  set X : Fin I.n → (Fin I.n → S') → S' := fun k π => π k with hX
  have hXm : ∀ k, Measurable (X k) := fun k => measurable_pi_apply k
  have hXi : iIndepFun X μ := by
    rw [hμ]; unfold prepSelectionMeasure
    exact iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  set Kc : Set (Fin I.n) := ((prepEventVars E : Finset (Fin I.n)) : Set (Fin I.n))ᶜ with hKc
  -- `E` is determined by its variables
  have hEm : MeasurableSet[⨆ k ∈ ((prepEventVars E : Finset (Fin I.n)) : Set (Fin I.n)),
      MeasurableSpace.comap (X k) inferInstance] (prepEventSet S' H E) :=
    Paper.Lib.Prep2.measurableSet_iSup_comap_of_determined _ _
      (fun π π' h => hdet E hE π π' (fun x hx => h x (Finset.mem_coe.2 hx)))
  -- independence of `E` from every event determined by the other variables
  have hind : IndepSets {prepEventSet S' H E} {B | MeasurableSet[(⨆ k ∈ Kc, MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S'))] B} μ := by
    rw [IndepSets_iff]
    intro t1 t2 ht1 ht2
    rw [Set.mem_singleton_iff] at ht1
    subst ht1
    have hi := hip (Fin I.n → S') μ (Fin I.n) (fun _ => S') X Bool
      (fun b => if b then ((prepEventVars E : Finset (Fin I.n)) : Set (Fin I.n)) else Kc)
      (fun b => if b then prepEventSet S' H E else t2) hXi hXm
      (by
        intro a b hab
        cases a <;> cases b
        · exact absurd rfl hab
        · simp only [Bool.false_eq_true, ↓reduceIte, hKc]; exact disjoint_compl_left
        · simp only [Bool.false_eq_true, ↓reduceIte, hKc]; exact disjoint_compl_right
        · exact absurd rfl hab)
      (by
        intro b
        cases b
        · simpa using ht2
        · simpa using hEm)
    have := hi.meas_biInter Finset.univ
    simp only [Fintype.univ_bool, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_insert (show true ∉ ({false} : Finset Bool) by simp), Finset.prod_singleton,
      ↓reduceIte, Bool.false_eq_true] at this
    rw [← this]
    congr 1
    ext π; simp only [Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩ b hb
      cases b
      · simpa using h2
      · simpa using h1
    · intro h; exact ⟨by simpa using h true (Or.inl rfl), by simpa using h false (Or.inr rfl)⟩
  have hmc_le : (⨆ k ∈ Kc, MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S')) ≤ (inferInstance : MeasurableSpace (Fin I.n → S')) :=
    iSup₂_le (fun k _ => (hXm k).comap_le)
  have hindep : Indep (MeasurableSpace.generateFrom {prepEventSet S' H E}) (⨆ k ∈ Kc, MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S')) μ := by
    refine IndepSets.indep (MeasurableSpace.generateFrom_le (fun s _ => (Set.toFinite s).measurableSet))
      hmc_le (IsPiSystem.singleton _) (@MeasurableSpace.isPiSystem_measurableSet _ (⨆ k ∈ Kc, MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S'))) rfl
      (@MeasurableSpace.generateFrom_measurableSet _ (⨆ k ∈ Kc, MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S'))).symm hind
  apply indep_of_indep_of_le_right hindep
  apply MeasurableSpace.generateFrom_le
  rintro s ⟨E', hE', -, hdisj, rfl⟩
  have hE'm : MeasurableSet[⨆ k ∈ ((prepEventVars E' : Finset (Fin I.n)) : Set (Fin I.n)),
      MeasurableSpace.comap (X k) inferInstance] (prepEventSet S' H E') :=
    Paper.Lib.Prep2.measurableSet_iSup_comap_of_determined _ _
      (fun π π' h => hdet E' hE' π π' (fun x hx => h x (Finset.mem_coe.2 hx)))
  have hle : (⨆ k ∈ ((prepEventVars E' : Finset (Fin I.n)) : Set (Fin I.n)),
      MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S')) ≤ (⨆ k ∈ Kc, MeasurableSpace.comap (X k) (inferInstance : MeasurableSpace S')) := by
    refine iSup₂_le (fun k hk => ?_)
    apply le_iSup₂ (f := fun k (_ : k ∈ Kc) => MeasurableSpace.comap (X k)
      (inferInstance : MeasurableSpace S')) k
    rw [hKc, Set.mem_compl_iff, Finset.mem_coe]
    exact fun hkE => Finset.disjoint_left.1 hdisj hkE hk
  exact hle _ hE'm

/-- Proof of `lem_prep_closed.step_10_param` (line 5841): `(18n+1)/n ≤ 19` for `n ≥ 2` and `e < 2.72`. No hypothesis. -/
theorem Paper.Proofs.lem_prep_closed.step_10_param : Paper.Statements.lem_prep_closed.step_10_param := by
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_lt_one (by norm_num)]; linarith

/-- Proof of `lem_prep_closed.step_10` (line 5841), from `prop_lll` with `d = 18n` and `p = 1/(128n)`, the events enumerated by a list of their labels; the bounds come from `lem_prep_closed.step_8` (with `sec_prelim_textbook.total_probability` over the values of `(π(i), π(j))` for heavy events), `lem_prep_closed.step_9`, `lem_prep_closed.step_9_indep` and `lem_prep_closed.step_10_param`. Tacit hypothesis added: `lem_prep_size` (`I' ≠ ∅`, so that the selection measure is a probability measure). -/
theorem Paper.Proofs.lem_prep_closed.step_10 (h8 : Paper.Statements.lem_prep_closed.step_8)
    (h9 : Paper.Statements.lem_prep_closed.step_9)
    (h9i : Paper.Statements.lem_prep_closed.step_9_indep)
    (h10p : Paper.Statements.lem_prep_closed.step_10_param) (hlll : Paper.Statements.prop_lll)
    (htp : Paper.Statements.sec_prelim_textbook.total_probability)
    (hPS : Paper.Statements.lem_prep_size) :
    Paper.Statements.lem_prep_closed.step_10 := by
  have hS1 : Paper.Statements.lem_prep_size.step_1 := (by intro n g w ℓ hn hg hw hℓ; obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -⟩ := hPS.1 n g w ℓ hn hg hw hℓ; exact ⟨a1, a2, a5, a7, a8, a9, a10, a11, a3, a4, a6, a12, a13, a14, a15, a16, a17⟩)
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl
  classical
  have ⟨hn, hg, hw, hℓ, _⟩ := hcs.1
  have hS1' := hS1 I.n I.g I.w I.ℓ hn hg hw hℓ
  have hNI : I.NI ≤ S'.card := hcs.2.2.2.2.2.1
  have hS'pos : 0 < S'.card := lt_of_lt_of_le hS1'.2.2.2.2.2.1 hNI
  have : Nonempty S' := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hS'pos; exact ⟨⟨x, hx⟩⟩
  set μ := prepSelectionMeasure I.n S' with hμ
  have : IsProbabilityMeasure μ := by
    rw [hμ]; unfold prepSelectionMeasure; infer_instance
  have hmeas : ∀ A : Set (Fin I.n → S'), MeasurableSet A := fun A => (Set.toFinite A).measurableSet
  set H := I.heavySet S' e Rl with hH
  set L := prepEventLabels I.n J with hL
  obtain ⟨h8a, h8b, h8c⟩ := h8 V D I J d S S' e hcs Ab Rl hAb hRl
  obtain ⟨-, -, -, h9d, -⟩ := h9 V D I J d S S' e hcs Ab Rl hAb hRl
  -- enumerate the events
  set l := L.toList with hl
  have hlnd : l.Nodup := Finset.nodup_toList L
  have hlmem : ∀ E, E ∈ l ↔ E ∈ L := fun E => Finset.mem_toList
  set m := l.length with hm
  set Ev : ℕ → Set (Fin I.n → S') := fun i => (l[i - 1]?).elim ∅ (prepEventSet S' H) with hEv
  have hget : ∀ i ∈ Finset.Icc 1 m, ∃ h : i - 1 < m, Ev i = prepEventSet S' H (l[i - 1]'h) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
    refine ⟨by omega, ?_⟩
    simp only [hEv, List.getElem?_eq_getElem (show i - 1 < l.length by omega), Option.elim_some]
  have hlL : ∀ i ∈ Finset.Icc 1 m, ∀ h : i - 1 < m, l[i - 1]'h ∈ L := by
    intro i _ h; exact (hlmem _).1 (List.getElem_mem h)
  -- there is at least one event: a collision
  have hm1 : 1 ≤ m := by
    have h01 : (⟨0, by omega⟩ : Fin I.n) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
    have := Paper.Lib.Prep2.mem_prepEventLabels_none (J := J) h01
    have hpos : 0 < l.length := List.length_pos_of_mem ((hlmem _).2 this)
    omega
  -- probability of each event
  have hprob : ∀ E ∈ L, μ.real (prepEventSet S' H E) ≤ 1 / (128 * (I.n : ℝ)) := by
    intro E hE
    rcases Paper.Lib.Prep2.mem_prepEventLabels_cases hE with ⟨a, b, hab, rfl⟩ | ⟨a, b, k, habJ, hka, hkb, rfl⟩
    · exact h8c a b hab
    · set B := prepEventSet S' H (a, b, some k)
      set part : S' × S' → Set (Fin I.n → S') := fun xy => {π | π a = xy.1 ∧ π b = xy.2}
      have hdisj : ∀ i ∈ (Finset.univ : Finset (S' × S')), ∀ j ∈ (Finset.univ : Finset (S' × S')),
          i ≠ j → Disjoint (part i) (part j) := by
        intro i _ j _ hij
        rw [Set.disjoint_left]
        rintro π ⟨h1, h2⟩ ⟨h3, h4⟩
        exact hij (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))
      have hcover : (⋃ i ∈ (Finset.univ : Finset (S' × S')), part i) = Set.univ := by
        ext π; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨(π a, π b), Finset.mem_univ _, rfl, rfl⟩
      obtain ⟨-, htp2⟩ := htp (Fin I.n → S') μ (S' × S') Finset.univ part B
        (fun i _ => hmeas _) (hmeas _) hdisj hcover
      obtain ⟨htp1u, -⟩ := htp (Fin I.n → S') μ (S' × S') Finset.univ part Set.univ
        (fun i _ => hmeas _) (hmeas _) hdisj hcover
      simp only [Set.univ_inter, measure_univ] at htp1u
      have hsum1 : ∑ i ∈ (Finset.univ : Finset (S' × S')), μ.real (part i) = 1 := by
        have := congrArg ENNReal.toReal htp1u
        rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)] at this
        simpa [measureReal_def] using this.symm
      rw [measureReal_def, htp2, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top
        (measure_ne_top _ _) (measure_ne_top _ _))]
      calc ∑ i ∈ (Finset.univ : Finset (S' × S')), (cond μ (part i) B * μ (part i)).toReal
          = ∑ i ∈ (Finset.univ : Finset (S' × S')), (cond μ (part i)).real B * μ.real (part i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]
        _ ≤ ∑ i ∈ (Finset.univ : Finset (S' × S')), (I.gamma0 * I.m : ℝ) / S'.card * μ.real (part i) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            exact mul_le_mul_of_nonneg_right (h8a (a, b) habJ k hka hkb i.1 i.2) measureReal_nonneg
        _ = (I.gamma0 * I.m : ℝ) / S'.card := by rw [← Finset.mul_sum, hsum1, mul_one]
        _ ≤ 1 / (128 * (I.n : ℝ)) := h8b
  -- apply the Local Lemma
  have hn0 : (0 : ℝ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
  have hpos := hlll m (18 * I.n) (1 / (128 * (I.n : ℝ))) hm1 (by positivity)
    (by rw [div_le_one (by positivity)]; have : (2 : ℝ) ≤ I.n := by exact_mod_cast hn
        linarith)
    (Fin I.n → S') μ Ev (fun i _ => hmeas _) ?_ ?_
  · obtain ⟨π, hπ⟩ := nonempty_of_measure_ne_zero hpos.ne'
    refine ⟨π, fun E hE hπE => ?_⟩
    obtain ⟨j, hj, hjE⟩ := List.getElem_of_mem ((hlmem E).2 hE)
    have hjI : j + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    simp only [Set.mem_iInter] at hπ
    apply hπ (j + 1) hjI
    obtain ⟨h, hEv'⟩ := hget (j + 1) hjI
    rw [hEv']
    simp only [Nat.add_sub_cancel]
    rw [hjE]; exact hπE
  · intro i hi
    obtain ⟨hlt, hEvi⟩ := hget i hi
    set Ei := l[i - 1]'hlt with hEi
    have hEiL := hlL i hi hlt
    refine ⟨by rw [hEvi]; exact hprob Ei hEiL, ?_⟩
    refine ⟨(Finset.Icc 1 m).filter (fun j => j ≠ i ∧ ∃ h : j - 1 < m,
      ¬ Disjoint (prepEventVars Ei) (prepEventVars (l[j - 1]'h))), ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨hj1, hj2, -⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_sdiff.2 ⟨hj1, by simpa using hj2⟩
    · refine le_trans ?_ (h9d Ei hEiL).2
      apply Finset.card_le_card_of_injOn (fun j => (l[j - 1]?).getD Ei)
      · intro j hj
        obtain ⟨hj1, hj2, h, hnd⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
        simp only [List.getElem?_eq_getElem h, Option.getD_some, Finset.mem_coe]
        refine Finset.mem_filter.2 ⟨(hlmem _).1 (List.getElem_mem h), ?_, fun hd => hnd hd⟩
        intro heq
        have := (List.Nodup.getElem_inj_iff hlnd).1 heq
        obtain ⟨hj1', -⟩ := Finset.mem_Icc.1 hj1
        obtain ⟨hi1', -⟩ := Finset.mem_Icc.1 hi
        exact hj2 (by omega)
      · intro j hj j' hj' heq
        obtain ⟨hj1, -, h, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
        obtain ⟨hj1', -, h', -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj')
        simp only [List.getElem?_eq_getElem h, List.getElem?_eq_getElem h', Option.getD_some] at heq
        have := (List.Nodup.getElem_inj_iff hlnd).1 heq
        obtain ⟨a1, -⟩ := Finset.mem_Icc.1 hj1
        obtain ⟨a2, -⟩ := Finset.mem_Icc.1 hj1'
        omega
    · rw [hEvi]
      refine indep_of_indep_of_le_right (h9i V D I J d S S' e hcs Ab Rl hAb hRl Ei hEiL) ?_
      apply MeasurableSpace.generateFrom_mono
      rintro s ⟨j, hj, hjΓ, hji, rfl⟩
      obtain ⟨hlt', hEvj⟩ := hget j hj
      refine ⟨l[j - 1]'hlt', hlL j hj hlt', ?_, ?_, hEvj⟩
      · intro heq
        have := (List.Nodup.getElem_inj_iff hlnd).1 heq
        obtain ⟨a1, -⟩ := Finset.mem_Icc.1 hj
        obtain ⟨a2, -⟩ := Finset.mem_Icc.1 hi
        exact hji (by omega)
      · by_contra hnd
        exact hjΓ (Finset.mem_filter.2 ⟨hj, hji, hlt', hnd⟩)
  · obtain ⟨hp1, hp2⟩ := h10p I.n hn
    have : Real.exp 1 * (1 / (128 * (I.n : ℝ))) * (((18 * I.n : ℕ) : ℝ) + 1) =
        Real.exp 1 * (18 * (I.n : ℝ) + 1) / (128 * (I.n : ℝ)) := by
      push_cast; field_simp
    rw [this]; linarith


/-! ### Section 8.4: the node system and the pair linkages -/

/-- Proof of `lem_prep_closed.step_11` (lines 5842-5844), from `sec_prelim_digraphs.cycle_segment` (every vertex of a cycle reaches every other one inside the cycle). Tacit use of a Section 3.1 claim (hypothesis): `sec_prelim_digraphs.cycle_subgraph` ("these cycles ... form a node system": the subgraph formed by a cycle of `D` is a subgraph of `D`). -/
theorem Paper.Proofs.lem_prep_closed.step_11 (hcs' : Paper.Statements.sec_prelim_digraphs.cycle_segment)
    (hcsub : Paper.Statements.sec_prelim_digraphs.cycle_subgraph) :
    Paper.Statements.lem_prep_closed.step_11 := by
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl π hπ
  classical
  have hinj := Paper.Lib.Prep2.injective_of_noEvent hπ
  have he := hcs.2.2.2.2.2.2
  choose Cl hCl using fun i => (he.1 (π i).1 (π i).2).2.1
  have hne : ∀ i, Cl i ≠ [] := fun i => Paper.Lib.IsPath.ne_nil (hCl i).1.2.1
  let N : NodeSystem V I.n :=
    { carrier := fun i => earCycleGraph I.P (e (π i).1)
      root := fun i => (Cl i).head (hne i)
      arr := fun i => (earCycleGraph I.P (e (π i).1)).verts
      dep := fun i => (earCycleGraph I.P (e (π i).1)).verts }
  have hverts : ∀ i v, v ∈ (earCycleGraph I.P (e (π i).1)).verts ↔ v ∈ Cl i := by
    intro i v
    rw [← (hCl i).2, Paper.Lib.cycleGraph_verts, List.mem_toFinset]
  have hroot : ∀ i, (Cl i).head (hne i) ∈ Cl i := fun i => List.head_mem _
  have hreach : ∀ i, ∀ u ∈ Cl i, ∀ v ∈ Cl i, Reachable (earCycleGraph I.P (e (π i).1)) u v := by
    intro i u hu v hv
    obtain ⟨h1, h2, h3, -⟩ := hcs' V D (Cl i) (hCl i).1 u hu v hv
    rw [← (hCl i).2]
    exact ⟨_, h1, h2, h3⟩
  refine ⟨⟨N, fun i => ⟨rfl, rfl, rfl⟩, ?_⟩, ?_⟩
  · refine ⟨by have := hcs.1.1; omega, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i v hv => ?_,
      fun i v hv => ?_⟩
    · show (earCycleGraph I.P (e (π i).1)).IsSubgraph D
      rw [← (hCl i).2]; exact Paper.Lib.IsCycle.cycleGraph_isSubgraph hcsub (hCl i).1
    · exact he.2 (π i).1 (π i).2 (π j).1 (π j).2 (fun h => hij (hinj (Subtype.ext h)))
    · exact ⟨(hverts i _).2 (hroot i), subset_rfl, subset_rfl⟩
    · exact hreach i v ((hverts i v).1 hv) _ (hroot i)
    · exact hreach i _ (hroot i) v ((hverts i v).1 hv)
  · intro ij hij k hki hkj hk
    apply hπ _ (Paper.Lib.Prep2.mem_prepEventLabels_some hij hki hkj)
    exact ⟨fun h => hcs.1.2.2.2.2.1.1 ij hij (hinj h), hk⟩

/-- Proof of `lem_prep_closed.step_12` (lines 5847-5848), from `lem_prep_closed.step_11` (`π(k) ∉ 𝓗_{π(i)π(j)}`), `lem_prep_closed.step_2` (`V(X'_d) = V(C_d)`) and `lem_prep_closed.step_12_param`. -/
theorem Paper.Proofs.lem_prep_closed.step_12 (h11 : Paper.Statements.lem_prep_closed.step_11)
    (h2 : Paper.Statements.lem_prep_closed.step_2)
    (hp : Paper.Statements.lem_prep_closed.step_12_param) :
    Paper.Statements.lem_prep_closed.step_12 := by
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij
  classical
  obtain ⟨hn, hg, hw, hℓ, ⟨hJd, -⟩, -⟩ := hcs.1
  have hinj := Paper.Lib.Prep2.injective_of_noEvent hπ
  have hne : ij.1 ≠ ij.2 := hJd ij hij
  have hπne : (π ij.1).1 ≠ (π ij.2).1 := fun h => hne (hinj (Subtype.ext h))
  obtain ⟨-, hRc, -⟩ := hRl (π ij.1).1 (π ij.1).2 (π ij.2).1 (π ij.2).2 hπne
  set R := Rl (π ij.1).1 (π ij.2).1 with hR
  set Del := I.closedDeleted e (fun k => (π k).1) R ij.1 ij.2 with hDel
  have hheavy := (h11 V D I J d S S' e hcs Ab Rl hAb hRl π hπ).2 ij hij
  -- each other selected cycle meets fewer than δ₀ m paths of R
  have hk : ∀ k ∈ (Finset.univ.erase ij.1).erase ij.2,
      2 * I.n * (R.filter (fun Q => ∃ v ∈ Q, v ∈ (earCycleGraph I.P (e (π k).1)).verts)).card
        < I.m := by
    intro k hk
    have hk1 : k ≠ ij.1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    have hk2 : k ≠ ij.2 := (Finset.mem_erase.1 hk).1
    have hnot := hheavy k hk1 hk2
    unfold PrepInput.heavySet at hnot
    rw [Finset.mem_filter, not_and, not_le] at hnot
    have hlt := hnot (π k).2
    have heq : R.filter (fun Q => ∃ v ∈ Q, v ∈ (earCycleGraph I.P (e (π k).1)).verts) =
        R.filter (fun Q => ∃ v ∈ cutCycle I.P (e (π k).1), v ∈ Q) := by
      apply Finset.filter_congr
      intro Q _
      rw [← (h2 V D I J d S S' e hcs (π k).1 (π k).2).2.1]
      simp only [List.mem_toFinset]
      exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
    rw [heq]; exact hlt
  have hDsub : Del ⊆ ((Finset.univ.erase ij.1).erase ij.2).biUnion
      (fun k => R.filter (fun Q => ∃ v ∈ Q, v ∈ (earCycleGraph I.P (e (π k).1)).verts)) := by
    intro Q hQ
    rw [hDel] at hQ
    unfold PrepInput.closedDeleted at hQ
    obtain ⟨hQR, k, hk1, hk2, v, hv, hvC⟩ := Finset.mem_filter.1 hQ
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_erase.2 ⟨hk2, Finset.mem_erase.2 ⟨hk1,
      Finset.mem_univ _⟩⟩, Finset.mem_filter.2 ⟨hQR, v, hv, hvC⟩⟩
  have hn0 : (0 : ℝ) < I.n := by exact_mod_cast (show 0 < I.n by omega)
  have hcardK : ((Finset.univ.erase ij.1).erase ij.2).card = I.n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have h1 : (Del.card : ℝ) ≤ ((I.n : ℝ) - 2) * I.delta0 * I.m := by
    have := Finset.card_le_card hDsub
    have h2 := Finset.card_biUnion_le (s := (Finset.univ.erase ij.1).erase ij.2)
      (t := fun k => R.filter (fun Q => ∃ v ∈ Q, v ∈ (earCycleGraph I.P (e (π k).1)).verts))
    have h3 : (Del.card : ℝ) ≤ ∑ k ∈ (Finset.univ.erase ij.1).erase ij.2,
        ((R.filter (fun Q => ∃ v ∈ Q, v ∈ (earCycleGraph I.P (e (π k).1)).verts)).card : ℝ) := by
      exact_mod_cast this.trans h2
    refine h3.trans ?_
    calc _ ≤ ∑ _k ∈ (Finset.univ.erase ij.1).erase ij.2, I.delta0 * (I.m : ℝ) := by
          apply Finset.sum_le_sum
          intro k hkk
          have := hk k hkk
          have h' : (2 * I.n * (R.filter (fun Q => ∃ v ∈ Q,
              v ∈ (earCycleGraph I.P (e (π k).1)).verts)).card : ℝ) < I.m := by exact_mod_cast this
          unfold PrepInput.delta0 prepDelta0
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
      _ = ((I.n : ℝ) - 2) * I.delta0 * I.m := by
          rw [Finset.sum_const, hcardK, nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; ring
  obtain ⟨hp1, hp2⟩ := hp I.n I.g I.w I.ℓ hn hg hw hℓ
  have hDR : Del ⊆ R := Finset.filter_subset _ _
  have hdiff : ((R \ Del).card : ℝ) = I.m - Del.card := by
    rw [Finset.card_sdiff_of_subset hDR, hRc, Nat.cast_sub (hRc ▸ Finset.card_le_card hDR)]
  have h2' : (I.m : ℝ) / 2 < ((R \ Del).card : ℝ) := by
    rw [hdiff]
    have : ((I.n : ℝ) - 2) * I.delta0 * I.m < I.m / 2 := hp1
    linarith
  refine ⟨h1, h2', ?_⟩
  have : (I.g : ℝ) < (R \ Del).card := lt_of_le_of_lt hp2 h2'
  exact_mod_cast this.le

/-- Proof of `lem_prep_closed.step_12_param` (line 5848), from `eq_prep_thresholds` (`m ≥ 2g`, hence also `m > 0`). `lem_prep_size` is not needed. -/
theorem Paper.Proofs.lem_prep_closed.step_12_param (hT : Paper.Statements.eq_prep_thresholds) : Paper.Statements.lem_prep_closed.step_12_param := by
  intro n g w ℓ hn hg hw hℓ
  obtain ⟨h1, -, -, -⟩ := hT n g w ℓ hn hg hw hℓ
  have h2g : 2 * (g:ℝ) ≤ prepM n g w ℓ := le_trans (le_max_left _ _) h1
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0:ℝ) < prepM n g w ℓ := by linarith
  refine ⟨?_, by linarith⟩
  unfold prepDelta0
  rw [show ((n:ℝ) - 2) * (1 / (2 * n)) * prepM n g w ℓ = ((n - 2) / n) * (prepM n g w ℓ / 2) by
    field_simp]
  have : ((n:ℝ) - 2) / n < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- Proof of `lem_prep_closed.step_13` (lines 5849-5851). "These trims form `𝓒_{ij}`": `sec_prelim_digraphs.trim_linkage` (the trims of the retained `V_i`-`V_j`-paths form a `V_i`-`V_j`-linkage of order `g`). "By the note after `def:trim`, each trim meets the two cycles that it joins only at its ends": `sec_prelim_digraphs.trim_meets`. "It avoids the other selected cycles, as the retained paths do" uses that a trim is a subpath of its path: `def_trim.wd`; the hypotheses of `def:trim` come from `def_trim.starts_in` (tacit; added). -/
theorem Paper.Proofs.lem_prep_closed.step_13
    (htl : Paper.Statements.sec_prelim_digraphs.trim_linkage)
    (htm : Paper.Statements.sec_prelim_digraphs.trim_meets)
    (htw : Paper.Statements.def_trim.wd) (hts : Paper.Statements.def_trim.starts_in) :
    Paper.Statements.lem_prep_closed.step_13 := by
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij Ret hRet hRetc
  classical
  have hinj := Paper.Lib.Prep2.injective_of_noEvent hπ
  have hne : ij.1 ≠ ij.2 := hcs.1.2.2.2.2.1.1 ij hij
  have hπne : (π ij.1).1 ≠ (π ij.2).1 := fun h => hne (hinj (Subtype.ext h))
  have he := hcs.2.2.2.2.2.2
  set Vi := (earCycleGraph I.P (e (π ij.1).1)).verts with hVi
  set Vj := (earCycleGraph I.P (e (π ij.2).1)).verts with hVj
  have hdisj : Disjoint Vi Vj := he.2 _ (π ij.1).2 _ (π ij.2).2 hπne
  have hsub : ∀ x ∈ S', Ab x ⊆ (earCycleGraph I.P (e x)).verts := by
    intro x hx v hv
    apply ((he.1 x hx).2.2).1
    rw [Paper.Lib.mem_listGraph_verts]
    exact List.mem_toFinset.1 (Finset.mem_inter.1 ((hAb x hx).1 hv)).2
  obtain ⟨hRX, -, -⟩ := hRl _ (π ij.1).2 _ (π ij.2).2 hπne
  have hRetR : Ret ⊆ Rl (π ij.1).1 (π ij.2).1 := fun Q hQ => (Finset.mem_sdiff.1 (hRet hQ)).1
  have hRetX : IsXYLinkage D Vi Vj Ret :=
    Paper.Lib.IsXYLinkage.mono_sets (hsub _ (π ij.1).2) (hsub _ (π ij.2).2)
      (Paper.Lib.IsXYLinkage.subset hRX hRetR)
  obtain ⟨hL, hLc, -⟩ := htl V D Vi Vj Ret hdisj hRetX
  refine ⟨hL, by rw [hLc, hRetc], ?_⟩
  intro P hP v hv hvX
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
  -- the hypotheses of `def:trim` for the retained path `Q`
  have hQp : IsPath D Q := hRetX.1.1 Q hQ
  obtain ⟨⟨s, hsS, hsQ⟩, ⟨t, htT, htQ⟩⟩ := hRetX.2 Q hQ
  have hTH := hts V D Q Vi Vj hQp hdisj ⟨s, hsS, hsQ⟩ ⟨t, Paper.Lib.EndsAt.mem htQ, htT⟩
  by_cases hvij : v ∈ Vi ∪ Vj
  · -- the note after `def:trim`
    obtain ⟨⟨x, -, hxs, hxonly⟩, ⟨y, -, hye, hyonly⟩⟩ := htm V D Q Vi Vj hQp hTH
    rcases Finset.mem_union.1 hvij with hvi | hvj
    · left; rw [hxonly v hv hvi]; exact hxs
    · right; rw [hyonly v hv hvj]; exact hye
  · exfalso
    obtain ⟨k, -, hvk⟩ := Finset.mem_biUnion.1 hvX
    have hk1 : k ≠ ij.1 := by rintro rfl; exact hvij (Finset.mem_union_left _ hvk)
    have hk2 : k ≠ ij.2 := by rintro rfl; exact hvij (Finset.mem_union_right _ hvk)
    -- the trim lies on `Q`
    obtain ⟨x, y, -, -, -, -, -, htrim⟩ := htw V D Q Vi Vj s hQp hTH hsQ
    rw [htrim] at hv
    have hvQ : v ∈ Q := Paper.Lib.mem_of_mem_subpath hv
    have hQD := (Finset.mem_sdiff.1 (hRet hQ)).2
    apply hQD
    unfold PrepInput.closedDeleted
    exact Finset.mem_filter.2 ⟨hRetR hQ, k, hk1, hk2, v, hvQ, hvk⟩

/-- Proof of `lem_prep_closed.step_14` (lines 5853-5855), from `item_H3` with the retained paths as `𝓠₁ = 𝓠₂`; `lem_prep_closed.step_13` (the trims form a linkage, needed by (H3); added) and `def_trim.wd` with `def_trim.starts_in` (each trim lies on its retained path; `def_trim.starts_in` added). -/
theorem Paper.Proofs.lem_prep_closed.step_14 (hH3 : Paper.Statements.item_H3)
    (h13 : Paper.Statements.lem_prep_closed.step_13)
    (htw : Paper.Statements.def_trim.wd) (hts : Paper.Statements.def_trim.starts_in) :
    Paper.Statements.lem_prep_closed.step_14 := by
  intro V _ D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij Ret hRet hRetc
  classical
  obtain ⟨-, -, -, -, -, hP, hAP, hlinked, -⟩ := hcs.1
  have hAD : I.A ⊆ D.verts := fun a ha => Paper.Lib.IsPath.mem_verts hP (List.mem_toFinset.1 (hAP ha))
  have hinj := Paper.Lib.Prep2.injective_of_noEvent hπ
  have hne : ij.1 ≠ ij.2 := hcs.1.2.2.2.2.1.1 ij hij
  have hπne : (π ij.1).1 ≠ (π ij.2).1 := fun h => hne (hinj (Subtype.ext h))
  have he := hcs.2.2.2.2.2.2
  set Vi := (earCycleGraph I.P (e (π ij.1).1)).verts with hVi
  set Vj := (earCycleGraph I.P (e (π ij.2).1)).verts with hVj
  have hdisj : Disjoint Vi Vj := he.2 _ (π ij.1).2 _ (π ij.2).2 hπne
  have hsub : ∀ x ∈ S', Ab x ⊆ (earCycleGraph I.P (e x)).verts := by
    intro x hx v hv
    apply ((he.1 x hx).2.2).1
    rw [Paper.Lib.mem_listGraph_verts]
    exact List.mem_toFinset.1 (Finset.mem_inter.1 ((hAb x hx).1 hv)).2
  obtain ⟨hRX, -, -⟩ := hRl _ (π ij.1).2 _ (π ij.2).2 hπne
  have hRetR : Ret ⊆ Rl (π ij.1).1 (π ij.2).1 := fun Q hQ => (Finset.mem_sdiff.1 (hRet hQ)).1
  have hRetA : IsXYLinkage D (Ab (π ij.1).1) (Ab (π ij.2).1) Ret :=
    Paper.Lib.IsXYLinkage.subset hRX hRetR
  have hRetX : IsXYLinkage D Vi Vj Ret :=
    Paper.Lib.IsXYLinkage.mono_sets (hsub _ (π ij.1).2) (hsub _ (π ij.2).2) hRetA
  -- each trim lies on its own retained path
  have hon : ∀ Q ∈ Ret, ∀ v ∈ trim Q Vi Vj, v ∈ Q := by
    intro Q hQ v hv
    have hQp : IsPath D Q := hRetX.1.1 Q hQ
    obtain ⟨⟨s, hsS, hsQ⟩, ⟨t, htT, htQ⟩⟩ := hRetX.2 Q hQ
    have hTH := hts V D Q Vi Vj hQp hdisj ⟨s, hsS, hsQ⟩ ⟨t, Paper.Lib.EndsAt.mem htQ, htT⟩
    obtain ⟨x, y, -, -, -, -, -, htrim⟩ := htw V D Q Vi Vj s hQp hTH hsQ
    rw [htrim] at hv
    exact Paper.Lib.mem_of_mem_subpath hv
  obtain ⟨hL, -, -⟩ := h13 V D I J d S S' e hcs Ab Rl hAb hRl π hπ ij hij Ret hRet hRetc
  have hAbA : ∀ x ∈ S', Ab x ⊆ I.A := fun x hx v hv => (Finset.mem_inter.1 ((hAb x hx).1 hv)).1
  have huniq : ∀ Q ∈ Ret, ∀ Q' ∈ Ret, ∀ v ∈ Q, v ∈ Q' → Q = Q' := by
    intro Q hQ Q' hQ' v hv hv'
    by_contra hQQ
    exact Finset.disjoint_left.1 (hRetA.1.2 hQ hQ' hQQ) (List.mem_toFinset.2 hv)
      (List.mem_toFinset.2 hv')
  refine (hH3 V D I.A hAD hlinked Ret Ret _ hRetA.1 ?_ hRetA.1 ?_ hL.1 ?_ ?_ ?_ ?_).1
  · intro Q hQ
    obtain ⟨⟨s, hs, hsQ⟩, -⟩ := hRetA.2 Q hQ
    exact ⟨s, hAbA _ (π ij.1).2 hs, hsQ⟩
  · intro Q hQ
    obtain ⟨-, ⟨t, ht, htQ⟩⟩ := hRetA.2 Q hQ
    exact ⟨t, hAbA _ (π ij.2).2 ht, htQ⟩
  · intro v hv
    obtain ⟨P, hP, hvP⟩ := Paper.Lib.mem_starts.1 hv
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨Q, hQ, hon Q hQ v (Paper.Lib.StartsAt.mem hvP)⟩
  · intro Q hQ u hu v hv huQ hvQ
    obtain ⟨P1, hP1, hu1⟩ := Paper.Lib.mem_starts.1 hu
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.1 hP1
    obtain ⟨P2, hP2, hv2⟩ := Paper.Lib.mem_starts.1 hv
    obtain ⟨Q2, hQ2, rfl⟩ := Finset.mem_image.1 hP2
    have e1 := huniq Q1 hQ1 Q hQ u (hon Q1 hQ1 u (Paper.Lib.StartsAt.mem hu1)) huQ
    have e2 := huniq Q2 hQ2 Q hQ v (hon Q2 hQ2 v (Paper.Lib.StartsAt.mem hv2)) hvQ
    subst e1 e2
    exact Paper.Lib.StartsAt.unique hu1 hv2
  · intro v hv
    obtain ⟨P, hP, hvP⟩ := Paper.Lib.mem_ends.1 hv
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨Q, hQ, hon Q hQ v (Paper.Lib.EndsAt.mem hvP)⟩
  · intro Q hQ u hu v hv huQ hvQ
    obtain ⟨P1, hP1, hu1⟩ := Paper.Lib.mem_ends.1 hu
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.1 hP1
    obtain ⟨P2, hP2, hv2⟩ := Paper.Lib.mem_ends.1 hv
    obtain ⟨Q2, hQ2, rfl⟩ := Finset.mem_image.1 hP2
    have e1 := huniq Q1 hQ1 Q hQ u (hon Q1 hQ1 u (Paper.Lib.EndsAt.mem hu1)) huQ
    have e2 := huniq Q2 hQ2 Q hQ v (hon Q2 hQ2 v (Paper.Lib.EndsAt.mem hv2)) hvQ
    subst e1 e2
    exact Paper.Lib.EndsAt.unique hu1 hv2
