import Paper.Statements.Main
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimGrid
import Paper.Cited.Main
import Paper.Lib.Main

/-!
# Proofs of Section 14: butterfly contractions and cycles (`lem:butterfly-cycles`), the cycle of
length two, and the Erdős–Pósa property of strongly connected patterns (`prop:akkw`,
`cor:strong-pattern`)
-/

open Paper.Defs Paper.Lib Paper.Lib.Main Polynomial

namespace Paper.Proofs

theorem lem_butterfly_cycles.step_reduce : Paper.Statements.lem_butterfly_cycles.step_reduce := by
  intro V _ k ℓ F D hFD ⟨C, hC, hcard, hlen⟩
  exact ⟨C, IsCyclePacking.mono hFD hC, hcard, hlen⟩

theorem lem_butterfly_cycles.step_iso : Paper.Statements.lem_butterfly_cycles.step_iso := by
  intro V W _ _ k ℓ G M ⟨f, hbij, harc⟩ ⟨C, hC, hcard, hlen⟩
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨∅, isCyclePacking_empty G, hcard, by simp⟩
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' (hC.1 c₀ hc₀))
  obtain ⟨x₀, -, -⟩ := hbij.surjOn (IsCycle.mem_verts' (hC.1 c₀ hc₀) hy₀)
  have : Nonempty V := ⟨x₀⟩
  set g : W → V := Function.invFunOn f G.verts with hg
  have hinv : Set.InvOn g f G.verts M.verts := hbij.invOn_invFunOn
  have hgv : ∀ y ∈ M.verts, g y ∈ G.verts := fun y hy => hbij.surjOn.mapsTo_invFunOn hy
  have hfg : ∀ y ∈ M.verts, f (g y) = y := fun y hy => hinv.2 hy
  have hginj : Set.InjOn g M.verts := hinv.2.injOn
  have hga : ∀ a ∈ M.verts, ∀ b ∈ M.verts, (a, b) ∈ M.arcs → (g a, g b) ∈ G.arcs := by
    intro a ha b hb hab
    rw [harc _ (hgv a ha) _ (hgv b hb), hfg a ha, hfg b hb]; exact hab
  have hcv : ∀ c ∈ C, ∀ x ∈ c, x ∈ M.verts := fun c hc x hx => IsCycle.mem_verts' (hC.1 c hc) hx
  have hinjC : Set.InjOn (List.map g) C := by
    intro c hc c' hc' heq
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' (hC.1 c hc))
    have : g x ∈ c'.map g := by rw [← heq]; exact List.mem_map_of_mem hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 this
    have := hginj (hcv c' hc' y hy) (hcv c hc x hx) hxy
    subst this
    exact IsCyclePacking.eq_of_mem hC hc hc' hx hy
  refine ⟨C.image (List.map g), ⟨fun c hc => ?_, ?_⟩, ?_, fun c hc => ?_⟩
  · obtain ⟨c1, hc1, rfl⟩ := Finset.mem_image.1 hc
    exact IsCycle.map_of g (hC.1 c1 hc1) hginj hgv hga
  · intro c hc c' hc' hne
    obtain ⟨c1, hc1, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨c2, hc2, rfl⟩ := Finset.mem_image.1 hc'
    have hcc : c1 ≠ c2 := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset, List.mem_map] at hz hz'
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, hxy⟩ := hz'
    have := hginj (hcv c2 hc2 y hy) (hcv c1 hc1 x hx) hxy
    subst this
    exact hcc (IsCyclePacking.eq_of_mem hC hc1 hc2 hx hy)
  · rw [Finset.card_image_of_injOn hinjC, hcard]
  · obtain ⟨c1, hc1, rfl⟩ := Finset.mem_image.1 hc
    rw [List.length_map]; exact hlen c1 hc1

theorem lem_butterfly_cycles.step_others : Paper.Statements.lem_butterfly_cycles.step_others := by
  intro V _ F u v h c hc huc
  have hcv : ∀ x ∈ c, x ∈ F.verts.erase v := fun x hx => IsCycle.mem_verts' hc hx
  obtain ⟨h2, hP, a, b, ha, hb, hab⟩ := hc
  have hne : ∀ x ∈ c, x ≠ u := fun x hx hxu => huc (hxu ▸ hx)
  refine ⟨⟨h2, ⟨IsWalk.transfer hP.1 (fun x hx => (Finset.mem_erase.1 (hcv x hx)).2)
    (fun e he hec => contract_arc_of_ne (a := e.1) (b := e.2) hec
      (hne _ (fst_mem_of_mem_listArcs he)) (hne _ (snd_mem_of_mem_listArcs he))), hP.2⟩,
    a, b, ha, hb, contract_arc_of_ne hab (hne _ (List.mem_of_getLast? ha))
      (hne _ (List.mem_of_mem_head? hb))⟩, fun hv => ?_⟩
  exact (Finset.mem_erase.1 (hcv v hv)).1 rfl

theorem lem_butterfly_cycles.step_lift_out : Paper.Statements.lem_butterfly_cycles.step_lift_out := by
  intro V _ F u v h hout c hc huc
  obtain ⟨r₀, B', y, hPF, hunot, hvB, hy, hyne, hur, hyu, hmem, hlen⟩ := contract_cycle_through hc huc
  have huv : u ≠ v := F.loopless _ h
  have hvr : (v, r₀) ∈ F.arcs := by
    rcases contract_arc_from_u hur with ⟨h1, h2⟩ | h1
    · exact absurd (Prod.ext_iff.1 (hout _ h1 rfl)).2 h2
    · exact h1
  rcases contract_arc_to_u hyu with ⟨h1, -⟩ | h1
  · refine ⟨u :: v :: r₀ :: B', isCycle_of_path ?_ (by simp) ((endsAt_cons_of_ne_nil (by simp)).2 hy) h1,
      ?_, ?_⟩
    · refine isPath_cons_cons.2 ⟨h, ?_, isPath_cons_cons.2 ⟨hvr, hvB, hPF⟩⟩
      rintro (_ | ⟨_, hu⟩)
      · exact huv rfl
      · exact hunot hu
    · rw [← hlen]; simp
    · intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, ← hmem]
      simp only [List.mem_cons] at hx ⊢
      tauto
  · refine ⟨v :: r₀ :: B', isCycle_of_path (isPath_cons_cons.2 ⟨hvr, hvB, hPF⟩) (by simp) hy h1, ?_, ?_⟩
    · rw [← hlen]; simp
    · intro x hx
      rw [List.mem_toFinset] at hx
      rw [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, ← hmem]
      simp only [List.mem_cons] at hx ⊢
      tauto

theorem lem_butterfly_cycles.step_lift_in (hout : Paper.Statements.lem_butterfly_cycles.step_lift_out)
    (hrev : Paper.Statements.sec_prelim_digraphs.rev_path) :
    Paper.Statements.lem_butterfly_cycles.step_lift_in := by
  intro V _ F u v h hin c hc huc
  -- reversing all arcs maps cycles to cycles (by the reversal of paths, Section 3.1)
  have hrevc : ∀ (G : Digraph V) (C : List V), IsCycle G C → IsCycle G.rev C.reverse := by
    intro G C hC
    obtain ⟨h2, hP, a, b, ha, hb, hab⟩ := hC
    refine ⟨by simpa using h2, (hrev V G C hP).1, b, a, ?_, ?_, ?_⟩
    · rw [List.getLast?_reverse]; exact hb
    · rw [List.head?_reverse]; exact ha
    · exact Paper.Lib.Digraph.mem_rev_arcs.2 hab
  -- in `F^rev`, `vu` is the only arc leaving `v`
  have h' : (v, u) ∈ F.rev.arcs := Paper.Lib.Digraph.mem_rev_arcs.2 h
  have hout' : ∀ e ∈ F.rev.arcs, e.1 = v → e = (v, u) := by
    intro e he he1
    have := hin e.swap (Paper.Lib.Digraph.mem_rev_arcs.1 he) (by simpa using he1)
    rw [← Prod.swap_swap e, this]; rfl
  have hc' := hrevc _ _ (IsCycle.contract_swap h h' hc)
  rw [Paper.Lib.Digraph.rev_rev] at hc'
  have hvc : v ∈ (c.map (Equiv.swap u v)).reverse := by
    rw [List.mem_reverse, List.mem_map]; exact ⟨u, huc, Equiv.swap_apply_left u v⟩
  obtain ⟨c', hc'F, hlen, hsub⟩ := hout V F.rev v u h' hout' _ hc' hvc
  refine ⟨c'.reverse, ?_, ?_, ?_⟩
  · have := hrevc _ _ hc'F
    rwa [Paper.Lib.Digraph.rev_rev] at this
  · simpa using hlen
  · intro x hx
    rw [List.mem_toFinset, List.mem_reverse] at hx
    have := hsub (List.mem_toFinset.2 hx)
    rw [Finset.mem_union, List.mem_toFinset, List.mem_reverse, List.mem_map, Finset.mem_singleton] at this
    rw [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
    rcases this with ⟨y, hy, rfl⟩ | rfl
    · by_cases hyu : y = u
      · subst hyu; right; exact Equiv.swap_apply_left _ _
      · have hyv : y ≠ v := (Finset.mem_erase.1 (IsCycle.mem_verts' hc hy)).1
        left; rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hy
    · left; exact huc

theorem lem_butterfly_cycles.step_undo (hoth : Paper.Statements.lem_butterfly_cycles.step_others)
    (hout : Paper.Statements.lem_butterfly_cycles.step_lift_out)
    (hin : Paper.Statements.lem_butterfly_cycles.step_lift_in) :
    Paper.Statements.lem_butterfly_cycles.step_undo := by
  intro V _ k ℓ F u v h hc ⟨C, hC, hcard, hlen⟩
  by_cases hu : ∃ c ∈ C, u ∈ c
  · obtain ⟨c₀, hc₀, huc₀⟩ := hu
    obtain ⟨c', hc', hlen', hsub⟩ : ∃ c', IsCycle F c' ∧ c₀.length ≤ c'.length ∧
        c'.toFinset ⊆ c₀.toFinset ∪ {v} := by
      rcases hc.2 with h1 | h1
      · exact hout V F u v h h1 c₀ (hC.1 c₀ hc₀) huc₀
      · exact hin V F u v h h1 c₀ (hC.1 c₀ hc₀) huc₀
    have hother : ∀ c ∈ C.erase c₀, IsCycle F c ∧ v ∉ c := by
      intro c hc
      obtain ⟨hne, hcC⟩ := Finset.mem_erase.1 hc
      exact hoth V F u v h c (hC.1 c hcC) (fun huc => hne (IsCyclePacking.eq_of_mem hC hcC hc₀ huc huc₀))
    have hdisj : ∀ c ∈ C.erase c₀, Disjoint c'.toFinset c.toFinset := by
      intro c hc
      obtain ⟨hne, hcC⟩ := Finset.mem_erase.1 hc
      rw [Finset.disjoint_left]
      intro x hx hxc
      rcases Finset.mem_union.1 (hsub hx) with hx0 | hxv
      · exact hne (IsCyclePacking.eq_of_mem hC hcC hc₀ (List.mem_toFinset.1 hxc) (List.mem_toFinset.1 hx0))
      · rw [Finset.mem_singleton] at hxv
        exact (hother c hc).2 (hxv ▸ List.mem_toFinset.1 hxc)
    have hpackF : IsCyclePacking F (C.erase c₀) :=
      ⟨fun c hc => (hother c hc).1, hC.2.mono (by exact_mod_cast Finset.erase_subset c₀ C)⟩
    have hnot : c' ∉ C.erase c₀ := by
      intro hc'C
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' hc')
      exact Finset.disjoint_left.1 (hdisj c' hc'C) (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hx)
    refine ⟨insert c' (C.erase c₀), IsCyclePacking.insert hpackF hc' hdisj, ?_, fun c hc => ?_⟩
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hc₀, hcard]
      have : 1 ≤ C.card := Finset.card_pos.2 ⟨c₀, hc₀⟩
      omega
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact (hlen c₀ hc₀).trans hlen'
      · exact hlen c (Finset.mem_of_mem_erase hc)
  · push Not at hu
    exact ⟨C, ⟨fun c hc => (hoth V F u v h c (hC.1 c hc) (hu c hc)).1, hC.2⟩, hcard, hlen⟩

theorem lem_butterfly_cycles.step_iterate (hundo : Paper.Statements.lem_butterfly_cycles.step_undo) :
    Paper.Statements.lem_butterfly_cycles.step_iterate := by
  intro V _ k ℓ F G hFG
  induction hFG with
  | refl F => exact id
  | step F G u v h hc _ ih => exact fun hG => hundo V k ℓ F u v h hc (ih hG)

theorem lem_butterfly_cycles (hred : Paper.Statements.lem_butterfly_cycles.step_reduce)
    (hiso : Paper.Statements.lem_butterfly_cycles.step_iso)
    (hit : Paper.Statements.lem_butterfly_cycles.step_iterate) : Paper.Statements.lem_butterfly_cycles := by
  intro k ℓ _ _ V W _ _ D M ⟨F, G, hFD, hFG, hGM⟩ hM
  exact hred V k ℓ F D hFD (hit V k ℓ F G hFG (hiso V W k ℓ G M hGM hM))


theorem sec_main_younger.c2_model_iff_cycle (hbc : Paper.Statements.lem_butterfly_cycles)
    (hout : Paper.Statements.sec_prelim_digraphs.cycle_outdeg)
    (hsub : Paper.Statements.sec_prelim_digraphs.cycle_subgraph) :
    Paper.Statements.sec_main_younger.c2_model_iff_cycle := by
  intro V _ F
  constructor
  · intro hm
    have h2 : HasLongCyclePacking twoCycle 1 2 := by
      refine ⟨{[0, 1]}, isCyclePacking_singleton ?_, rfl, by simp⟩
      refine ⟨le_rfl, ⟨⟨by simp, by simp [twoCycle], by simp [twoCycle]⟩, by simp⟩, 1, 0, rfl, rfl,
        by simp [twoCycle]⟩
    obtain ⟨C, hC, hcard, -⟩ := hbc 1 2 le_rfl le_rfl V ℕ F twoCycle hm h2
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
    exact ⟨c, hC.1 c hc⟩
  · rintro ⟨c, hc⟩
    have key : ∀ n, ∀ Z : List V, Z.length = n + 2 → Z.Nodup →
        ∃ G, ButterflyContracts (cycleGraph Z) G ∧ IsIso G twoCycle := by
      intro n
      induction n with
      | zero =>
        intro Z hZ hnd
        obtain ⟨a, b, rfl⟩ : ∃ a b, Z = [a, b] := by
          match Z, hZ with
          | [a, b], _ => exact ⟨a, b, rfl⟩
        exact ⟨_, ButterflyContracts.refl _, cycleGraph_pair_isIso (by simpa using hnd)⟩
      | succ n ih =>
        intro Z hZ hnd
        obtain ⟨a, b, r, rest, rfl⟩ : ∃ a b r rest, Z = a :: b :: r :: rest := by
          match Z, hZ with
          | a :: b :: r :: rest, _ => exact ⟨a, b, r, rest, rfl⟩
        have hcyc := isCycle_cycleGraph_self hnd (by simp)
        have hab : (a, b) ∈ (cycleGraph (a :: b :: r :: rest)).arcs :=
          IsPath.mem_arcs hcyc.2.1 (by simp)
        have hdeg := hout V _ _ hcyc a (by simp)
        have honly : ∀ e ∈ (cycleGraph (a :: b :: r :: rest)).arcs, e.1 = a → e = (a, b) := by
          intro e he he1
          unfold Digraph.outDeg at hdeg
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hdeg
          have h1 : e ∈ (cycleGraph (a :: b :: r :: rest)).arcs.filter (fun e => e.1 = a) :=
            Finset.mem_filter.2 ⟨he, he1⟩
          have h2 : (a, b) ∈ (cycleGraph (a :: b :: r :: rest)).arcs.filter (fun e => e.1 = a) :=
            Finset.mem_filter.2 ⟨hab, rfl⟩
          rw [hx, Finset.mem_singleton] at h1 h2
          rw [h1, h2]
        have hnd' : (a :: r :: rest).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
          exact ⟨⟨hnd.1.2.1, hnd.1.2.2⟩, hnd.2.2⟩
        obtain ⟨G, hG, hGi⟩ := ih (a :: r :: rest) (by simp at hZ ⊢; omega) hnd'
        refine ⟨G, ButterflyContracts.step _ G a b hab ⟨hab, Or.inl honly⟩ ?_, hGi⟩
        rw [contract_cycleGraph hnd hab]
        exact hG
    obtain ⟨G, hG, hGi⟩ := key (c.length - 2) c (by have := hc.1; omega) hc.2.1.2
    exact ⟨cycleGraph c, G, hsub V F c hc, hG, hGi⟩

/-- Line 9984: `prop:akkw` with `H` the directed cycle of length two, `k = ν(D) + 1` and `w = dtw(D)`; the
`C₂`-models are the subgraphs containing a cycle (`c2_model_iff_cycle`). Tacit use: `C₂` is strongly
connected (each of its two vertices reaches itself, `sec_prelim_digraphs.reach_self`, and the other by an
arc), as `prop:akkw` requires. -/
theorem sec_main_younger.akkw_c2_weaker (hak : Paper.Statements.prop_akkw)
    (hc2 : Paper.Statements.sec_main_younger.c2_model_iff_cycle)
    (hn : Paper.Statements.def_nu_tau.nu_well_defined)
    (ht : Paper.Statements.sec_main_younger.tau_well_defined)
    (hrs : Paper.Statements.sec_prelim_digraphs.reach_self) :
    Paper.Statements.sec_main_younger.akkw_c2_weaker := by
  intro V _ D
  by_cases hD : D.verts = ∅
  · have h0 : tau D = 0 := by
      have := (ht V D).2.2 ∅ ⟨Finset.empty_subset _, fun c hc => ?_⟩
      · simpa using this
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' hc)
      have := IsCycle.mem_verts' hc hx
      rw [Paper.Lib.Digraph.deleteVerts_verts, hD] at this
      simp at this
    rw [h0, dtw_of_empty hD]; simp
  · have hdtw := dtw_nonneg (Finset.nonempty_iff_ne_empty.2 hD)
    rcases hak ℕ twoCycle (twoCycle_stronglyConnected hrs) (nu D + 1) (dtw D).toNat (by omega) V D
        (Int.self_le_toNat _) with hm | ⟨X, hX, hXc, hno⟩
    · exfalso
      obtain ⟨Fm, hFm, hdisj⟩ := hm
      have hcyc : ∀ i, ∃ c, IsCycle D c ∧ ∀ v ∈ c, v ∈ (Fm i).verts := by
        intro i
        obtain ⟨c, hc⟩ := (hc2 V (Fm i)).1 (hFm i).2
        exact ⟨c, IsCycle.mono (hFm i).1 hc, fun v hv => IsCycle.mem_verts' hc hv⟩
      choose c hc hcv using hcyc
      have hinj : Function.Injective c := by
        intro i j hij
        by_contra hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (IsCycle.ne_nil' (hc i))
        exact Finset.disjoint_left.1 (hdisj i j hne) (hcv i x hx) (hcv j x (hij ▸ hx))
      have hpack : IsCyclePacking D (Finset.univ.image c) := by
        refine ⟨fun c' hc' => ?_, fun c₁ hc₁ c₂ hc₂ hne => ?_⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc'
          exact hc i
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc₁)
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc₂)
          have hij : i ≠ j := fun h => hne (by rw [h])
          rw [Finset.disjoint_left]
          intro x hx hx'
          exact Finset.disjoint_left.1 (hdisj i j hij) (hcv i x (List.mem_toFinset.1 hx))
            (hcv j x (List.mem_toFinset.1 hx'))
      have := (hn V D).2 _ hpack
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
      omega
    · have hfvs : IsFeedbackVertexSet D X := by
        refine ⟨hX, fun c hc => hno (D.deleteVerts X) ⟨isSubgraph_refl _, ?_⟩⟩
        exact (hc2 V (D.deleteVerts X)).2 ⟨c, hc⟩
      have hτ := (ht V D).2.2 X hfvs
      have h1 : (X.card : ℤ) ≤ ((nu D + 1) * ((dtw D).toNat + 1) : ℕ) := by exact_mod_cast hXc
      have h2 : (((dtw D).toNat : ℕ) : ℤ) = dtw D := Int.toNat_of_nonneg hdtw
      push_cast at h1
      rw [h2] at h1
      calc (tau D : ℤ) ≤ X.card := by exact_mod_cast hτ
        _ ≤ _ := h1
        _ = _ := by ring


theorem sec_main_patterns.hits_iff : Paper.Statements.sec_main_patterns.hits_iff := by
  intro U _ H V _ D X hX
  constructor
  · intro hmeet hm
    apply hmeet (D.deleteVerts X) ⟨Paper.Lib.deleteVerts_isSubgraph D X, hm⟩
    rw [Paper.Lib.Digraph.deleteVerts_verts]
    exact Finset.disjoint_sdiff
  · intro hno F ⟨hFD, hHF⟩ hdisj
    exact hno (IsButterflyMinor.mono hHF (isSubgraph_deleteVerts_iff.2 ⟨hFD, hdisj.symm⟩))

theorem sec_main_patterns.ep_polynomial (hcsp : Paper.Statements.cor_strong_pattern)
    (hits : Paper.Statements.sec_main_patterns.hits_iff) :
    Paper.Statements.sec_main_patterns.ep_polynomial := by
  intro U _ H s hH hs hm
  have hW : HasErdosPosaPropertyWith H (fun k => k * pk (s * k)) := by
    intro k hk V _ D
    rcases hcsp.1 U H s hH hs hm k hk V D with h | ⟨X, hX, hXc, hno⟩
    · exact Or.inl h
    · exact Or.inr ⟨X, hX, hXc, (hits U H V D X hX).2 fun hm' =>
        hno (D.deleteVerts X) ⟨isSubgraph_refl _, hm'⟩⟩
  exact ⟨⟨_, hW⟩, hW, hcsp.2 s hs⟩

/-- Lines 10076-10078: (1) a decomposition of `def:dtw` is one of [Johnson2001] (unique paths from the root
give unique walks; the vertices `r > e` reached from the head of `e` by a walk are those of the subtree,
reached by a path: tacit use of `sec_prelim_digraphs.reach_iff_walk`); (3) it is one of HKMM26b (a closed
walk of `D - Θ_e` through a vertex of the union below `e` can be rotated to start and end there: tacit use
of `sec_prelim_digraphs.concat_wd`; normality then keeps it inside); (2), (4): applied to a decomposition of
width `dtw(D)`, which exists for a digraph with a vertex ("Hence, the directed treewidth used in [AKKW16,
HKMM26b] is at most `dtw`", tacitly using that the minimum of `def:dtw` is attained, `def_dtw.wd`). -/
theorem sec_main_patterns.decomp_compat (hdtw : Paper.Statements.def_dtw.wd)
    (hrw : Paper.Statements.sec_prelim_digraphs.reach_iff_walk) (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.sec_main_patterns.decomp_compat := by
  have h1 : ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
      (Ω : ℕ → Finset V), IsArborealDecomp D Y Θ Ω → IsJRSTDecomp D Y Θ Ω := by
    classical
    intro V _ D Y Θ Ω hd
    obtain ⟨⟨r, hr⟩, hΘ, hΩ, hdisj, hcov, hnorm⟩ := hd
    -- the arborescence: the unique path from the root gives a unique walk (in-tree characterization)
    have hJ : IsJRSTArborescence Y r := by
      have hI := (isArborescence_iff_inArb Y r).1 hr
      refine ⟨hr.2.2.1, fun y hy => ?_⟩
      obtain ⟨Q, hQ, hs, he⟩ := hr.2.2.2 y hy
      exact ⟨Q, ⟨hQ.1, hs, he⟩, fun W ⟨hW, hWs, hWe⟩ =>
        InArb.walk_unique hI _ W Q y le_rfl hW hWs hWe hQ.1 hs he⟩
    refine ⟨⟨r, hJ⟩, hΘ, hΩ, hdisj, hcov, fun e he => ?_⟩
    have heq : (Y.verts.filter (fun r => ∃ Wk : List ℕ, IsWalk Y Wk ∧ StartsAt Wk e.2 ∧ EndsAt Wk r)) =
        subtreeBelow Y e := by
      unfold subtreeBelow
      exact Finset.filter_congr fun x _ => (reachable_iff_exists_walk hrw).symm
    rw [heq]
    exact hnorm e he
  have h3 : ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
      (Ω : ℕ → Finset V), IsArborealDecomp D Y Θ Ω → IsHKMMDecomp D Y Θ Ω := by
    intro V _ D Y Θ Ω hd
    obtain ⟨hr, hΘ, hΩ, hdisj, hcov, hnorm⟩ := hd
    refine ⟨hr, hΘ, fun y hy => (hΩ y hy).2, hdisj, hcov, fun e he Wl hW hc ⟨a, haW, haA⟩ b hbW hbD => ?_⟩
    obtain ⟨W', hW', hs, hend, hsub⟩ := IsWalk.rotate_closed hcw hW hc haW
    have := (hnorm e he).2 W' hW' ⟨a, haA, hs⟩ ⟨a, haA, hend⟩ b (hsub b hbW)
    rcases Finset.mem_union.1 this with h | h
    · exact absurd h ((isWalk_deleteVerts_iff.1 hW).2 b hbW)
    · exact h
  refine ⟨h1, fun V _ D hD => ?_, h3, fun V _ D hD => ?_⟩
  · obtain ⟨Y, Θ, Ω, hd, hw⟩ := (hdtw V D hD).1
    exact ⟨Y, Θ, Ω, h1 V D Y Θ Ω hd, hw.le⟩
  · obtain ⟨Y, Θ, Ω, hd, hw⟩ := (hdtw V D hD).1
    exact ⟨Y, Θ, Ω, h3 V D Y Θ Ω hd, hw.le⟩

theorem prop_akkw (hcite : Paper.Cited.AKKW16_lem_4_2_bound)
    (hdc : Paper.Statements.sec_main_patterns.decomp_compat) : Paper.Statements.prop_akkw := by
  intro U _ H hH k w hk V _ D hd
  by_cases hD : D.verts = ∅
  · refine Or.inr ⟨∅, Finset.empty_subset _, by simp, fun F ⟨hF, hm⟩ => ?_⟩
    obtain ⟨x, hx⟩ := IsButterflyMinor.verts_nonempty hm hH.1
    have := hF.1 hx
    rw [Paper.Lib.Digraph.deleteVerts_verts, hD] at this
    simp at this
  · obtain ⟨R, X, W, hR, hw⟩ := hdc.2.1 V D (Finset.nonempty_iff_ne_empty.2 hD)
    rcases hcite U H hH w k V D ⟨R, X, W, hR, hw.trans hd⟩ with h | ⟨S, hS, hSc, hno⟩
    · exact Or.inl h
    · exact Or.inr ⟨S, hS, hSc, fun F ⟨hF, hm⟩ => hno (IsButterflyMinor.mono hm hF)⟩


theorem cor_strong_pattern.step_grid (hg : Paper.Statements.sec_main.grid_main_p) :
    Paper.Statements.cor_strong_pattern.step_grid := by
  intro s k hs hk V _ D h
  exact hg (s * k) (by nlinarith) V D h

/-- Line 10169: "we have `dtw(D) ≤ p(sk)-1`, since `dtw(D)` is an integer and, by `lem:pk-degree`, so is
`p(sk)`". `lem_pk_degree` is kept as a hypothesis, although `pk` is `ℕ`-valued, so the integrality is
automatic. -/
theorem cor_strong_pattern.step_small_dtw (_hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.cor_strong_pattern.step_small_dtw := by
  intro s k _ _ V _ D h
  omega

theorem cor_strong_pattern.step_akkw (hak : Paper.Statements.prop_akkw)
    (hpk : Paper.Statements.lem_pk_degree) : Paper.Statements.cor_strong_pattern.step_akkw := by
  intro U _ H s hH hs k hk V _ D hd
  have hp := (hpk.2.2.2 (s * k) (by nlinarith)).2.2
  have := hak U H hH k (pk (s * k) - 1) hk V D (by push_cast [Nat.cast_sub hp]; omega)
  rwa [Nat.sub_add_cancel hp] at this

theorem cor_strong_pattern.step_degree (hpk : Paper.Statements.lem_pk_degree) :
    Paper.Statements.cor_strong_pattern.step_degree := by
  intro s hs
  obtain ⟨P, hP, hPe⟩ := hpk.2.2.1
  refine ⟨X * P.comp (C (s : ℚ) * X), ?_, fun k hk => ?_⟩
  · have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have hcomp : (P.comp (C (s : ℚ) * X)).natDegree = 20031568 := by
      rw [natDegree_comp, hP, natDegree_C_mul_X _ hs0, mul_one]
    have hne : P.comp (C (s : ℚ) * X) ≠ 0 :=
      ne_zero_of_natDegree_gt (n := 0) (by rw [hcomp]; norm_num)
    rw [natDegree_X_mul hne, hcomp]
  · simp only [eval_mul, eval_X, eval_comp, eval_C]
    have := hPe (s * k) (by nlinarith)
    push_cast at this ⊢
    rw [this]

theorem cor_strong_pattern.step_models (hiso : Paper.Statements.par_butterfly_compose.iso_transport) :
    Paper.Statements.cor_strong_pattern.step_models := by
  intro U _ H s k _ _ hm
  refine ⟨fun i => copyOf (i.1 + 1) (cylGrid s), fun i => ⟨⟨?_, ?_⟩, ?_⟩, fun i j hij => ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hy⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    exact Finset.mem_image.2 ⟨(i.1 + 1, f), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hf⟩, rfl⟩
  · exact hiso _ _ _ _ _ _ (copyOf_isIso _ _) hm
  · rw [VDisjoint, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', -, hyy⟩ := Finset.mem_image.1 hx'
    exact hij (Fin.ext (by simpa using (Prod.ext_iff.1 hyy).1.symm))

theorem cor_strong_pattern.step_preimages (hswap : Paper.Statements.par_butterfly_compose.step_swap)
    (hdel : Paper.Statements.par_butterfly_compose.step_delete_new) :
    Paper.Statements.cor_strong_pattern.step_preimages := by
  classical
  intro V W _ _ D M k Ms ⟨F, G, hFD, hFG, f, hbij, harc⟩ hMs hdisj
  -- the preimages in `G` under the isomorphism
  set Gs : Fin k → Digraph V := fun i => restrictTo G (G.verts.filter (fun x => f x ∈ (Ms i).verts))
    (G.arcs.filter (fun e => (f e.1, f e.2) ∈ (Ms i).arcs)) with hGs
  have hGsub : ∀ i, (Gs i).IsSubgraph G := fun i => restrictTo_isSubgraph _ _ _
  have hGiso : ∀ i, IsIso (Gs i) (Ms i) := fun i => IsIso.restrict_preimage hbij harc (hMs i)
  have hGdisj : ∀ i j, i ≠ j → VDisjoint (Gs i) (Gs j) := by
    intro i j hij
    rw [VDisjoint, Finset.disjoint_left]
    intro x hx hx'
    simp only [hGs, restrictTo, Finset.mem_inter, Finset.mem_filter] at hx hx'
    exact Finset.disjoint_left.1 (hdisj i j hij) hx.2.2 hx'.2.2
  -- the preimages under the butterfly contractions
  have hpull : ∀ F G : Digraph V, ButterflyContracts F G → ∀ Gs : Fin k → Digraph V,
      (∀ i, (Gs i).IsSubgraph G) → (∀ i j, i ≠ j → VDisjoint (Gs i) (Gs j)) →
      ∃ Fs : Fin k → Digraph V, (∀ i, (Fs i).IsSubgraph F) ∧ (∀ i j, i ≠ j → VDisjoint (Fs i) (Fs j)) ∧
        ∀ i, ButterflyContracts (Fs i) (Gs i) := by
    intro F G hFG
    induction hFG with
    | refl F => exact fun Gs hsub hd => ⟨Gs, hsub, hd, fun i => ButterflyContracts.refl _⟩
    | step F G u v h hc _ ih =>
      intro Gs hsub hd
      obtain ⟨Fs', hFs', hd', hbc'⟩ := ih Gs hsub hd
      have hcase : ∀ i, ∃ Fi : Digraph V, Fi.IsSubgraph F ∧ Fi.verts ⊆ (Fs' i).verts ∪ {v} ∧
          (u ∉ (Fs' i).verts → Fi.verts ⊆ (Fs' i).verts) ∧ ButterflyContracts Fi (Gs i) := by
        intro i
        by_cases hu : u ∈ (Fs' i).verts
        · obtain ⟨F', h', hF'F, hc', heq⟩ := hswap V F u v h hc (Fs' i) (hFs' i) hu
          refine ⟨F', hF'F, ?_, fun h => absurd hu h, ButterflyContracts.step F' _ u v h' hc' ?_⟩
          · intro x hx
            by_cases hxv : x = v
            · exact Finset.mem_union_right _ (Finset.mem_singleton.2 hxv)
            · refine Finset.mem_union_left _ ?_
              rw [← heq, contract_verts]
              exact Finset.mem_erase.2 ⟨hxv, hx⟩
          · rw [heq]; exact hbc' i
        · have := hdel V F u v h (Fs' i) (hFs' i) hu
          exact ⟨Fs' i, IsSubgraph.trans this (Paper.Lib.deleteVerts_isSubgraph F _),
            Finset.subset_union_left, fun _ => subset_rfl, hbc' i⟩
      choose Fs hFs hFsv hFsu hFsbc using hcase
      refine ⟨Fs, hFs, fun i j hij => ?_, hFsbc⟩
      have hvnot : ∀ l, v ∉ (Fs' l).verts := by
        intro l hv
        have := (hFs' l).1 hv
        rw [contract_verts] at this
        simp at this
      rw [VDisjoint, Finset.disjoint_left]
      intro x hxi hxj
      by_cases hui : u ∈ (Fs' i).verts
      · have huj : u ∉ (Fs' j).verts := fun huj =>
          Finset.disjoint_left.1 (hd' i j hij) hui huj
        have hxj' := hFsu j huj hxj
        rcases Finset.mem_union.1 (hFsv i hxi) with hx | hx
        · exact Finset.disjoint_left.1 (hd' i j hij) hx hxj'
        · rw [Finset.mem_singleton] at hx
          exact hvnot j (hx ▸ hxj')
      · have hxi' := hFsu i hui hxi
        rcases Finset.mem_union.1 (hFsv j hxj) with hx | hx
        · exact Finset.disjoint_left.1 (hd' i j hij) hxi' hx
        · rw [Finset.mem_singleton] at hx
          exact hvnot i (hx ▸ hxi')
  obtain ⟨Fs, hFs, hFd, hFbc⟩ := hpull F G hFG Gs hGsub hGdisj
  exact ⟨Fs, fun i => IsSubgraph.trans (hFs i) hFD, hFd, fun i =>
    ⟨Fs i, Gs i, isSubgraph_refl _, hFbc i, hGiso i⟩⟩

theorem cor_strong_pattern.step_lift (hpre : Paper.Statements.cor_strong_pattern.step_preimages)
    (htrans : Paper.Statements.par_butterfly_compose.trans) :
    Paper.Statements.cor_strong_pattern.step_lift := by
  intro U _ H V W _ _ D M k hMD ⟨Fm, hFm, hdisj⟩
  obtain ⟨Ds, hDs, hDd, hDm⟩ := hpre V W D M k Fm hMD (fun i => (hFm i).1) hdisj
  exact ⟨Ds, fun i => ⟨hDs i, htrans V W U (Ds i) (Fm i) H (hDm i) (hFm i).2⟩, hDd⟩

theorem cor_strong_pattern (hgrid : Paper.Statements.cor_strong_pattern.step_grid)
    (hblocks : Paper.Statements.cor_strong_pattern.step_blocks)
    (hmodels : Paper.Statements.cor_strong_pattern.step_models)
    (hlift : Paper.Statements.cor_strong_pattern.step_lift)
    (htrans : Paper.Statements.par_butterfly_compose.trans)
    (hsmall : Paper.Statements.cor_strong_pattern.step_small_dtw)
    (hakkw : Paper.Statements.cor_strong_pattern.step_akkw)
    (hdeg : Paper.Statements.cor_strong_pattern.step_degree) : Paper.Statements.cor_strong_pattern := by
  refine ⟨fun U _ H s hH hs hm k hk V _ D => ?_, hdeg⟩
  by_cases hdtw : (pk (s * k) : ℤ) ≤ dtw D
  · have hG := hgrid s k hs hk V D hdtw
    obtain ⟨-, G, hCA, hiso⟩ := hblocks s k hs hk
    have hM : IsButterflyMinor (disjCopies k (cylGrid s)) (cylGrid (s * k)) :=
      ⟨blockSubgraph s k, G, ⟨subset_rfl, Finset.filter_subset _ _⟩,
        ContractsAlong.butterflyContracts hCA, ⟨blockIsoMap s, hiso⟩⟩
    have hMD := htrans V (ℕ × ℕ) (ℕ × (ℕ × ℕ)) D (cylGrid (s * k)) (disjCopies k (cylGrid s)) hG hM
    exact Or.inl (hlift U H V (ℕ × (ℕ × ℕ)) D (disjCopies k (cylGrid s)) k hMD
      (hmodels U H s k hs hk hm))
  · exact hakkw U H s hH hs k hk V D (hsmall s k hs hk V D hdtw)

end Paper.Proofs
