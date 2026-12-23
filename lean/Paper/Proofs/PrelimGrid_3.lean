import Paper.Lib.PrelimGrid
import Paper.Statements.PrelimGrid
import Paper.Cited.Prelim

/-!
# Proofs of the claims of Section 3.7 (`sec:prelim-grid`): butterfly minors, the cylindrical grid,
`prop:rst-lower`, `prop:dtw-bidirected` and `prop:grid-lower-bound`

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of `X`
uses (the proof rule); helper lemmas are in `Paper.Lib.PrelimGrid`.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.PrelimGrid

theorem fig_butterfly : Paper.Statements.fig_butterfly := by
  have h : (5, 6) ∈ figButterflyF.arcs := by decide
  -- the contraction, written without the proof `h`, so that `decide` evaluates it
  have hv : (contract figButterflyF 5 6 h).verts = figButterflyF.verts.erase 6 := rfl
  have ha : (contract figButterflyF 5 6 h).arcs = ((figButterflyF.arcs.erase (5, 6)).image
      (fun e => (mergeInto 5 6 e.1, mergeInto 5 6 e.2))).filter (fun e => e.1 ≠ e.2) := rfl
  refine ⟨h, by decide, by decide, by decide, ?_⟩
  refine ⟨fun x => if x = 5 then 7 else x, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [hv] at hx
    have : ∀ x ∈ figButterflyF.verts.erase 6, (if x = 5 then 7 else x) ∈ figButterflyRes.verts := by
      decide
    exact this x hx
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    rw [hv] at hx hy
    have : ∀ x ∈ figButterflyF.verts.erase 6, ∀ y ∈ figButterflyF.verts.erase 6,
        (if x = 5 then 7 else x) = (if y = 5 then 7 else y) → x = y := by decide
    exact this x hx y hy hxy
  · intro y hy
    simp only [Finset.mem_coe] at hy
    have : ∀ y ∈ figButterflyRes.verts, ∃ x ∈ figButterflyF.verts.erase 6,
        (if x = 5 then 7 else x) = y := by decide
    obtain ⟨x, hx, hxy⟩ := this y hy
    exact ⟨x, by rw [hv]; exact hx, hxy⟩
  · rw [hv, ha]
    decide

theorem par_butterfly_compose.step_swap : Paper.Statements.par_butterfly_compose.step_swap := by
  classical
  intro V _ F u v h hc G' hG' hu
  have hvF : v ∈ F.verts := (F.arcs_sub _ h).2
  have hG'v : ∀ x ∈ G'.verts, x ∈ F.verts ∧ x ≠ v := by
    intro x hx
    have := hG'.1 hx
    simp only [contract, Finset.mem_erase] at this
    exact ⟨this.2, this.1⟩
  have hmem : ∀ x, mergeInto u v x ∈ G'.verts → x ∈ insert v G'.verts := by
    intro x hx
    unfold mergeInto at hx
    split_ifs at hx with hxv
    · rw [hxv]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hx
  let A := F.arcs.filter (fun e => e ≠ (u, v) ∧ (mergeInto u v e.1, mergeInto u v e.2) ∈ G'.arcs)
  let F' : Digraph V :=
    { verts := insert v G'.verts
      arcs := insert (u, v) A
      arcs_sub := by
        intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩
        · have := (Finset.mem_filter.1 he).2.2
          have h2 := G'.arcs_sub _ this
          exact ⟨hmem _ h2.1, hmem _ h2.2⟩
      loopless := by
        intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · exact F.loopless _ h
        · exact F.loopless e (Finset.mem_filter.1 he).1 }
  have h' : (u, v) ∈ F'.arcs := Finset.mem_insert_self _ _
  have hsub : F'.IsSubgraph F := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hvF
      · exact (hG'v x hx).1
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact h
      · exact (Finset.mem_filter.1 he).1
  refine ⟨F', h', hsub, ⟨h', ?_⟩, ?_⟩
  · rcases hc.2 with hc | hc
    · exact Or.inl fun e he he1 => hc e (hsub.2 he) he1
    · exact Or.inr fun e he he2 => hc e (hsub.2 he) he2
  · apply Paper.Lib.Digraph.ext'
    · show (insert v G'.verts).erase v = G'.verts
      rw [Finset.erase_insert]
      exact fun hv => (hG'v v hv).2 rfl
    · show (((insert (u, v) A).erase (u, v)).image
        (fun e => (mergeInto u v e.1, mergeInto u v e.2))).filter (fun e => e.1 ≠ e.2) = G'.arcs
      rw [Finset.erase_insert (fun h'' => (Finset.mem_filter.1 h'').2.1 rfl)]
      ext g
      simp only [Finset.mem_filter, Finset.mem_image, A]
      constructor
      · rintro ⟨⟨e, ⟨-, -, he⟩, rfl⟩, -⟩
        exact he
      · intro hg
        have := hG'.2 hg
        simp only [contract, Finset.mem_filter, Finset.mem_image, Finset.mem_erase] at this
        obtain ⟨⟨e, ⟨hne, he⟩, rfl⟩, hloop⟩ := this
        exact ⟨⟨e, ⟨he, hne, hg⟩, rfl⟩, hloop⟩

theorem par_butterfly_compose.step_delete_new : Paper.Statements.par_butterfly_compose.step_delete_new := by
  intro V _ F u v h G' hG' hu
  have hvert : ∀ x ∈ G'.verts, x ∈ F.verts ∧ x ≠ v ∧ x ≠ u := by
    intro x hx
    have := hG'.1 hx
    simp only [contract, Finset.mem_erase] at this
    exact ⟨this.2, this.1, fun h' => hu (h' ▸ hx)⟩
  refine ⟨fun x hx => ?_, fun g hg => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hvert x hx
    simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_inter, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨h1, h1, by tauto⟩
  · have hgv := G'.arcs_sub g hg
    have := hG'.2 hg
    simp only [contract, Finset.mem_filter, Finset.mem_image, Finset.mem_erase] at this
    obtain ⟨⟨e, ⟨-, he⟩, hge⟩, -⟩ := this
    have h1 := hvert g.1 hgv.1
    have h2 := hvert g.2 hgv.2
    -- the ends of `e` are not `v`, since their images are not `u`
    have he1 : e.1 ≠ v := by
      intro h''
      have : mergeInto u v e.1 = u := by simp [mergeInto, h'']
      rw [← hge] at h1
      exact h1.2.2 this
    have he2 : e.2 ≠ v := by
      intro h''
      have : mergeInto u v e.2 = u := by simp [mergeInto, h'']
      rw [← hge] at h2
      exact h2.2.2 this
    have hge' : g = e := by
      rw [← hge]; simp [mergeInto, he1, he2]
    subst hge'
    simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨he, ⟨h1.1, by tauto⟩, ⟨h2.1, by tauto⟩⟩

theorem par_butterfly_compose.step_iterate (hs : Paper.Statements.par_butterfly_compose.step_swap)
    (hd : Paper.Statements.par_butterfly_compose.step_delete_new) :
    Paper.Statements.par_butterfly_compose.step_iterate := by
  intro V _ F G hops
  induction hops with
  | refl F => exact ⟨F, Paper.Lib.isSubgraph_refl F, ButterflyContracts.refl F⟩
  | del F F'' G hF _ ih =>
    obtain ⟨F', hF', hbc⟩ := ih
    exact ⟨F', Paper.Lib.IsSubgraph.trans hF' hF, hbc⟩
  | contr F G u v h hc _ ih =>
    obtain ⟨G', hG', hbc⟩ := ih
    by_cases hu : u ∈ G'.verts
    · obtain ⟨F', h', hF', hc', heq⟩ := hs V F u v h hc G' hG' hu
      refine ⟨F', hF', ButterflyContracts.step F' G u v h' hc' ?_⟩
      rw [heq]; exact hbc
    · exact ⟨G', Paper.Lib.IsSubgraph.trans (hd V F u v h G' hG' hu)
        (Paper.Lib.deleteVerts_isSubgraph F _), hbc⟩

theorem par_butterfly_compose (hi : Paper.Statements.par_butterfly_compose.step_iterate) :
    Paper.Statements.par_butterfly_compose := by
  intro V W _ M D
  constructor
  · rintro ⟨G, hops, hiso⟩
    obtain ⟨F', hF', hbc⟩ := hi V D G hops
    exact ⟨F', G, hF', hbc, hiso⟩
  · rintro ⟨F, G, hF, hbc, hiso⟩
    exact ⟨G, ButterflyOps.del D F G hF (ButterflyContracts.toOps hbc), hiso⟩

theorem par_butterfly_compose.iso_transport : Paper.Statements.par_butterfly_compose.iso_transport := by
  intro V W X _ _ G M N hGM ⟨F, F₂, hF, hbc, hiso⟩
  obtain ⟨F', hF', hF'F⟩ := IsIso.restrict hGM hF
  obtain ⟨G₂, hbc', hiso'⟩ := IsIso.butterflyContracts hF'F hbc
  exact ⟨F', G₂, hF', hbc', IsIso.trans' hiso' hiso⟩

theorem par_butterfly_compose.trans (hc : Paper.Statements.par_butterfly_compose)
    (hi : Paper.Statements.par_butterfly_compose.iso_transport) :
    Paper.Statements.par_butterfly_compose.trans := by
  intro V W X _ _ D M N ⟨F, G, hF, hbc, hGM⟩ hNM
  obtain ⟨F₂, G₂, hF₂, hbc₂, hiso₂⟩ := hi V W X G M N hGM hNM
  have hops : ButterflyOps D G₂ :=
    ButterflyOps.del D F G₂ hF (ButterflyOps.trans' (ButterflyContracts.toOps hbc)
      (ButterflyOps.del G F₂ G₂ hF₂ (ButterflyContracts.toOps hbc₂)))
  exact (hc V X N D).1 ⟨G₂, hops, hiso₂⟩

theorem sec_prelim_grid.vertices_distinct : Paper.Statements.sec_prelim_grid.vertices_distinct := by
  intro V _ F k C P v _ hd i hi j hj i' hi' j' hj' heq
  obtain ⟨hCi, hPj⟩ := IsCylGridData.mem hd hi hj
  obtain ⟨hCi', hPj'⟩ := IsCylGridData.mem hd hi' hj'
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact Finset.disjoint_left.1 (hd.2.2.2.1 i hi i' hi' hne) hCi (heq ▸ hCi')
  · by_contra hne
    exact Finset.disjoint_left.1 (hd.2.2.2.2.1 j hj j' hj' hne) hPj (heq ▸ hPj')

/-- Line 3994 ("Note that the path `P_j` meets the cycles in the order `C_1, …, C_k` ..."). Tacit use of
the claim of the next sentence, `sec_prelim_grid.vertices_distinct` (line 3995): the vertices
`v_{1,j}, …, v_{k,j}` of `P_j` are distinct, so the arcs of `P_j` determine their order along `P_j`.
This is a forward reference within the paragraph, not a circularity (`vertices_distinct` uses no
claim). -/
theorem sec_prelim_grid.path_order (hvd : Paper.Statements.sec_prelim_grid.vertices_distinct) :
    Paper.Statements.sec_prelim_grid.path_order := by
  intro V _ F k C P v hk hd j hj q hq hPq i hi i' hi' hii'
  have hPj := (hd.2.2.2.2.2.2.2 j hj)
  have hinj : ∀ a ∈ Finset.Icc 1 k, ∀ b ∈ Finset.Icc 1 k, v a j = v b j → a = b :=
    fun a ha b hb hab => (hvd V F k C P v hk hd a ha j hj b hb j hj hab).1
  -- every entry of `q` is some `v a j`
  have hentry : ∀ x ∈ q, ∃ a ∈ Finset.Icc 1 k, x = v a j := by
    intro x hx
    have : x ∈ (P j).verts := by rw [hPq]; exact List.mem_toFinset.2 hx
    rw [hPj.1, Finset.mem_image] at this
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨a, ha, rfl⟩
  have hmemq : ∀ a ∈ Finset.Icc 1 k, v a j ∈ q := by
    intro a ha
    have : v a j ∈ (P j).verts := (IsCylGridData.mem hd ha hj).2
    rw [hPq] at this
    exact List.mem_toFinset.1 this
  -- consecutive entries form arcs of `P_j`
  have hcons : ∀ n (hn : n + 1 < q.length), (q[n], q[n + 1]) ∈ (P j).arcs := by
    intro n hn
    rw [hPq, Paper.Lib.mem_listGraph_arcs]
    refine ⟨?_, ?_⟩
    · unfold listArcs
      rw [List.mem_iff_getElem]
      exact ⟨n, by simp; omega, by simp⟩
    · intro h
      have := (List.Nodup.getElem_inj_iff hq.2).1 h
      omega
  have hne : q ≠ [] := hq.1.1
  have h0 : 0 < q.length := List.length_pos_iff.2 hne
  obtain ⟨a₀, ha₀, hq0⟩ := hentry q[0] (List.getElem_mem h0)
  have hi_ne : v i j ≠ v i' j := fun h => absurd (hinj i hi i' hi' h) (by omega)
  refine ⟨fun hodd => ?_, fun hev => ?_⟩
  · -- odd `j`: indices increase by one along `q`
    have hinv : ∀ n (hn : n < q.length), q[n] = v (a₀ + n) j ∧ a₀ + n ∈ Finset.Icc 1 k := by
      intro n
      induction n with
      | zero => intro _; exact ⟨hq0, ha₀⟩
      | succ n ih =>
        intro hn
        obtain ⟨h1, h2⟩ := ih (by omega)
        have := hcons n hn
        rw [hPj.2, ite_eq_left hodd, Finset.mem_image] at this
        obtain ⟨a, ha, hae⟩ := this
        simp only [Prod.mk.injEq] at hae
        have ha' : a ∈ Finset.Icc 1 k := by
          simp only [Finset.mem_Icc] at ha ⊢; omega
        have : a = a₀ + n := hinj a ha' _ h2 (hae.1.trans h1)
        subst this
        refine ⟨hae.2.symm, ?_⟩
        simp only [Finset.mem_Icc] at ha ⊢; omega
    obtain ⟨n, hn, hqn⟩ := List.getElem_of_mem (hmemq i hi)
    obtain ⟨n', hn', hqn'⟩ := List.getElem_of_mem (hmemq i' hi')
    obtain ⟨e1, e2⟩ := hinv n hn
    obtain ⟨e1', e2'⟩ := hinv n' hn'
    have h1 := hinj _ e2 i hi (e1.symm.trans hqn)
    have h2 := hinj _ e2' i' hi' (e1'.symm.trans hqn')
    refine ⟨hi_ne, n, n', by omega, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hn, hqn]
    · rw [List.getElem?_eq_getElem hn', hqn']
  · -- even `j`: indices decrease by one along `q`
    have hodd : ¬ j % 2 = 1 := by omega
    have hinv : ∀ n (hn : n < q.length), ∃ c, q[n] = v c j ∧ c ∈ Finset.Icc 1 k ∧ c + n = a₀ := by
      intro n
      induction n with
      | zero => intro _; exact ⟨a₀, hq0, ha₀, rfl⟩
      | succ n ih =>
        intro hn
        obtain ⟨c, h1, h2, h3⟩ := ih (by omega)
        have := hcons n hn
        rw [hPj.2, ite_eq_right hodd, Finset.mem_image] at this
        obtain ⟨a, ha, hae⟩ := this
        simp only [Prod.mk.injEq] at hae
        have ha' : a + 1 ∈ Finset.Icc 1 k := by
          simp only [Finset.mem_Icc] at ha ⊢; omega
        have : a + 1 = c := hinj _ ha' _ h2 (hae.1.trans h1)
        refine ⟨a, hae.2.symm, ?_, by omega⟩
        simp only [Finset.mem_Icc] at ha ⊢; omega
    obtain ⟨n, hn, hqn⟩ := List.getElem_of_mem (hmemq i hi)
    obtain ⟨n', hn', hqn'⟩ := List.getElem_of_mem (hmemq i' hi')
    obtain ⟨c, e1, e2, e3⟩ := hinv n hn
    obtain ⟨c', e1', e2', e3'⟩ := hinv n' hn'
    have h1 := hinj _ e2 i hi (e1.symm.trans hqn)
    have h2 := hinj _ e2' i' hi' (e1'.symm.trans hqn')
    refine ⟨Ne.symm hi_ne, n', n, by omega, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem hn', hqn']
    · rw [List.getElem?_eq_getElem hn, hqn]

theorem sec_prelim_grid.no_other (hvd : Paper.Statements.sec_prelim_grid.vertices_distinct) :
    Paper.Statements.sec_prelim_grid.no_other := by
  intro V _ F k C P v hk hd
  have hd' := hd
  obtain ⟨hF, -, -, -, -, -, hC, hP⟩ := hd
  refine ⟨?_, ?_⟩
  · rw [hF]
    ext x
    simp only [Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro (⟨i, hi, hx⟩ | ⟨j, hj, hx⟩)
      · rw [(hC i hi).1, Finset.mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        exact ⟨i, j, ⟨hi, hj⟩, rfl⟩
      · rw [(hP j hj).1, Finset.mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨i, j, ⟨hi, hj⟩, rfl⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact Or.inl ⟨i, hi, (IsCylGridData.mem hd' hi hj).1⟩
  · intro i hi j hj i' hi' j' hj'
    have hinj := hvd V F k C P v hk hd'
    rw [hF, mem_cylGridArcs]
    simp only [Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion]
    simp only [Finset.mem_Icc] at hi hj hi' hj'
    constructor
    · rintro (⟨i'', hi'', he⟩ | ⟨j'', hj'', he⟩)
      · rw [(hC i'' hi'').2, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he
        have hi''' := hi''
        simp only [Finset.mem_Icc] at hi'''
        rcases he with ⟨b, hb, he⟩ | he
        · simp only [Finset.mem_Icc] at hb
          simp only [Prod.mk.injEq] at he
          obtain ⟨e1, e2⟩ := he
          obtain ⟨r1, r2⟩ := hinj i'' hi'' b (by simp; omega) i (by simp; omega) j (by simp; omega) e1
          obtain ⟨r3, r4⟩ := hinj i'' hi'' (b + 1) (by simp; omega) i' (by simp; omega) j'
            (by simp; omega) e2
          subst r1 r2 r3 r4
          exact Or.inl ⟨i'', b, hi''', hb, rfl⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨e1, e2⟩ := he
          obtain ⟨r1, r2⟩ := hinj i'' hi'' (2 * k) (by simp; omega) i (by simp; omega) j
            (by simp; omega) e1.symm
          obtain ⟨r3, r4⟩ := hinj i'' hi'' 1 (by simp; omega) i' (by simp; omega) j'
            (by simp; omega) e2.symm
          subst r1 r2 r3 r4
          exact Or.inr (Or.inl ⟨i'', hi''', rfl⟩)
      · have hj''' := hj''
        simp only [Finset.mem_Icc] at hj'''
        rw [(hP j'' hj'').2] at he
        split_ifs at he with hodd
        · rw [Finset.mem_image] at he
          obtain ⟨a, ha, he⟩ := he
          simp only [Finset.mem_Icc] at ha
          simp only [Prod.mk.injEq] at he
          obtain ⟨e1, e2⟩ := he
          obtain ⟨r1, r2⟩ := hinj a (by simp; omega) j'' hj'' i (by simp; omega) j (by simp; omega) e1
          obtain ⟨r3, r4⟩ := hinj (a + 1) (by simp; omega) j'' hj'' i' (by simp; omega) j'
            (by simp; omega) e2
          subst r1 r2 r3 r4
          exact Or.inr (Or.inr (Or.inl ⟨a, j'', ha, hj''', hodd, rfl⟩))
        · rw [Finset.mem_image] at he
          obtain ⟨a, ha, he⟩ := he
          simp only [Finset.mem_Icc] at ha
          simp only [Prod.mk.injEq] at he
          obtain ⟨e1, e2⟩ := he
          obtain ⟨r1, r2⟩ := hinj (a + 1) (by simp; omega) j'' hj'' i (by simp; omega) j
            (by simp; omega) e1
          obtain ⟨r3, r4⟩ := hinj a (by simp; omega) j'' hj'' i' (by simp; omega) j' (by simp; omega) e2
          subst r1 r2 r3 r4
          exact Or.inr (Or.inr (Or.inr ⟨a, j'', ha, hj''', by omega, rfl⟩))
    · rintro (⟨a, b, ha, hb, he⟩ | ⟨a, ha, he⟩ | ⟨a, b, ha, hb, hodd, he⟩ | ⟨a, b, ha, hb, hev, he⟩)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
        rw [h1, h2, h3, h4]
        refine Or.inl ⟨a, by simp; omega, ?_⟩
        rw [(hC a (by simp; omega)).2]
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, by simp; omega, rfl⟩)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
        rw [h1, h2, h3, h4]
        refine Or.inl ⟨a, by simp; omega, ?_⟩
        rw [(hC a (by simp; omega)).2]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
        rw [h1, h2, h3, h4]
        refine Or.inr ⟨b, by simp; omega, ?_⟩
        rw [(hP b (by simp; omega)).2, ite_eq_left hodd]
        exact Finset.mem_image.2 ⟨a, by simp; omega, rfl⟩
      · simp only [Prod.mk.injEq] at he
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := he
        rw [h1, h2, h3, h4]
        refine Or.inr ⟨b, by simp; omega, ?_⟩
        rw [(hP b (by simp; omega)).2, ite_eq_right (by omega)]
        exact Finset.mem_image.2 ⟨a, by simp; omega, rfl⟩

theorem sec_prelim_grid.iso_unique (hvd : Paper.Statements.sec_prelim_grid.vertices_distinct)
    (hno : Paper.Statements.sec_prelim_grid.no_other) : Paper.Statements.sec_prelim_grid.iso_unique := by
  classical
  intro V W _ _ F F' k C P v C' P' v' hk hd hd'
  set S := Finset.Icc 1 k ×ˢ Finset.Icc 1 (2 * k) with hS
  let f : V → W := fun x =>
    if h : ∃ t ∈ S, v t.1 t.2 = x then v' (Classical.choose h).1 (Classical.choose h).2 else v' 1 1
  have hf : ∀ i ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), f (v i j) = v' i j := by
    intro i hi j hj
    have h : ∃ t ∈ S, v t.1 t.2 = v i j := ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩
    simp only [f, dite_eq_left h]
    obtain ⟨hmem, heq⟩ := Classical.choose_spec h
    obtain ⟨r1, r2⟩ := hvd V F k C P v hk hd _ (Finset.mem_product.1 hmem).1 _
      (Finset.mem_product.1 hmem).2 i hi j hj heq
    rw [r1, r2]
  obtain ⟨hFv, hFa⟩ := hno V F k C P v hk hd
  obtain ⟨hF'v, hF'a⟩ := hno W F' k C' P' v' hk hd'
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, hf⟩
  · intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [hFv, Finset.mem_image] at hx
    obtain ⟨⟨i, j⟩, ht, rfl⟩ := hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 ht
    rw [hf i hi j hj, hF'v]
    exact Finset.mem_image.2 ⟨(i, j), ht, rfl⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    rw [hFv, Finset.mem_image] at hx hy
    obtain ⟨⟨i, j⟩, ht, rfl⟩ := hx
    obtain ⟨⟨i', j'⟩, ht', rfl⟩ := hy
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 ht
    obtain ⟨hi', hj'⟩ := Finset.mem_product.1 ht'
    simp only at hxy
    rw [hf i hi j hj, hf i' hi' j' hj'] at hxy
    obtain ⟨rfl, rfl⟩ := hvd W F' k C' P' v' hk hd' i hi j hj i' hi' j' hj' hxy
    rfl
  · intro y hy
    simp only [Finset.mem_coe] at hy
    rw [hF'v, Finset.mem_image] at hy
    obtain ⟨⟨i, j⟩, ht, rfl⟩ := hy
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 ht
    refine ⟨v i j, ?_, hf i hi j hj⟩
    simp only [Finset.mem_coe]
    rw [hFv]
    exact Finset.mem_image.2 ⟨(i, j), ht, rfl⟩
  · intro a ha b hb
    rw [hFv, Finset.mem_image] at ha hb
    obtain ⟨⟨i, j⟩, ht, rfl⟩ := ha
    obtain ⟨⟨i', j'⟩, ht', rfl⟩ := hb
    obtain ⟨hi, hj⟩ := Finset.mem_product.1 ht
    obtain ⟨hi', hj'⟩ := Finset.mem_product.1 ht'
    simp only
    rw [hf i hi j hj, hf i' hi' j' hj', hFa i hi j hj i' hi' j' hj', hF'a i hi j hj i' hi' j' hj']

theorem sec_prelim_grid.Gk (hiso : Paper.Statements.sec_prelim_grid.iso_unique) :
    Paper.Statements.sec_prelim_grid.Gk := by
  intro k hk
  -- `G_k` with its cycles, paths and vertices `v_{i,j} = (i,j)` is a cylindrical grid of order `k`
  have hdata : IsCylGridData (cylGrid k) k (fun i => cycleGraph (cycL k i))
      (fun j => listGraph (pthL k j)) (fun i j => (i, j)) := by
    have hk1 : 1 ≤ k := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Paper.Lib.Digraph.ext'
      · ext x
        simp only [cylGrid, Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_product, cycGraph_verts hk1, pthGraph_verts, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          exact Or.inl ⟨x.1, h1, x.2, h2, rfl⟩
        · rintro (⟨i, hi, j, hj, rfl⟩ | ⟨j, hj, i, hi, rfl⟩)
          · exact ⟨hi, hj⟩
          · exact ⟨hi, hj⟩
      · ext e
        simp only [cylGrid, Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion]
        rw [mem_cylGridArcs]
        constructor
        · rintro (⟨i, j, hi, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, hodd, rfl⟩ |
            ⟨i, j, hi, hj, hev, rfl⟩)
          · left; refine ⟨i, by simp; omega, ?_⟩
            rw [cycGraph_arcs hk1]
            exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, by simp; omega, rfl⟩)
          · left; refine ⟨i, by simp; omega, ?_⟩
            rw [cycGraph_arcs hk1]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          · right; refine ⟨j, by simp; omega, ?_⟩
            rw [pthGraph_arcs, ite_eq_left hodd]
            exact Finset.mem_image.2 ⟨i, by simp; omega, rfl⟩
          · right; refine ⟨j, by simp; omega, ?_⟩
            rw [pthGraph_arcs, ite_eq_right (by omega)]
            exact Finset.mem_image.2 ⟨i, by simp; omega, rfl⟩
        · rintro (⟨i, hi, he⟩ | ⟨j, hj, he⟩)
          · simp only [Finset.mem_Icc] at hi
            rw [cycGraph_arcs hk1, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he
            rcases he with ⟨b, hb, rfl⟩ | rfl
            · simp only [Finset.mem_Icc] at hb
              exact Or.inl ⟨i, b, hi, hb, rfl⟩
            · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
          · simp only [Finset.mem_Icc] at hj
            rw [pthGraph_arcs] at he
            split_ifs at he with hodd
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
              simp only [Finset.mem_Icc] at ha
              exact Or.inr (Or.inr (Or.inl ⟨a, j, ha, hj, hodd, rfl⟩))
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
              simp only [Finset.mem_Icc] at ha
              exact Or.inr (Or.inr (Or.inr ⟨a, j, ha, hj, by omega, rfl⟩))
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨cycL k i, ⟨by simp [cycL]; omega, ⟨?_, cycL_nodup k i⟩, (i, 2 * k), (i, 1),
        cycL_getLast? hk1, cycL_head? hk1, ret_arc hi⟩, rfl⟩
      rw [Paper.Lib.isWalk_iff_listArcs]
      refine ⟨by simp [cycL]; omega, fun x hx => ?_, fun e he => ?_⟩
      · rw [mem_cycL] at hx
        simp only [cylGrid, Finset.mem_product, Finset.mem_Icc]
        omega
      · obtain ⟨b, h1, h2, rfl⟩ := mem_listArcs_cycL.1 he
        exact cyc_arc hi ⟨h1, h2⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨pthL k j, ⟨?_, pthL_nodup k j⟩, rfl⟩
      rw [Paper.Lib.isWalk_iff_listArcs]
      refine ⟨?_, fun x hx => ?_, fun e he => ?_⟩
      · intro h
        have : (1, j) ∈ pthL k j := mem_pthL.2 ⟨rfl, le_rfl, hk1⟩
        rw [h] at this; simp at this
      · rw [mem_pthL] at hx
        simp only [cylGrid, Finset.mem_product, Finset.mem_Icc]
        omega
      · obtain ⟨a, h1, h2, rfl⟩ := mem_listArcs_pthL.1 he
        split_ifs with hodd
        · exact down_arc ⟨h1, h2⟩ hj hodd
        · exact up_arc ⟨h1, h2⟩ hj (by omega)
    · intro i _ i' _ hii'
      rw [VDisjoint, Finset.disjoint_left]
      intro x hx hx'
      simp only [cycleGraph] at hx hx'
      rw [Paper.Lib.mem_listGraph_verts, cycL_take hk1, List.mem_append, List.mem_singleton,
        mem_cycL] at hx hx'
      rcases hx with hx | rfl <;> rcases hx' with hx' | hx'
      · exact hii' (hx.1.symm.trans hx'.1)
      · exact hii' (hx.1.symm.trans (congrArg Prod.fst hx'))
      · exact hii' (hx'.1.symm.trans rfl).symm
      · exact hii' (congrArg Prod.fst hx')
    · intro j _ j' _ hjj'
      rw [VDisjoint, Finset.disjoint_left]
      intro x hx hx'
      simp only at hx hx'
      rw [Paper.Lib.mem_listGraph_verts, mem_pthL] at hx hx'
      exact hjj' (hx.1.symm.trans hx'.1)
    · intro i hi j hj
      simp only [Finset.mem_Icc] at hi hj
      ext x
      rw [Finset.mem_inter, cycGraph_verts hk1, pthGraph_verts, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨b, -, rfl⟩, ⟨a, -, ha⟩⟩
        simp only [Prod.mk.injEq] at ha
        show (i, b) = (i, j)
        rw [ha.2]
      · rintro rfl
        exact ⟨⟨j, by simp; omega, rfl⟩, ⟨i, by simp; omega, rfl⟩⟩
    · intro i _
      exact ⟨cycGraph_verts hk1, cycGraph_arcs hk1⟩
    · intro j _
      exact ⟨pthGraph_verts k j, pthGraph_arcs k j⟩
  refine ⟨⟨hk, _, _, _, hdata⟩, fun V _ F ⟨_, C, P, v, hd⟩ => ?_⟩
  obtain ⟨f, hf, harc, -⟩ := hiso V (ℕ × ℕ) F (cylGrid k) k C P v _ _ _ hk hd hdata
  exact ⟨f, hf, harc⟩

theorem sec_prelim_grid.subgraph_is_minor : Paper.Statements.sec_prelim_grid.subgraph_is_minor := by
  intro W W' X Y f hf hadj
  refine ⟨fun x => {f x}, fun x => Set.singleton_nonempty _, fun x y hxy => ?_, fun x => ?_,
    fun x y h => ⟨f x, rfl, f y, rfl, hadj x y h⟩⟩
  · rw [Set.disjoint_singleton]
    exact fun h => hxy (hf h)
  · have : Nonempty ({f x} : Set W') := ⟨⟨f x, rfl⟩⟩
    exact SimpleGraph.Connected.of_subsingleton

theorem sec_prelim_grid.minor_trans : Paper.Statements.sec_prelim_grid.minor_trans := by
  intro W₁ W₂ W₃ _ _ _ X Y Z ⟨b₁, hne₁, hd₁, hc₁, ha₁⟩ ⟨b₂, hne₂, hd₂, hc₂, ha₂⟩
  refine ⟨fun x => ⋃ y ∈ b₁ x, b₂ y, fun x => ?_, fun x x' hxx' => ?_, fun x => ?_,
    fun x x' h => ?_⟩
  · obtain ⟨y, hy⟩ := hne₁ x
    obtain ⟨z, hz⟩ := hne₂ y
    exact ⟨z, Set.mem_biUnion hy hz⟩
  · rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨y', hy', hzy'⟩ := Set.mem_iUnion₂.1 hz'
    by_cases hyy : y = y'
    · subst hyy
      exact Set.disjoint_left.1 (hd₁ x x' hxx') hy hy'
    · exact Set.disjoint_left.1 (hd₂ y y' hyy) hzy hzy'
  · exact induce_biUnion_connected (b₁ x) b₂ (hc₁ x) (fun y _ => hc₂ y) ha₂
  · obtain ⟨y, hy, y', hy', hyy'⟩ := ha₁ x x' h
    obtain ⟨z, hz, z', hz', hzz'⟩ := ha₂ y y' hyy'
    exact ⟨z, Set.mem_biUnion hy hz, z', Set.mem_biUnion hy' hz', hzz'⟩

theorem sec_prelim_grid.minor_card : Paper.Statements.sec_prelim_grid.minor_card := by
  rintro W W' _ _ X Y ⟨b, hne, hd, -, -⟩
  choose f hf using hne
  refine Fintype.card_le_of_injective f fun x y hxy => ?_
  by_contra hne'
  exact Set.disjoint_left.1 (hd x y hne') (hf x) (hxy ▸ hf y)

theorem prop_rst_lower.extend_range.K2_tw : Paper.Statements.prop_rst_lower.extend_range.K2_tw := by
  set S := {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset (Fin 2)),
    IsTreeDecomp (⊤ : SimpleGraph (Fin 2)) T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k} with hS
  have h1 : (1 : ℤ) ∈ S := ⟨1, ⊥, fun _ => Finset.univ, isTreeDecomp_single _, fun _ => by simp⟩
  have hlow : ∀ k ∈ S, (1 : ℤ) ≤ k := by
    rintro k ⟨n, T, bag, hT, hk⟩
    obtain ⟨t, h0, h1⟩ := hT.2.2.1 0 1 (by simp)
    have h2 : ({0, 1} : Finset (Fin 2)) ⊆ bag t := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card h2
    have h3 := hk t
    simp at this
    omega
  show sInf S = 1
  exact le_antisymm (csInf_le ⟨1, hlow⟩ h1) (le_csInf ⟨1, h1⟩ hlow)

theorem prop_rst_lower.extend_range.K2_no_grid (hc : Paper.Statements.sec_prelim_grid.minor_card) :
    Paper.Statements.prop_rst_lower.extend_range.K2_no_grid := by
  intro k hk hm
  have := hc _ _ _ _ hm
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  nlinarith

theorem prop_rst_lower.extend_range.arith : Paper.Statements.prop_rst_lower.extend_range.arith := by
  intro c' k k₀ hc hk hkk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk' : (k : ℝ) < k₀ := by exact_mod_cast hkk
  have hlog : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog' : Real.log k < Real.log k₀ := Real.log_lt_log (by linarith) hkk'
  have hsq : (k : ℝ) ^ 2 < (k₀ : ℝ) ^ 2 := by nlinarith
  apply mul_lt_mul_of_pos_left _ hc
  calc (k : ℝ) ^ 2 * Real.log k < (k₀ : ℝ) ^ 2 * Real.log k := by nlinarith
    _ < (k₀ : ℝ) ^ 2 * Real.log k₀ := by nlinarith

theorem prop_rst_lower.exists_small_const : Paper.Statements.prop_rst_lower.exists_small_const := by
  intro c k₀ hc hk₀
  have hk : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hlog : 0 < Real.log k₀ := Real.log_pos (by linarith)
  have hX : 0 < (k₀ : ℝ) ^ 2 * Real.log k₀ := by positivity
  refine ⟨min c (1 / ((k₀ : ℝ) ^ 2 * Real.log k₀)), lt_min hc (by positivity), min_le_left _ _, ?_⟩
  calc min c (1 / ((k₀ : ℝ) ^ 2 * Real.log k₀)) * ((k₀ : ℝ) ^ 2 * Real.log k₀)
      ≤ (1 / ((k₀ : ℝ) ^ 2 * Real.log k₀)) * ((k₀ : ℝ) ^ 2 * Real.log k₀) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hX.le
    _ = 1 := by field_simp

theorem prop_rst_lower.extend_range (ha : Paper.Statements.prop_rst_lower.extend_range.arith)
    (htw : Paper.Statements.prop_rst_lower.extend_range.K2_tw)
    (hng : Paper.Statements.prop_rst_lower.extend_range.K2_no_grid) :
    Paper.Statements.prop_rst_lower.extend_range := by
  intro c k₀ hc hk₀ h c' hc' hcc hc'k k hk
  by_cases hkk : k₀ ≤ k
  · obtain ⟨W, i1, i2, U, hU, hno⟩ := h k hkk
    refine ⟨W, i1, i2, U, le_trans ?_ hU, hno⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have : 0 ≤ (k : ℝ) ^ 2 * Real.log k := by
      have := Real.log_nonneg hk1
      positivity
    exact mul_le_mul_of_nonneg_right hcc this
  · push Not at hkk
    refine ⟨Fin 2, inferInstance, inferInstance, ⊤, ?_, hng k hk⟩
    rw [htw]
    have := ha c' k k₀ hc' hk hkk
    push_cast
    linarith

theorem prop_rst_lower.simplify_tw : Paper.Statements.prop_rst_lower.simplify_tw := by
  intro W _ _ E _ ends
  unfold tw RST94.tw
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  have key : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
      IsTreeDecomp (RST94.simplification ends) T bag ↔ RST94.IsTreeDecomp ends T bag := by
    intro n T bag
    constructor
    · rintro ⟨hT, hcov, hedge, h3⟩
      refine ⟨hT, hcov, fun e => ?_, h3⟩
      have : ∀ z : Sym2 W, (∃ e, ends e = z) → ∃ t, ∀ v ∈ z, v ∈ bag t := by
        intro z
        induction z using Sym2.ind with
        | h u v =>
          rintro ⟨e, he⟩
          by_cases huv : u = v
          · subst huv
            obtain ⟨t, ht⟩ := hcov u
            exact ⟨t, fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> exact ht⟩
          · have hadj : (RST94.simplification ends).Adj u v := by
              rw [RST94.simplification, SimpleGraph.fromRel_adj]
              exact ⟨huv, Or.inl ⟨e, he⟩⟩
            obtain ⟨t, hu, hv⟩ := hedge u v hadj
            exact ⟨t, fun x hx => by rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> assumption⟩
      exact this (ends e) ⟨e, rfl⟩
    · rintro ⟨hT, hcov, hedge, h3⟩
      refine ⟨hT, hcov, fun u v hadj => ?_, h3⟩
      rw [RST94.simplification, SimpleGraph.fromRel_adj] at hadj
      obtain ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩ := hadj
      · obtain ⟨t, ht⟩ := hedge e
        exact ⟨t, ht u (by rw [he]; exact Sym2.mem_mk_left u v),
          ht v (by rw [he]; exact Sym2.mem_mk_right u v)⟩
      · obtain ⟨t, ht⟩ := hedge e
        exact ⟨t, ht u (by rw [he]; exact Sym2.mem_mk_right v u),
          ht v (by rw [he]; exact Sym2.mem_mk_left v u)⟩
  constructor
  · rintro ⟨n, T, bag, h, hk⟩; exact ⟨n, T, bag, (key n T bag).1 h, hk⟩
  · rintro ⟨n, T, bag, h, hk⟩; exact ⟨n, T, bag, (key n T bag).2 h, hk⟩

theorem prop_dtw_bidirected.empty : Paper.Statements.prop_dtw_bidirected.empty := by
  intro W _ _ hW U
  have h1 : dtw (bidirected U) = -1 := by
    have : (bidirected U).verts = ∅ := by
      simp only [bidirected]; exact Finset.univ_eq_empty
    simp [dtw, this]
  rw [h1]
  set S := {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
    IsTreeDecomp U T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k} with hS
  have hm : (-1 : ℤ) ∈ S := ⟨1, ⊥, fun _ => Finset.univ, isTreeDecomp_single _, fun _ => by simp⟩
  have hlow : ∀ k ∈ S, (-1 : ℤ) ≤ k := by
    rintro k ⟨n, T, bag, hT, hk⟩
    obtain ⟨t⟩ := IsTreeDecomp.nonempty hT
    have := hk t
    omega
  show -1 = sInf S
  exact le_antisymm (le_csInf ⟨-1, hm⟩ hlow) (csInf_le ⟨-1, hlow⟩ hm)

theorem prop_dtw_bidirected (hJ : Paper.Cited.Johnson2001_2_1)
    (hj : Paper.Statements.prop_dtw_bidirected.jrst_dtw)
    (he : Paper.Statements.prop_dtw_bidirected.empty) : Paper.Statements.prop_dtw_bidirected := by
  intro W _ _ U
  rcases isEmpty_or_nonempty W with hW | hW
  · exact he W hW U
  · have h1 := hJ W hW U
    have hne : (bidirected U).verts.Nonempty := by
      obtain ⟨x⟩ := hW
      exact ⟨x, by simp [bidirected]⟩
    have h2 := hj W (bidirected U) hne
    exact jrst_isTreeWidth_unique h2 h1

theorem prop_grid_lower_bound.step_sub : Paper.Statements.prop_grid_lower_bound.step_sub := by
  intro W _ _ U F hF a b hab
  rw [underlying_adj] at hab
  obtain ⟨-, h | h⟩ := hab
  · have := hF.2 h
    simp only [bidirected, Finset.mem_filter] at this
    exact this.2
  · have := hF.2 h
    simp only [bidirected, Finset.mem_filter] at this
    exact this.2.symm

theorem prop_grid_lower_bound.step_grid_in_Gk : Paper.Statements.prop_grid_lower_bound.step_grid_in_Gk := by
  intro k hk
  have hmem : ∀ x : Fin k × Fin k, ((x.1.val + 1, x.2.val + 1) : ℕ × ℕ) ∈ (cylGrid k).verts := by
    intro x
    simp only [cylGrid, Finset.mem_product, Finset.mem_Icc]
    have := x.1.2; have := x.2.2
    omega
  refine ⟨fun x => ⟨_, hmem x⟩, fun x => rfl, fun x y hxy => ?_⟩
  rw [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hxy
  rw [underlying_adj]
  have hx1 := x.1.2; have hx2 := x.2.2; have hy1 := y.1.2; have hy2 := y.2.2
  refine ⟨?_, ?_⟩
  · intro h
    have h' := congrArg Subtype.val h
    simp only [Prod.mk.injEq] at h'
    rcases hxy with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
    · omega
    · omega
    · have := congrArg Fin.val h2; omega
    · have := congrArg Fin.val h2; omega
  · simp only
    rcases hxy with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
    · -- vertical step down, same column
      rw [h2]
      rcases Nat.mod_two_eq_zero_or_one (y.2.val + 1) with hev | hodd
      · right
        have := up_arc (k := k) (i := x.1.val + 1) (j := y.2.val + 1) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ hev
        rw [show x.1.val + 1 + 1 = y.1.val + 1 by omega] at this
        exact this
      · left
        have := down_arc (k := k) (i := x.1.val + 1) (j := y.2.val + 1) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ hodd
        rw [show x.1.val + 1 + 1 = y.1.val + 1 by omega] at this
        exact this
    · rw [h2]
      rcases Nat.mod_two_eq_zero_or_one (y.2.val + 1) with hev | hodd
      · left
        have := up_arc (k := k) (i := y.1.val + 1) (j := y.2.val + 1) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ hev
        rw [show y.1.val + 1 + 1 = x.1.val + 1 by omega] at this
        exact this
      · right
        have := down_arc (k := k) (i := y.1.val + 1) (j := y.2.val + 1) ⟨by omega, by omega⟩
          ⟨by omega, by omega⟩ hodd
        rw [show y.1.val + 1 + 1 = x.1.val + 1 by omega] at this
        exact this
    · rw [h2]
      left
      have := cyc_arc (k := k) (i := y.1.val + 1) (j := x.2.val + 1) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
      rw [show x.2.val + 1 + 1 = y.2.val + 1 by omega] at this
      exact this
    · rw [h2]
      right
      have := cyc_arc (k := k) (i := y.1.val + 1) (j := y.2.val + 1) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩
      rw [show y.2.val + 1 + 1 = x.2.val + 1 by omega] at this
      exact this

theorem prop_rst_lower.simplify_minor : Paper.Statements.prop_rst_lower.simplify_minor := by
  classical
  intro W _ _ E _ ends g hg ⟨branch, hne, hd, hc, ha⟩
  -- the branch set of a vertex
  have huniq : ∀ w x x', w ∈ branch x → w ∈ branch x' → x = x' := by
    intro w x x' h h'
    by_contra hxx
    exact Set.disjoint_left.1 (hd x x' hxx) h h'
  let π : W → Fin g × Fin g := fun w =>
    if h : ∃ x, w ∈ branch x then Classical.choose h else (⟨0, hg⟩, ⟨0, hg⟩)
  have hπ : ∀ w x, w ∈ branch x → π w = x := by
    intro w x hw
    have h : ∃ x, w ∈ branch x := ⟨x, hw⟩
    simp only [π, dite_eq_left h]
    exact huniq w _ x (Classical.choose_spec h) hw
  -- an edge of the multigraph for each edge of the grid
  have hz : ∀ z ∈ (gridGraph g).edgeSet, ∃ e, ∃ a b u v, z = s(a, b) ∧ a ≠ b ∧ u ∈ branch a ∧
      v ∈ branch b ∧ ends e = s(u, v) := by
    intro z
    induction z using Sym2.ind with
    | h a b =>
      intro hab
      rw [SimpleGraph.mem_edgeSet] at hab
      obtain ⟨u, hu, v, hv, huv⟩ := ha a b hab
      rw [RST94.simplification, SimpleGraph.fromRel_adj] at huv
      obtain ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩ := huv
      · exact ⟨e, a, b, u, v, rfl, hab.ne, hu, hv, he⟩
      · exact ⟨e, a, b, u, v, rfl, hab.ne, hu, hv, by rw [he, Sym2.eq_swap]⟩
  let ch : (gridGraph g).edgeSet → E := fun z => Classical.choose (hz z.1 z.2)
  have hch : ∀ z : (gridGraph g).edgeSet, ∃ a b u v, z.1 = s(a, b) ∧ a ≠ b ∧ u ∈ branch a ∧
      v ∈ branch b ∧ ends (ch z) = s(u, v) := fun z => Classical.choose_spec (hz z.1 z.2)
  have hchmap : ∀ z : (gridGraph g).edgeSet, Sym2.map π (ends (ch z)) = z.1 := by
    intro z
    obtain ⟨a, b, u, v, hz1, -, hu, hv, he⟩ := hch z
    rw [he, Sym2.map_mk, hπ u a hu, hπ v b hv, hz1]
  let F : Set E := {e | ∃ x, ∀ v ∈ ends e, v ∈ branch x}
  have hchF : ∀ z, ch z ∉ F := by
    intro z ⟨x, hx⟩
    obtain ⟨a, b, u, v, -, hab, hu, hv, he⟩ := hch z
    have h1 := huniq u x a (hx u (by rw [he]; exact Sym2.mem_mk_left u v)) hu
    have h2 := huniq v x b (hx v (by rw [he]; exact Sym2.mem_mk_right u v)) hv
    exact hab (h1.symm.trans h2)
  refine ⟨⋃ x, branch x, F ∪ Set.range ch, F, π, Set.subset_union_left, ?_, ?_, ?_, ?_, ?_⟩
  · rintro e (⟨x, hx⟩ | ⟨z, rfl⟩) v hv
    · exact Set.mem_iUnion.2 ⟨x, hx v hv⟩
    · obtain ⟨a, b, u, w, -, -, hu, hw, he⟩ := hch z
      rw [he, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Set.mem_iUnion.2 ⟨a, hu⟩
      · exact Set.mem_iUnion.2 ⟨b, hw⟩
  · intro x _
    obtain ⟨u, hu⟩ := hne x
    exact ⟨u, Set.mem_iUnion.2 ⟨x, hu⟩, hπ u x hu⟩
  · rintro e ⟨x, hx⟩ u hu v hv
    rw [hπ u x (hx u hu), hπ v x (hx v hv)]
  · intro u hu v hv huv
    obtain ⟨a, ha'⟩ := Set.mem_iUnion.1 hu
    obtain ⟨b, hb'⟩ := Set.mem_iUnion.1 hv
    rw [hπ u a ha', hπ v b hb'] at huv
    subst huv
    have hr := (hc a).preconnected ⟨u, ha'⟩ ⟨v, hb'⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have := Relation.ReflTransGen.lift (p := fun x y => ∃ e ∈ F, ends e = s(x, y))
      (fun x : branch a => x.1) (fun x y hxy => ?_) _ _ hr
    · exact this
    · simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at hxy
      rw [RST94.simplification, SimpleGraph.fromRel_adj] at hxy
      obtain ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩ := hxy
      · refine ⟨e, ⟨a, fun w hw => ?_⟩, he⟩
        rw [he, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact x.2
        · exact y.2
      · refine ⟨e, ⟨a, fun w hw => ?_⟩, by rw [he, Sym2.eq_swap]⟩
        rw [he, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact y.2
        · exact x.2
  · have hdiff : (F ∪ Set.range ch) \ F = Set.range ch := by
      ext e
      constructor
      · rintro ⟨he | he, hF⟩
        · exact absurd he hF
        · exact he
      · rintro ⟨z, rfl⟩
        exact ⟨Or.inr ⟨z, rfl⟩, hchF z⟩
    rw [hdiff]
    refine ⟨?_, ?_, ?_⟩
    · rintro e ⟨z, rfl⟩
      show Sym2.map π (ends (ch z)) ∈ _
      rw [hchmap z]; exact z.2
    · rintro e ⟨z, rfl⟩ e' ⟨z', rfl⟩ h
      simp only at h
      rw [hchmap z, hchmap z'] at h
      rw [Subtype.ext h]
    · intro z hz'
      exact ⟨ch ⟨z, hz'⟩, ⟨⟨z, hz'⟩, rfl⟩, hchmap ⟨z, hz'⟩⟩

theorem prop_rst_lower (hR : Paper.Cited.RST94_sec_1)
    (htw : Paper.Statements.prop_rst_lower.simplify_tw)
    (hmin : Paper.Statements.prop_rst_lower.simplify_minor)
    (hext : Paper.Statements.prop_rst_lower.extend_range)
    (hsmall : Paper.Statements.prop_rst_lower.exists_small_const) :
    Paper.Statements.prop_rst_lower := by
  obtain ⟨c, hc, g₀, hg₀⟩ := hR
  have hbig : ∀ k : ℕ, max g₀ 2 ≤ k → HasRSTGraph c k := by
    intro k hk
    obtain ⟨W, i1, i2, E, i3, ends, htwk, hno⟩ := hg₀ k (le_trans (le_max_left _ _) hk)
      (by have := le_max_right g₀ 2; omega)
    refine ⟨W, i1, i2, RST94.simplification ends, ?_, ?_⟩
    · rw [htw W E ends]; exact htwk
    · intro hm
      exact hno (hmin W E ends k (by have := le_max_right g₀ 2; omega) hm)
  obtain ⟨c', hc', hcc, hc'k⟩ := hsmall c (max g₀ 2) hc (le_max_right _ _)
  exact ⟨c', hc', hext c (max g₀ 2) hc (le_max_right _ _) hbig c' hc' hcc hc'k⟩

theorem prop_grid_lower_bound.step_contract : Paper.Statements.prop_grid_lower_bound.step_contract := by
  classical
  intro X _ F u v h _
  have hu : u ∈ F.verts := (F.arcs_sub _ h).1
  have hv : v ∈ F.verts := (F.arcs_sub _ h).2
  have huv : u ≠ v := F.loopless _ h
  refine ⟨?_, fun a b => ?_⟩
  swap
  · -- the underlying graph of the contraction is the edge contraction of `uv`
    have hmu : mergeInto u v u = u := by simp [mergeInto]
    have hmv : mergeInto u v v = u := by simp [mergeInto]
    -- an arc of `F` other than `uv` whose image is `(a, b)` gives the arc `(a, b)` of the contraction
    have harc : ∀ e ∈ F.arcs, mergeInto u v e.1 = a.1 → mergeInto u v e.2 = b.1 → a ≠ b →
        (a.1, b.1) ∈ (contract F u v h).arcs := by
      intro e he h1 h2 hab
      have hne : e ≠ (u, v) := by
        rintro rfl
        exact hab (Subtype.ext (h1.symm.trans (hmu.trans (hmv.symm.trans h2))))
      simp only [contract, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨e, Finset.mem_erase.2 ⟨hne, he⟩, by rw [h1, h2]⟩,
        fun h' => hab (Subtype.ext h')⟩
    rw [underlying_adj]
    constructor
    · rintro ⟨hab, hab' | hab'⟩
      · simp only [contract, Finset.mem_filter, Finset.mem_image] at hab'
        obtain ⟨⟨e, he, he'⟩, -⟩ := hab'
        have heF := Finset.mem_of_mem_erase he
        simp only [Prod.mk.injEq] at he'
        exact ⟨hab, ⟨e.1, (F.arcs_sub e heF).1⟩, ⟨e.2, (F.arcs_sub e heF).2⟩, he'.1, he'.2,
          underlying_adj_of_arc heF⟩
      · simp only [contract, Finset.mem_filter, Finset.mem_image] at hab'
        obtain ⟨⟨e, he, he'⟩, -⟩ := hab'
        have heF := Finset.mem_of_mem_erase he
        simp only [Prod.mk.injEq] at he'
        exact ⟨hab, ⟨e.2, (F.arcs_sub e heF).2⟩, ⟨e.1, (F.arcs_sub e heF).1⟩, he'.2, he'.1,
          (underlying_adj_of_arc heF).symm⟩
    · rintro ⟨hab, a', b', ha', hb', hadj⟩
      rw [underlying_adj] at hadj
      obtain ⟨-, he | he⟩ := hadj
      · exact ⟨hab, Or.inl (harc (a'.1, b'.1) he ha' hb' hab)⟩
      · refine ⟨hab, Or.inr ?_⟩
        have hba : b ≠ a := fun h' => hab h'.symm
        -- the same argument with the roles of `a` and `b` exchanged
        have hne : (b'.1, a'.1) ≠ (u, v) := by
          intro h'
          simp only [Prod.mk.injEq] at h'
          apply hab
          apply Subtype.ext
          rw [← ha', ← hb', h'.1, h'.2, hmu, hmv]
        simp only [contract, Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨(b'.1, a'.1), Finset.mem_erase.2 ⟨hne, he⟩, by rw [hb', ha']⟩,
          fun h' => hba (Subtype.ext h')⟩
  let branch : (contract F u v h).verts → Set F.verts :=
    fun x => {y | y.1 = x.1 ∨ (x.1 = u ∧ y.1 = v)}
  have hxF : ∀ x : (contract F u v h).verts, x.1 ∈ F.verts := fun x =>
    Finset.mem_of_mem_erase x.2
  have hxv : ∀ x : (contract F u v h).verts, x.1 ≠ v := fun x => Finset.ne_of_mem_erase x.2
  -- every vertex of `F` lies in the branch set of its image
  have hmerge : ∀ a (ha : a ∈ F.verts) (x : (contract F u v h).verts), mergeInto u v a = x.1 →
      (⟨a, ha⟩ : F.verts) ∈ branch x := by
    intro a ha x hax
    unfold mergeInto at hax
    split_ifs at hax with hav
    · exact Or.inr ⟨hax.symm, hav⟩
    · exact Or.inl hax
  refine ⟨branch, fun x => ⟨⟨x.1, hxF x⟩, Or.inl rfl⟩, fun x x' hxx' => ?_, fun x => ?_,
    fun x y hxy => ?_⟩
  · rw [Set.disjoint_left]
    rintro y (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact hxx' (Subtype.ext (h1.symm.trans h2))
    · exact hxv x (h1 ▸ h2')
    · exact hxv x' (h2 ▸ h1')
    · exact hxx' (Subtype.ext (h1.trans h2.symm))
  · by_cases hxu : x.1 = u
    · have hset : branch x = {⟨u, hu⟩, ⟨v, hv⟩} := by
        ext y
        simp only [branch, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hxu, true_and]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl (Subtype.ext h1)
          · exact Or.inr (Subtype.ext h1)
        · rintro (h1 | h1)
          · exact Or.inl (congrArg Subtype.val h1)
          · exact Or.inr (congrArg Subtype.val h1)
      rw [hset]
      exact SimpleGraph.induce_pair_connected_of_adj (underlying_adj_of_arc h)
    · have hsub : Subsingleton (branch x) := by
        constructor
        rintro ⟨a, ha | ⟨ha, -⟩⟩ ⟨b, hb | ⟨hb, -⟩⟩
        · exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
        all_goals exact absurd (by assumption) hxu
      have : Nonempty (branch x) := ⟨⟨⟨x.1, hxF x⟩, Or.inl rfl⟩⟩
      exact SimpleGraph.Connected.of_subsingleton
  · rw [underlying_adj] at hxy
    obtain ⟨hne, hxy | hxy⟩ := hxy
    · simp only [contract, Finset.mem_filter, Finset.mem_image] at hxy
      obtain ⟨⟨e, he, he'⟩, -⟩ := hxy
      have heF := Finset.mem_of_mem_erase he
      have h1 := (F.arcs_sub e heF).1
      have h2 := (F.arcs_sub e heF).2
      simp only [Prod.mk.injEq] at he'
      exact ⟨⟨e.1, h1⟩, hmerge e.1 h1 x he'.1, ⟨e.2, h2⟩, hmerge e.2 h2 y he'.2,
        underlying_adj_of_arc heF⟩
    · simp only [contract, Finset.mem_filter, Finset.mem_image] at hxy
      obtain ⟨⟨e, he, he'⟩, -⟩ := hxy
      have heF := Finset.mem_of_mem_erase he
      have h1 := (F.arcs_sub e heF).1
      have h2 := (F.arcs_sub e heF).2
      simp only [Prod.mk.injEq] at he'
      refine ⟨⟨e.2, h2⟩, hmerge e.2 h2 x he'.2, ⟨e.1, h1⟩, hmerge e.1 h1 y he'.1, ?_⟩
      exact (underlying_adj_of_arc heF).symm

theorem prop_grid_lower_bound.step_iso (hs : Paper.Statements.sec_prelim_grid.subgraph_is_minor) :
    Paper.Statements.prop_grid_lower_bound.step_iso := by
  intro X Y _ _ G M ⟨f, hbij, harc⟩
  let φ : M.verts → G.verts := fun y =>
    ⟨Classical.choose (hbij.surjOn y.2), (Classical.choose_spec (hbij.surjOn y.2)).1⟩
  have hφ : ∀ y, f (φ y).1 = y.1 := fun y => (Classical.choose_spec (hbij.surjOn y.2)).2
  refine hs _ _ (underlying M) (underlying G) φ ?_ ?_
  · intro a b hab
    apply Subtype.ext
    rw [← hφ a, ← hφ b, hab]
  · intro a b hab
    rw [underlying_adj] at hab ⊢
    obtain ⟨hne, h⟩ := hab
    refine ⟨fun h' => hne (Subtype.ext (by rw [← hφ a, ← hφ b, h'])), ?_⟩
    rcases h with h | h
    · left
      rw [harc _ (φ a).2 _ (φ b).2, hφ a, hφ b]; exact h
    · right
      rw [harc _ (φ b).2 _ (φ a).2, hφ a, hφ b]; exact h

theorem prop_grid_lower_bound.step_underlying_minor
    (hsub : Paper.Statements.prop_grid_lower_bound.step_sub)
    (hcon : Paper.Statements.prop_grid_lower_bound.step_contract)
    (hiso : Paper.Statements.prop_grid_lower_bound.step_iso)
    (hs : Paper.Statements.sec_prelim_grid.subgraph_is_minor)
    (ht : Paper.Statements.sec_prelim_grid.minor_trans) :
    Paper.Statements.prop_grid_lower_bound.step_underlying_minor := by
  intro W _ _ U Y _ M ⟨F, G, hF, hFG, hGM⟩
  -- the underlying graph of `F` is a minor of `U`
  have h1 : IsMinor (underlying F) U :=
    hs _ _ (underlying F) U (fun a => a.1) (fun a b hab => Subtype.ext hab)
      (fun a b hab => hsub W U F hF a b hab)
  -- butterfly contractions give minors of the underlying graphs
  have h2 : ∀ F' G' : Digraph W, ButterflyContracts F' G' → IsMinor (underlying G') (underlying F') := by
    intro F' G' hc
    induction hc with
    | refl F'' =>
      exact hs _ _ (underlying F'') (underlying F'') id (fun _ _ h => h) (fun _ _ h => h)
    | step F'' G'' u v h hcu _ ih =>
      exact ht _ _ _ (underlying G'') (underlying (contract F'' u v h)) (underlying F'') ih
        (hcon W F'' u v h hcu).1
  exact ht _ _ _ (underlying M) (underlying F) U
    (ht _ _ _ (underlying M) (underlying G) (underlying F) (hiso W Y G M hGM) (h2 F G hFG)) h1

theorem prop_grid_lower_bound.step_not_minor
    (hum : Paper.Statements.prop_grid_lower_bound.step_underlying_minor)
    (hgk : Paper.Statements.prop_grid_lower_bound.step_grid_in_Gk)
    (hs : Paper.Statements.sec_prelim_grid.subgraph_is_minor)
    (ht : Paper.Statements.sec_prelim_grid.minor_trans) :
    Paper.Statements.prop_grid_lower_bound.step_not_minor := by
  intro k hk W _ _ U hU hbm
  have h1 := hum W U (ℕ × ℕ) (cylGrid k) hbm
  obtain ⟨g, hg, hadj⟩ := hgk k hk
  have hinj : Function.Injective g := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    rw [hg x, hg y] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h2 := hs _ _ (gridGraph k) (underlying (cylGrid k)) g hinj hadj
  exact hU (ht _ _ _ (gridGraph k) (underlying (cylGrid k)) U h2 h1)

theorem prop_grid_lower_bound (hrst : Paper.Statements.prop_rst_lower)
    (hdtw : Paper.Statements.prop_dtw_bidirected)
    (hnm : Paper.Statements.prop_grid_lower_bound.step_not_minor) :
    Paper.Statements.prop_grid_lower_bound := by
  intro f hf
  obtain ⟨c, hc, hk⟩ := hrst
  refine ⟨c, hc, fun k hk2 => ?_⟩
  obtain ⟨W, i1, i2, U, htw, hno⟩ := hk k hk2
  have hnot := hnm k hk2 W U hno
  have hlt : ¬ f k ≤ (dtw (bidirected U) : ℝ) := fun h => hnot (hf k hk2 W (bidirected U) h)
  rw [hdtw W U] at hlt
  push Not at hlt
  linarith

end Paper.Proofs
