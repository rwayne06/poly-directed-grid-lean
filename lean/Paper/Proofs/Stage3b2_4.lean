import Paper.Statements.Stage3b
import Paper.Statements.Stage3a
import Paper.Statements.PrelimGrid
import Paper.Lib.Stage3b2
import Mathlib.Tactic.IntervalCases

/-!
# Proofs of Section 13, second part (4): `lem:close-grid`

One theorem `Paper.Proofs.X` for each claim `Paper.Statements.X` of `lem:close-grid` and its proof
(lines 9774-9868), whose hypotheses are the claims that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b2


theorem lem_close_grid (hpair : Paper.Statements.lem_close_grid.step_pairing)
    (hcc : Paper.Statements.lem_close_grid.step_contract_common)
    (hre : Paper.Statements.lem_close_grid.step_contract_row_ends)
    (hsup : Paper.Statements.lem_close_grid.step_suppress)
    (hmon : Paper.Statements.lem_close_grid.step_monotone_returns)
    (hgk : Paper.Statements.lem_close_grid.step_gk_minor)
    (htrans : Paper.Statements.par_butterfly_compose.trans) : Paper.Statements.lem_close_grid := by
  intro k hk K hK V _ F U Z R hin
  obtain ⟨π, hπ, hπR⟩ := hpair k hk K hK V F U Z R hin
  obtain ⟨U₁, Z₁, R₁, hin₁, hcf₁, hπ₁, hm₁⟩ := hcc k hk K hK V F U Z R π hin hπR
  obtain ⟨U₂, Z₂, R₂, hin₂, hcf₂, hπ₂, hm₂⟩ := hre k hk K hK V U₁ Z₁ R₁ π hin₁ hcf₁ hπ₁
  obtain ⟨G₃, hG₃, hiso₃⟩ := hsup k hk K hK V U₂ Z₂ R₂ π hin₂ hcf₂ hπ₂
  have hm₃ : IsButterflyMinor (ordGrid K (4 * k ^ 2) π) (retUnion K U₂ Z₂ R₂) :=
    ⟨retUnion K U₂ Z₂ R₂, G₃, Paper.Lib.isSubgraph_refl _, hG₃, hiso₃⟩
  obtain ⟨x, x', incr, hmr⟩ := hmon k hk K hK π hπ
  have hm₄ := hgk k hk K hK π x x' incr hmr
  have h1 := htrans V (ℕ × ℕ) (ℕ × ℕ) (retUnion K U₂ Z₂ R₂) (ordGrid K (4 * k ^ 2) π) (cylGrid k)
    hm₃ hm₄
  have h2 := htrans V V (ℕ × ℕ) (retUnion K U₁ Z₁ R₁) (retUnion K U₂ Z₂ R₂) (cylGrid k) hm₂ h1
  exact htrans V V (ℕ × ℕ) (retUnion K U Z R) (retUnion K U₁ Z₁ R₁) (cylGrid k) hm₁ h2

theorem fig_s3_staircase : Paper.Statements.fig_s3_staircase := by
  intro x' i hi
  interval_cases i <;>
    simp +contextual [stairJumps, stairRows, cgC, cgY, cgP, cgV, List.range_succ, List.range'_succ] <;>
    omega

theorem fig_s3_cycles : Paper.Statements.fig_s3_cycles := by
  intro x'
  simp [stairJumps, stairRows, cgC, cgY, cgP, cgV, List.range_succ, List.range'_succ]

/-- Line 9851: "The paths `P_j` use only rows with indices `q < r ≤ K - q`, so they also avoid all endpoints of
the return arcs." Hypothesis: `lem_close_grid.step_params` (lines 9814-9816, "All rows and columns that we
use below exist, since `c_k = q + k² + k ≤ K - q`": the rows of the paths `P_j` lie between `c_0 + 1 = q + 1`
and `c_k ≤ K - q`); the return arcs go from rows `> K - q` at column `K` to rows `≤ q` at column `1`. This
claim is a hypothesis of no other proof: the subdivision of line 9865 (`step_subdivision`) is derived from
the displayed intersections with the cycles, which already account for the return arcs of the cycles (see
the docstring of `Paper.Proofs.lem_close_grid.step_subdivision`). -/
theorem lem_close_grid.step_P_avoid_returns (hpar : Paper.Statements.lem_close_grid.step_params) :
    Paper.Statements.lem_close_grid.step_P_avoid_returns := by
  intro k hk K hK j hj v hv
  obtain ⟨-, hck, -, -⟩ := hpar k hk K hK
  simp only [cgC] at hck
  simp only [Finset.mem_Icc] at hj
  have hrow : 4 * k ^ 2 < v.1 ∧ v.1 + 4 * k ^ 2 ≤ K := by
    unfold cgP at hv
    split_ifs at hv with hodd
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range'_1] at hr
      simp only [cgC] at hr ⊢
      have hj2 : j / 2 + 1 ≤ k := by omega
      have := Nat.mul_le_mul_right (k + 1) hj2
      have e : (j / 2 + 1) * (k + 1) = j / 2 * (k + 1) + (k + 1) := by ring
      constructor <;> omega
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hv
      simp only [cgC]
      have hj2 : 1 ≤ j / 2 := by omega
      have hj3 : j / 2 ≤ k := by omega
      have := Nat.mul_le_mul_right (k + 1) hj3
      have := Nat.mul_le_mul_right (k + 1) hj2
      constructor <;> omega
  refine ⟨hrow.1, hrow.2, ?_, ?_⟩
  · intro x' hx' heq
    simp only [retRows, Finset.mem_filter, Finset.mem_Icc] at hx'
    rw [heq] at hrow; simp at hrow; omega
  · intro x hx heq
    simp only [Finset.mem_Icc] at hx
    rw [heq] at hrow; simp at hrow; omega

theorem lem_close_grid.step_staircases (hpar : Paper.Statements.lem_close_grid.step_params) :
    Paper.Statements.lem_close_grid.step_staircases := by
  intro k hk K hK π x x' incr hmr s hs
  obtain ⟨hck1, hck, hy1, hy⟩ := hpar k hk K hK
  obtain ⟨-, -, h2q, hxs, -⟩ := hmr
  obtain ⟨hx1, hxq, hx'1, hx'K⟩ := hxs s hs
  simp only [Finset.mem_Icc] at hs
  simp only [cgC] at hck1 hck
  simp only [cgY] at hy1
  refine ⟨hx1, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stairRows
    split_ifs with hsk
    · rw [← List.cons_append, List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro a ha; obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; simp only [cgC]; nlinarith
        · rw [List.pairwise_map]
          refine List.Pairwise.imp ?_ List.pairwise_lt_range
          intro a b hab; simp only [cgC]; nlinarith
      · intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        rcases List.mem_cons.1 ha with rfl | ha
        · omega
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
          rw [List.mem_range] at hi
          simp only [cgC]
          have := Nat.mul_le_mul_right (k + 1) (show i + 1 ≤ k by omega)
          nlinarith
    · simp; omega
  · intro t ht
    unfold stairRows at ht
    split_ifs at ht with hsk
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
        rw [List.mem_range] at hi
        simp only [cgC]
        have := Nat.mul_le_mul_right (k + 1) (show i + 1 ≤ k by omega)
        nlinarith
      · simp at ht; omega
    · simp at ht; omega
  · unfold stairJumps
    split_ifs with hsk
    · rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro a ha; obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; simp only [cgY]; omega
      · rw [List.pairwise_map]
        refine List.Pairwise.imp ?_ List.pairwise_lt_range
        intro a b hab; simp only [cgY]
        have := Nat.mul_le_mul_right (k + 1) (show a + 1 ≤ b by omega)
        have e : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
        omega
    · simp
  · intro j hj
    unfold stairJumps at hj
    split_ifs at hj with hsk
    · rcases List.mem_cons.1 hj with rfl | hj
      · constructor <;> omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
        rw [List.mem_range] at hi
        simp only [cgY]
        have := Nat.mul_le_mul_right (k + 1) (show i ≤ k - 1 by omega)
        constructor <;> omega
    · simp at hj; subst hj; constructor <;> omega
  · unfold stairRows stairJumps
    split_ifs <;> simp



theorem lem_close_grid.step_arc_contractible :
    Paper.Statements.lem_close_grid.step_arc_contractible := by
  intro k hk K hK V _ F U Z R hin x hx y hy u v huv
  obtain ⟨hgrid, hR, hRc, hRint⟩ := hin
  obtain ⟨hK1, ⟨hUp, hUd, hZp, hZd⟩, -, -, -⟩ := hgrid
  have huv' := Finset.mem_inter.1 huv
  have huvU : (u, v) ∈ listArcs (U x) := (mem_listGraph_arcs.1 huv'.1).1
  have huvZ : (u, v) ∈ listArcs (Z y) := (mem_listGraph_arcs.1 huv'.2).1
  have hUn : (U x).Nodup := (hUp x hx).2
  have hZn : (Z y).Nodup := (hZp y hy).2
  have huU := fst_mem_of_listArcs huvU
  have hvU := snd_mem_of_listArcs huvU
  have hxK : ∀ x' ∈ retRows K (4 * k ^ 2), x' ∈ Finset.Icc 1 K := fun x' hx' =>
    (Finset.mem_filter.1 hx').1
  have hqK : ∀ x' ∈ Finset.Icc 1 (4 * k ^ 2), x' ∈ Finset.Icc 1 K := fun x' hx' => by
    simp only [Finset.mem_Icc] at hx' ⊢; constructor <;> nlinarith
  have hrow_eq : ∀ x' ∈ Finset.Icc 1 K, ∀ w, w ∈ U x' → w ∈ U x → x' = x := by
    intro x' hx' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hUd x' hx' x hx hne) (List.mem_toFinset.2 h1)
      (List.mem_toFinset.2 h2)
  have hcol_eq : ∀ y' ∈ Finset.Icc 1 K, ∀ w, w ∈ Z y' → w ∈ Z y → y' = y := by
    intro y' hy' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hZd y' hy' y hy hne) (List.mem_toFinset.2 h1)
      (List.mem_toFinset.2 h2)
  have hgridv : ∀ w, w ∈ U x → w ∈ (gridUnion K U Z).verts := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hw⟩)
  have hout : ∀ e ∈ (retUnion K U Z R).arcs, e.1 = u → e = (u, v) := by
    rintro ⟨e1, e2⟩ he heu
    simp only at heu; subst heu
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 he with he | he
      · obtain ⟨x', hx', he⟩ := Finset.mem_biUnion.1 he
        have he' := (mem_listGraph_arcs.1 he).1
        have := hrow_eq x' hx' e1 (fst_mem_of_listArcs he') huU
        subst this
        rw [listArcs_fst_unique hUn he' huvU]
      · obtain ⟨y', hy', he⟩ := Finset.mem_biUnion.1 he
        have he' := (mem_listGraph_arcs.1 he).1
        have := hcol_eq y' hy' e1 (fst_mem_of_listArcs he') (fst_mem_of_listArcs huvZ)
        subst this
        rw [listArcs_fst_unique hZn he' huvZ]
    · obtain ⟨Q, hQ, he⟩ := Finset.mem_biUnion.1 he
      have he' := (mem_listGraph_arcs.1 he).1
      have hQn : Q.Nodup := (hR.1.1 Q hQ).2
      rcases (Paper.Lib.internallyDisjoint_iff hQn).1 (hRint Q hQ) e1 (fst_mem_of_listArcs he')
        (hgridv e1 huU) with hst | hen
      · exfalso
        obtain ⟨⟨a, ha, hsa⟩, -⟩ := hR.2 Q hQ
        have hae : a = e1 := Option.some_injective _ (hsa.symm.trans hst)
        subst hae
        obtain ⟨x'', hx'', hl⟩ := Finset.mem_biUnion.1 ha
        have hl' : (U x'').getLast? = some a := Option.mem_toFinset.1 hl
        have := hrow_eq x'' (hxK x'' hx'') a (List.mem_of_getLast? hl') huU
        subst this
        exact listArcs_fst_ne_last hUn huvU hl'
      · exact absurd hen (listArcs_fst_ne_last hQn he')
  have hin' : ∀ e ∈ (retUnion K U Z R).arcs, e.2 = v → e = (u, v) := by
    rintro ⟨e1, e2⟩ he hev
    simp only at hev; subst hev
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 he with he | he
      · obtain ⟨x', hx', he⟩ := Finset.mem_biUnion.1 he
        have he' := (mem_listGraph_arcs.1 he).1
        have := hrow_eq x' hx' e2 (snd_mem_of_listArcs he') hvU
        subst this
        rw [listArcs_snd_unique hUn he' huvU]
      · obtain ⟨y', hy', he⟩ := Finset.mem_biUnion.1 he
        have he' := (mem_listGraph_arcs.1 he).1
        have := hcol_eq y' hy' e2 (snd_mem_of_listArcs he') (snd_mem_of_listArcs huvZ)
        subst this
        rw [listArcs_snd_unique hZn he' huvZ]
    · obtain ⟨Q, hQ, he⟩ := Finset.mem_biUnion.1 he
      have he' := (mem_listGraph_arcs.1 he).1
      have hQn : Q.Nodup := (hR.1.1 Q hQ).2
      rcases (Paper.Lib.internallyDisjoint_iff hQn).1 (hRint Q hQ) e2 (snd_mem_of_listArcs he')
        (hgridv e2 hvU) with hst | hen
      · exact absurd hst (listArcs_snd_ne_head hQn he')
      · exfalso
        obtain ⟨-, ⟨a, ha, hea⟩⟩ := hR.2 Q hQ
        have hae : a = e2 := Option.some_injective _ (hea.symm.trans hen)
        subst hae
        obtain ⟨x'', hx'', hl⟩ := Finset.mem_biUnion.1 ha
        have hl' : (U x'').head? = some a := Option.mem_toFinset.1 hl
        have := hrow_eq x'' (hqK x'' hx'') a (List.mem_of_mem_head? hl') hvU
        subst this
        exact listArcs_snd_ne_head hUn huvU hl'
  have harc : (u, v) ∈ (retUnion K U Z R).arcs :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, huv'.1⟩))
  exact ⟨⟨harc, Or.inl hout⟩, hout, hin'⟩



/-- Proof of `lem:close-grid` (line 9797, tacit): the pairing of `𝓡`. Tacit uses: `obs_full_linkage`
(`𝓡` is a linkage of order `q` between the `q` ends of the last rows and the `q` starts of the first
rows, so `st(𝓡)` is the set of these ends) and `sec_prelim_digraphs.linkage_distinct_ends` (distinct
paths of `𝓡` have distinct ends, so the pairing is injective). -/
theorem lem_close_grid.step_pairing (hfull : Paper.Statements.obs_full_linkage)
    (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_close_grid.step_pairing := by
  intro k hk K hK V _ F U Z R hin
  classical
  set q := 4 * k ^ 2 with hq
  have hqK : q ≤ K := by omega
  obtain ⟨hgrid, hR, hRc, -⟩ := hin
  obtain ⟨hK1, ⟨hUp, hUd, -, -⟩, hW1, -, -⟩ := hgrid
  have hxK : ∀ x' ∈ retRows K q, x' ∈ Finset.Icc 1 K := fun x' hx' => (Finset.mem_filter.1 hx').1
  have hqK' : ∀ x' ∈ Finset.Icc 1 q, x' ∈ Finset.Icc 1 K := fun x' hx' => by
    simp only [Finset.mem_Icc] at hx' ⊢; omega
  -- rows are non-empty
  have hne : ∀ x ∈ Finset.Icc 1 K, U x ≠ [] := by
    intro x hx h0
    obtain ⟨Y, hY, -, hYe⟩ := hW1 x hx 1 (Finset.mem_Icc.2 ⟨le_rfl, hK1⟩)
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil Y hY
    have : a ∈ (listGraph Y).verts := List.mem_toFinset.2 ha
    rw [hYe] at this
    have := (Finset.mem_inter.1 this).1
    simp [listGraph, h0] at this
  have hrow_eq : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ U x' → x = x' := by
    intro x hx x' hx' w h1 h2
    by_contra hne'
    exact Finset.disjoint_left.1 (hUd x hx x' hx' hne') (List.mem_toFinset.2 h1)
      (List.mem_toFinset.2 h2)
  -- the ends of the last `q` rows are `q` distinct vertices
  have hcardX : (lastRowEnds K q U).card = q := by
    unfold lastRowEnds
    rw [Finset.card_biUnion]
    · have hsum : ∀ x ∈ retRows K q, ((U x).getLast?.toFinset).card = 1 := by
        intro x hx
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
          (List.getLast?_eq_none_iff.not.2 (hne x (hxK x hx)))
        rw [ha]; rfl
      rw [Finset.sum_congr rfl hsum]; simp [card_retRows hqK]
    · intro x hx x' hx' hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      have h1 : (U x).getLast? = some a := Option.mem_toFinset.1 ha
      have h2 : (U x').getLast? = some a := Option.mem_toFinset.1 ha'
      exact hne' (hrow_eq x (hxK x hx) x' (hxK x' hx') a (List.mem_of_getLast? h1)
        (List.mem_of_getLast? h2))
  -- the starts of the first `q` rows are `q` distinct vertices
  have hcardY : (firstRowStarts q U).card = q := by
    unfold firstRowStarts
    rw [Finset.card_biUnion]
    · have hsum : ∀ x ∈ Finset.Icc 1 q, ((U x).head?.toFinset).card = 1 := by
        intro x hx
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
          (List.head?_eq_none_iff.not.2 (hne x (hqK' x hx)))
        rw [ha]; rfl
      rw [Finset.sum_congr rfl hsum]; simp
    · intro x hx x' hx' hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha ha'
      have h1 : (U x).head? = some a := Option.mem_toFinset.1 ha
      have h2 : (U x').head? = some a := Option.mem_toFinset.1 ha'
      exact hne' (hrow_eq x (hqK' x hx) x' (hqK' x' hx') a (List.mem_of_mem_head? h1)
        (List.mem_of_mem_head? h2))
  have hstarts : starts R = lastRowEnds K q U :=
    Paper.Lib.IsXYLinkage.starts_eq hfull hR (by rw [hRc, hcardX]) (by rw [hRc, hcardY])
  -- the pairing
  have hex : ∀ x' ∈ retRows K q, ∃ x ∈ Finset.Icc 1 q, ∃ Q ∈ R,
      Q.head? = (U x').getLast? ∧ Q.getLast? = (U x).head? := by
    intro x' hx'
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (List.getLast?_eq_none_iff.not.2 (hne x' (hxK x' hx')))
    have haX : a ∈ lastRowEnds K q U :=
      Finset.mem_biUnion.2 ⟨x', hx', Option.mem_toFinset.2 ha⟩
    rw [← hstarts] at haX
    obtain ⟨Q, hQ, hQa⟩ := Paper.Lib.mem_starts.1 haX
    obtain ⟨-, ⟨b, hb, hQb⟩⟩ := hR.2 Q hQ
    obtain ⟨x, hx, hxb⟩ := Finset.mem_biUnion.1 hb
    exact ⟨x, hx, Q, hQ, by rw [ha]; exact hQa, by rw [Option.mem_toFinset.1 hxb]; exact hQb⟩
  let π : ℕ → ℕ := fun x' => if h : x' ∈ retRows K q then Classical.choose (hex x' h) else 0
  have hπ : ∀ x' ∈ retRows K q, π x' ∈ Finset.Icc 1 q ∧ ∃ Q ∈ R,
      Q.head? = (U x').getLast? ∧ Q.getLast? = (U (π x')).head? := by
    intro x' hx'
    simp only [π, hx', ↓reduceDIte]
    exact Classical.choose_spec (hex x' hx')
  have hinj : Set.InjOn π (retRows K q : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ h
    obtain ⟨-, Q₁, hQ₁, h11, h12⟩ := hπ x₁ hx₁
    obtain ⟨-, Q₂, hQ₂, h21, h22⟩ := hπ x₂ hx₂
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
      (List.head?_eq_none_iff.not.2 (hne _ (hqK' _ (hπ x₁ hx₁).1)))
    have e1 : EndsAt Q₁ b := by unfold EndsAt; rw [h12, hb]
    have e2 : EndsAt Q₂ b := by unfold EndsAt; rw [h22, ← h, hb]
    have hQQ := Paper.Lib.IsLinkage.eq_of_endsAt hld hR.1 hQ₁ hQ₂ e1 e2
    subst hQQ
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (List.getLast?_eq_none_iff.not.2 (hne x₁ (hxK x₁ hx₁)))
    have ha2 : (U x₂).getLast? = some a := by rw [← h21, h11, ha]
    exact hrow_eq x₁ (hxK x₁ hx₁) x₂ (hxK x₂ hx₂) a (List.mem_of_getLast? ha)
      (List.mem_of_getLast? ha2)
  have hmaps : Set.MapsTo π (retRows K q : Set ℕ) (Finset.Icc 1 q : Set ℕ) :=
    fun x' hx' => (hπ x' hx').1
  have himg : (retRows K q).image π = Finset.Icc 1 q := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy; exact hmaps hx'
    · rw [Finset.card_image_of_injOn hinj, card_retRows hqK]; simp
  refine ⟨π, ⟨hmaps, hinj, ?_⟩, hπ⟩
  intro y hy
  have : y ∈ (retRows K q).image π := by rw [himg]; exact hy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 this
  exact ⟨x', hx', rfl⟩

theorem lem_close_grid.step_monotone_returns (hes : Paper.Statements.lem_erdos_szekeres)
    (hcount : Paper.Statements.lem_close_grid.step_es_count) :
    Paper.Statements.lem_close_grid.step_monotone_returns := by
  intro k hk K hK π hπ
  set q := 4 * k ^ 2 with hq
  obtain ⟨h1, h2⟩ := hcount k (by omega)
  have h2' := h2 K hK
  have hqK : q ≤ K := by omega
  have hrr : ∀ t : Fin q, K + 1 - q + (t : ℕ) ∈ retRows K q := by
    intro t; rw [retRows_eq hqK]; simp; omega
  let xs : Fin q → ℝ := fun t => (π (K + 1 - q + t) : ℝ)
  have hxs : Function.Injective xs := by
    intro t t' h
    simp only [xs, Nat.cast_inj] at h
    have := hπ.injOn (hrr t) (hrr t') h
    exact Fin.ext (by omega)
  have h2k : (2 * k - 1) * (2 * k - 1) < q := by rw [← sq]; exact h1
  rcases hes (2 * k) (2 * k) (by omega) (by omega) q xs hxs h2k with ⟨c, hc, hcx⟩ | ⟨c, hc, hcx⟩
  · -- increasing case
    let x' : ℕ → ℕ := fun s => if h : s - 1 < 2 * k then K + 1 - q + c ⟨s - 1, h⟩ else 0
    refine ⟨fun s => π (x' s), x', true, ?_, ?_, by omega, ?_, ?_⟩
    · intro s hs t ht hst
      simp only [Set.mem_Icc] at hs ht
      have hlt := hcx (show (⟨s - 1, by omega⟩ : Fin (2 * k)) < ⟨t - 1, by omega⟩ by
        simp [Fin.lt_def]; omega)
      simp only [Function.comp, xs, Nat.cast_lt] at hlt
      simp only [x', show s - 1 < 2 * k by omega, show t - 1 < 2 * k by omega, ↓reduceDIte]
      exact hlt
    · intro s hs t ht hst
      simp only [Set.mem_Icc] at hs ht
      have hlt := hc (show (⟨s - 1, by omega⟩ : Fin (2 * k)) < ⟨t - 1, by omega⟩ by
        simp [Fin.lt_def]; omega)
      simp only [x', show s - 1 < 2 * k by omega, show t - 1 < 2 * k by omega, ↓reduceDIte]
      rw [Fin.lt_def] at hlt; omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      have hx's : x' s ∈ retRows K q := by
        simp only [x', show s - 1 < 2 * k by omega, ↓reduceDIte]; exact hrr _
      have := hπ.mapsTo hx's
      simp only [Finset.coe_Icc, Set.mem_Icc] at this
      rw [retRows_eq hqK] at hx's; simp only [Finset.mem_Icc] at hx's
      exact ⟨this.1, this.2, by omega, hx's.2⟩
    · intro s hs; simp
  · -- decreasing case
    let x' : ℕ → ℕ := fun s => if h : s - 1 < 2 * k then K + 1 - q + c ⟨s - 1, h⟩ else 0
    refine ⟨fun s => π (x' (2 * k + 1 - s)), x', false, ?_, ?_, by omega, ?_, ?_⟩
    · intro s hs t ht hst
      simp only [Set.mem_Icc] at hs ht
      have hlt := hcx (show (⟨2 * k + 1 - t - 1, by omega⟩ : Fin (2 * k)) <
        ⟨2 * k + 1 - s - 1, by omega⟩ by simp [Fin.lt_def]; omega)
      simp only [Function.comp, xs, Nat.cast_lt] at hlt
      simp only [x', show 2 * k + 1 - s - 1 < 2 * k by omega,
        show 2 * k + 1 - t - 1 < 2 * k by omega, ↓reduceDIte]
      exact hlt
    · intro s hs t ht hst
      simp only [Set.mem_Icc] at hs ht
      have hlt := hc (show (⟨s - 1, by omega⟩ : Fin (2 * k)) < ⟨t - 1, by omega⟩ by
        simp [Fin.lt_def]; omega)
      simp only [x', show s - 1 < 2 * k by omega, show t - 1 < 2 * k by omega, ↓reduceDIte]
      rw [Fin.lt_def] at hlt; omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      have hx's : x' (2 * k + 1 - s) ∈ retRows K q := by
        simp only [x', show 2 * k + 1 - s - 1 < 2 * k by omega, ↓reduceDIte]; exact hrr _
      have hx's' : x' s ∈ retRows K q := by
        simp only [x', show s - 1 < 2 * k by omega, ↓reduceDIte]; exact hrr _
      have := hπ.mapsTo hx's
      simp only [Finset.coe_Icc, Set.mem_Icc] at this
      rw [retRows_eq hqK] at hx's'; simp only [Finset.mem_Icc] at hx's'
      exact ⟨this.1, this.2, by omega, hx's'.2⟩
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 2; omega



/-- Lines 9836-9843: the paths `P_j` are paths of the grid ("All rows and columns that we use below
exist", `lem_close_grid.step_params`), and they are pairwise disjoint: "The odd paths use distinct columns
and the row ranges `[c_i+1, c_i+k]`, which contain none of the rows `c_1, …, c_k` of the even paths. Hence,
the paths `P_j` are pairwise disjoint" (`lem_close_grid.step_P_rows`; the rows `c_1, …, c_k` of the even
paths are distinct). -/
theorem lem_close_grid.step_P_disjoint (hpar : Paper.Statements.lem_close_grid.step_params)
    (hrows : Paper.Statements.lem_close_grid.step_P_rows) :
    Paper.Statements.lem_close_grid.step_P_disjoint := by
  intro k hk K hK π
  obtain ⟨-, hck, hy1, hy⟩ := hpar k hk K hK
  simp only [cgC] at hck
  simp only [cgY] at hy1
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    unfold cgP
    split_ifs with hodd
    · -- a piece of the column `y_i`
      have hi : j / 2 + 1 ≤ k := by omega
      have := Nat.mul_le_mul_right (k + 1) hi
      have e : (j / 2 + 1) * (k + 1) = j / 2 * (k + 1) + (k + 1) := by ring
      have hyb : j / 2 * (k + 1) ≤ (k - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨by simp; omega, ?_, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
        rw [List.mem_range'_1] at hr
        rw [mem_ordGrid_verts]; simp only [cgC, cgY] at hr ⊢; omega
      · rw [List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_map, List.length_range'] at hi
        simp only [List.getElem_map, List.getElem_range', cgC, cgY, one_mul]
        have := mem_ordGrid_arcs_v (K := K) (q := 4 * k ^ 2) (π := π)
          (r := 4 * k ^ 2 + j / 2 * (k + 1) + 1 + i) (h := 2 * k + 1 + j / 2 * (k + 1))
          (by omega) (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
      · exact (List.nodup_range').map (fun a b h => by simpa using h)
    · -- a piece of the row `c_{i+1}`
      have hi1 : 1 ≤ j / 2 := by omega
      have hi : j / 2 ≤ k := by omega
      have := Nat.mul_le_mul_right (k + 1) hi
      have hyb : (j / 2 - 1) * (k + 1) ≤ (k - 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      refine ⟨⟨by simp; omega, ?_, ?_⟩, ?_⟩
      · intro v hv
        obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hv
        rw [List.mem_range'_1] at hh
        rw [mem_ordGrid_verts]; simp only [cgC, cgY] at hh ⊢; omega
      · rw [List.isChain_iff_getElem]
        intro i hi'
        simp only [List.length_map, List.length_range'] at hi'
        simp only [List.getElem_map, List.getElem_range', cgC, cgY, one_mul]
        have := mem_ordGrid_arcs_h (K := K) (q := 4 * k ^ 2) (π := π)
          (r := 4 * k ^ 2 + j / 2 * (k + 1)) (h := 2 * k + 1 + (j / 2 - 1) * (k + 1) + 1 + i)
          (by omega) (by omega) (by omega) (by omega)
        simpa [add_assoc] using this
      · exact (List.nodup_range').map (fun a b h => by simpa using h)
  · intro j hj j' hj' hne
    obtain ⟨hy, hodd, heven, hnot⟩ := hrows k hk
    simp only [Finset.mem_Icc] at hj hj'
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    obtain ⟨i, hi, hji⟩ : ∃ i < k, j = 2 * i + 1 ∨ j = 2 * i + 2 :=
      ⟨(j - 1) / 2, by omega, by omega⟩
    obtain ⟨i', hi', hji'⟩ : ∃ i < k, j' = 2 * i + 1 ∨ j' = 2 * i + 2 :=
      ⟨(j' - 1) / 2, by omega, by omega⟩
    have hcinj : ∀ a b : ℕ, cgC (4 * k ^ 2) k a = cgC (4 * k ^ 2) k b → a = b := by
      intro a b h
      simp only [cgC] at h
      have h' : a * (k + 1) = b * (k + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) h'
    rcases hji with rfl | rfl <;> rcases hji' with rfl | rfl
    · -- two odd paths: distinct columns
      have h1 := (hodd i hi v hv).1
      have h2 := (hodd i' hi' v hv').1
      have : i = i' := by
        by_contra hii; exact hy i hi i' hi' hii (h1.symm.trans h2)
      subst this; exact hne rfl
    · -- an odd and an even path: the row of the even path is not in the row range of the odd one
      have h1 := hodd i hi v hv
      have h2 := heven i' hi' v hv'
      exact hnot i hi (i' + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        ⟨by rw [← h2]; exact h1.2.1, by rw [← h2]; exact h1.2.2⟩
    · have h1 := heven i hi v hv
      have h2 := hodd i' hi' v hv'
      exact hnot i' hi' (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        ⟨by rw [← h1]; exact h2.2.1, by rw [← h1]; exact h2.2.2⟩
    · -- two even paths: distinct rows
      have h1 := heven i hi v hv
      have h2 := heven i' hi' v hv'
      have := hcinj _ _ (h1.symm.trans h2)
      have : i = i' := by omega
      subst this; exact hne rfl



/-- Line 9812: "Note that a staircase is a path, since both coordinates are non-decreasing along it and
every arc increases one of them." The staircase is a walk of the grid by its definition (Lib
`stair_props`); its vertices are distinct by the justification `lem_close_grid.step_staircase_monotone`:
two equal entries `L[i] = L[j]`, `i < j`, would squeeze `L[i+1]` between them in both coordinates, and the
arc from `L[i]` to `L[i+1]` would increase neither coordinate. -/
theorem lem_close_grid.step_staircase_is_path
    (hmono : Paper.Statements.lem_close_grid.step_staircase_monotone) :
    Paper.Statements.lem_close_grid.step_staircase_is_path := by
  intro K q π r c rows jumps h1 h2 h3 h4 hpr hrK hpj hjK hlen
  obtain ⟨hc, hb, hh⟩ := stair_props (q := q) (π := π) rows jumps r c h1 h2 h3 (by omega) hpr hrK
    hpj hjK hlen
  obtain ⟨hpw, harc⟩ := hmono K r c rows jumps h1 h2 h3 h4 hpr hrK hpj hjK hlen
  refine ⟨⟨?_, fun v hv => ?_, hc⟩, ?_⟩
  · intro h0; have := hh h4; rw [h0] at this; simp at this
  · rw [mem_ordGrid_verts]; have := hb v hv; omega
  · set L := stair K r c rows jumps
    rw [List.Nodup, List.pairwise_iff_getElem]
    intro i j hi hj hij heq
    have hi1 : i + 1 < L.length := by omega
    have e1 := List.pairwise_iff_getElem.1 hpw i (i + 1) hi hi1 (by omega)
    have e2 : (L[i + 1]).1 ≤ (L[j]).1 ∧ (L[i + 1]).2 ≤ (L[j]).2 := by
      rcases Nat.lt_or_ge (i + 1) j with h | h
      · exact List.pairwise_iff_getElem.1 hpw (i + 1) j hi1 hj h
      · have hj' : j = i + 1 := by omega
        subst hj'; exact ⟨le_rfl, le_rfl⟩
    have harc' := harc (L[i], L[i + 1]) (mem_listArcs_iff.2 ⟨i, hi1, rfl, rfl⟩)
    simp only at harc'
    rw [← heq] at e2
    omega



/-- Lines 9849-9850: "For `s > k`, the terminal row of `Q_s` is below every odd path, and `Q_s` crosses
the row of each even path at column `2k+1-s ≤ k < y_i+1`. Thus, `Q_s` misses every path `P_j`." The first
sentence is `lem_close_grid.step_high_staircases`; besides it, an odd path `P_{2i+1}` lies on the column
`y_i > 2k` below the rows `≤ q` of the first piece of `Q_s` (definitions of `cgP` and `IsMonotoneReturns`). -/
theorem lem_close_grid.step_P_misses (hhigh : Paper.Statements.lem_close_grid.step_high_staircases) :
    Paper.Statements.lem_close_grid.step_P_misses := by
  intro k hk K hK π x x' incr hmr s hs1 hs2 j hj
  obtain ⟨h_odd, h_even, h3, h4⟩ := hhigh k hk K hK π x x' incr hmr s hs1 hs2
  obtain ⟨-, -, -, hxs, -⟩ := hmr
  obtain ⟨-, hxq, -, -⟩ := hxs s (Finset.mem_Icc.2 ⟨by omega, hs2⟩)
  simp only [Finset.mem_Icc] at hj
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [List.mem_toFinset] at hv hv'
  obtain ⟨i, hi, hji⟩ : ∃ i < k, j = 2 * i + 1 ∨ j = 2 * i + 2 :=
    ⟨(j - 1) / 2, by omega, by omega⟩
  rcases hji with rfl | rfl
  · -- an odd path: on the column `y_i`, in the rows `[c_i+1, c_i+k]`, above the terminal row of `Q_s`
    have hvr := h_odd i hi v hv
    have hP : v.2 = cgY k i ∧ cgC (4 * k ^ 2) k i + 1 ≤ v.1 := by
      unfold cgP at hv
      rw [ite_eq_left (by omega)] at hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range'_1] at hr
      refine ⟨by simp; congr 1; omega, by simp only; rw [show (2 * i + 1) / 2 = i by omega] at hr; omega⟩
    have hsk : ¬ s ≤ k := by omega
    have h4i := h4 i hi
    simp only [cgQ, stairRows, stairJumps, hsk, ite_false, stair] at hv'
    simp only [cgC, cgY] at hP h4i
    rcases List.mem_append.1 hv' with hv' | hv'
    · rcases List.mem_append.1 hv' with hv' | hv'
      · rw [mem_hPiece] at hv'; omega
      · rw [mem_vPiece] at hv'; omega
    · rw [mem_hPiece] at hv'; omega
  · -- an even path: on the row `c_{i+1}`, at the columns `[y_i+1, y_i+k]`
    have hP : v.1 = cgC (4 * k ^ 2) k (i + 1) ∧ cgY k i + 1 ≤ v.2 := by
      unfold cgP at hv
      rw [ite_eq_right (by omega)] at hv
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range'_1] at hh
      rw [show (2 * i + 2) / 2 = i + 1 by omega] at hh ⊢
      exact ⟨rfl, by simp only [Nat.add_sub_cancel] at hh; omega⟩
    have := h_even i hi v hv' hP.1
    have h4i := h4 i hi
    omega



theorem lem_close_grid.step_cycles (hst : Paper.Statements.lem_close_grid.step_staircases)
    (hpath : Paper.Statements.lem_close_grid.step_staircase_is_path)
    (hdisj : Paper.Statements.lem_close_grid.step_staircases_disjoint) :
    Paper.Statements.lem_close_grid.step_cycles := by
  intro k hk K hK π x x' incr hmr
  set q := 4 * k ^ 2
  have hmr' := hmr
  obtain ⟨-, -, h2q, hxs, hπ⟩ := hmr'
  -- each staircase is a path from `v_{x_s,1}` to `v_{x'_s,K}`
  have hQ : ∀ s ∈ Finset.Icc 1 (2 * k), IsPath (ordGrid K q π) (cgQ K q k x x' s) ∧
      (cgQ K q k x x' s).head? = some (x s, 1) ∧ (cgQ K q k x x' s).getLast? = some (x' s, K) := by
    intro s hs
    obtain ⟨hx1, hpr, hrK, hpj, hjK, hlen⟩ := hst k hk K hK π x x' incr hmr s hs
    obtain ⟨hx1', hxq, hx'1, hx'K⟩ := hxs s hs
    have hp := hpath K q π (x s) 1 (stairRows q k x' s) (stairJumps k s) hx1 (by omega) le_rfl
      (by omega) hpr hrK hpj hjK hlen
    refine ⟨hp, ?_, ?_⟩
    · have := (stair_props (q := q) (π := π) _ _ (x s) 1 hx1 (by omega) le_rfl (by omega) hpr hrK hpj
        hjK hlen).2.2 (by omega)
      exact this
    · rw [cgQ, stair_last _ _ (x s) 1 (by omega) hpr hpj hjK hlen]
      congr 2
      unfold stairRows
      split_ifs <;> simp
  have hret : ∀ s ∈ Finset.Icc 1 (2 * k), ∀ t, π (x' s) = x t → t ∈ Finset.Icc 1 (2 * k) →
      ((x' s, K), (x t, 1)) ∈ (ordGrid K q π).arcs := by
    intro s hs t hπt ht
    obtain ⟨-, -, hx'1, hx'K⟩ := hxs s hs
    obtain ⟨hxt1, hxtq, -, -⟩ := hxs t ht
    simp only [ordGrid, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc]
    refine ⟨Or.inr ⟨x' s, ⟨⟨by omega, hx'K⟩, hx'1⟩, by rw [hπt]⟩, ⟨⟨by omega, hx'K⟩, by omega, le_rfl⟩,
      ⟨⟨hxt1, by omega⟩, le_rfl, by omega⟩, ?_⟩
    simp only [ne_eq, Prod.mk.injEq, not_and]; intro _; omega
  have hlen2 : ∀ s ∈ Finset.Icc 1 (2 * k), 2 ≤ (cgQ K q k x x' s).length := by
    intro s hs
    obtain ⟨-, hh, hl⟩ := hQ s hs
    rcases hQl : cgQ K q k x x' s with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rw [hQl] at hh; simp at hh
    · rw [hQl] at hh hl; simp at hh hl; rw [hh] at hl; simp only [Prod.mk.injEq] at hl; omega
    · simp
  refine ⟨fun s hs => ?_, fun s hs t ht hst' => ?_⟩
  · have hs2 : s ∈ Finset.Icc 1 (2 * k) := by simp at hs ⊢; omega
    obtain ⟨hp, hh, hl⟩ := hQ s hs2
    cases incr with
    | true =>
      simp only [cgCycle, ite_true]
      exact ⟨hlen2 s hs2, hp, (x' s, K), (x s, 1), hl, hh, hret s hs2 s (by simpa using hπ s hs2) hs2⟩
    | false =>
      simp only [cgCycle, Bool.false_eq_true, ite_false]
      set t := 2 * k + 1 - s
      have ht2 : t ∈ Finset.Icc 1 (2 * k) := by simp at hs ⊢; omega
      obtain ⟨hp', hh', hl'⟩ := hQ t ht2
      have hd := hdisj k hk K hK π x x' false hmr s hs2 t ht2 (by simp at hs; omega)
      refine ⟨by rw [List.length_append]; have := hlen2 s hs2; omega,
        ⟨⟨by simp [hp.1.1], fun v hv => ?_, ?_⟩, ?_⟩, (x' t, K), (x s, 1), ?_, ?_, ?_⟩
      · rcases List.mem_append.1 hv with hv | hv
        · exact hp.1.2.1 v hv
        · exact hp'.1.2.1 v hv
      · rw [List.isChain_append]
        refine ⟨hp.1.2.2, hp'.1.2.2, fun a ha b hb => ?_⟩
        rw [hl] at ha; rw [hh'] at hb
        simp at ha hb; subst ha; subst hb
        exact hret s hs2 t (by simpa using hπ s hs2) ht2
      · rw [List.nodup_append]
        refine ⟨hp.2, hp'.2, fun a ha b hb hab => ?_⟩
        subst hab
        exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb)
      · rw [List.getLast?_append_of_ne_nil _ hp'.1.1, hl']
      · rw [List.head?_append, hh]; rfl
      · have := hπ t ht2
        simp only [Bool.false_eq_true, ite_false] at this
        rw [show 2 * k + 1 - t = s by simp at hs; omega] at this
        exact hret t ht2 s this hs2
  · have hs2 : s ∈ Finset.Icc 1 (2 * k) := by simp at hs ⊢; omega
    have ht2 : t ∈ Finset.Icc 1 (2 * k) := by simp at ht ⊢; omega
    have hD : ∀ a ∈ Finset.Icc 1 (2 * k), ∀ b ∈ Finset.Icc 1 (2 * k), a ≠ b →
        Disjoint (cgQ K q k x x' a).toFinset (cgQ K q k x x' b).toFinset :=
      fun a ha b hb hab => hdisj k hk K hK π x x' incr hmr a ha b hb hab
    cases incr with
    | true =>
      simp only [cgCycle, ite_true]
      exact hD s hs2 t ht2 hst'
    | false =>
      simp only [cgCycle, Bool.false_eq_true, ite_false, List.toFinset_append, Finset.disjoint_union_left,
        Finset.disjoint_union_right]
      have hs3 : 2 * k + 1 - s ∈ Finset.Icc 1 (2 * k) := by simp at hs ⊢; omega
      have ht3 : 2 * k + 1 - t ∈ Finset.Icc 1 (2 * k) := by simp at ht ⊢; omega
      simp only [Finset.mem_Icc] at hs ht
      exact ⟨⟨hD _ hs2 _ ht2 hst', hD _ hs3 _ ht2 (by omega)⟩,
        ⟨hD _ hs2 _ ht3 (by omega), hD _ hs3 _ ht3 (by omega)⟩⟩

end Paper.Proofs
