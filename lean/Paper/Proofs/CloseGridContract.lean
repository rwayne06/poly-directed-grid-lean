import Paper.Statements.Stage3b
import Paper.Statements.PrelimDigraphs
import Paper.Statements.Stage3a
import Paper.Lib.CloseGridContract

/-!
# Proofs of the normalization and suppression steps of `lem:close-grid` (Section 13)

One theorem `Paper.Proofs.X` for each of the claims `lem_close_grid.step_contract_common`,
`.step_contract_row_ends`, `.step_suppress` and `.step_gk_minor` (lines 9782-9799 and 9865-9867), whose
hypotheses are the claims that the paper's proof of `X` uses.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.CloseGridContract

/-- Line 9867: "By suppressing these vertices, we obtain `G_k` as a butterfly minor of the ordinary grid
with its return arcs." The union `cgUnion` is a subgraph of the ordinary grid and is a subdivision of `G_k`
(`step_subdivision`); suppressing its subdivision vertices (butterfly contractions of the union) gives a copy
of `G_k` (`contracts_of_isSubdivisionOf`). -/
theorem lem_close_grid.step_gk_minor (hsub : Paper.Statements.lem_close_grid.step_subdivision) :
    Paper.Statements.lem_close_grid.step_gk_minor := by
  intro k hk K hK π x x' incr hmr
  obtain ⟨hsg, hsd, -⟩ := hsub k hk K hK π x x' incr hmr
  obtain ⟨G, hG, hiso⟩ := contracts_of_isSubdivisionOf hsd
  exact ⟨cgUnion K (4 * k ^ 2) k x x' incr, G, hsg, hG, hiso⟩

/-- Lines 9793-9798: "Finally, we suppress the inner vertices of the remaining segments of rows, columns,
and paths of `𝓡`, which have in-degree and out-degree one. Suppressing such a vertex means butterfly
contracting the arc that enters it. The resulting digraph is the ordinary grid ... together with return
arcs." In the row-crossing form, the crossings `c(x,y)` of the rows and the columns, the segments of the
rows and the columns between consecutive crossings and the paths of `𝓡` form a subdivision of the
ordinary grid with return arcs (the inner vertices of a segment lie on no other row or column, by (W2)
and (W3), and the inner vertices of the paths of `𝓡` avoid the grid); suppressing the subdivision
vertices gives the ordinary grid. Moreover, these crossings, segments and paths are all of the union (every
row runs from its crossing with `Z_1` to its crossing with `Z_K`, every column from `U_1` to `U_K`, and every
path of `𝓡` is a return path), so the union is a subdivision of the ordinary grid (`IsSubdivisionOf`) and the
suppressions, a sequence of butterfly contractions of the whole union, yield a copy of it
(`contracts_of_isSubdivisionOf`). Tacit uses: `sec_prelim_digraphs.subpath_wd` (the segments `U_r[c,c']` and
`Z_h[c,c']` are paths from `c` to `c'`) and `sec_prelim_digraphs.linkage_distinct_ends` (the return path
leaving the end of a row is unique). -/
theorem lem_close_grid.step_suppress (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.lem_close_grid.step_suppress := by
  intro k hk K hK V _ U Z R π hin hrcf hπ
  classical
  obtain ⟨hgrid, hR, -, hRint⟩ := hin
  obtain ⟨hK1, ⟨hUp, hUd, hZp, hZd⟩, -, hW2, hW3⟩ := hgrid
  obtain ⟨⟨hcross, hcolends⟩, hrowends⟩ := hrcf
  have hq16 : 16 ≤ 4 * k ^ 2 := by nlinarith
  have hqK : 2 * (4 * k ^ 2) < K := by nlinarith
  have hIcc : ∀ x, x ∈ Finset.Icc 1 K ↔ 1 ≤ x ∧ x ≤ K := fun x => Finset.mem_Icc
  have h1K : (1 : ℕ) ∈ Finset.Icc 1 K := (hIcc 1).2 ⟨le_rfl, hK1⟩
  have hKK : K ∈ Finset.Icc 1 K := (hIcc K).2 ⟨hK1, le_rfl⟩
  have : Nonempty V := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (IsPath.ne_nil (hUp 1 h1K))
    exact ⟨v⟩
  -- the crossings
  let c : ℕ → ℕ → V := fun x y => Classical.epsilon (fun v => (U x).toFinset ∩ (Z y).toFinset = {v})
  have hc : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, (U x).toFinset ∩ (Z y).toFinset = {c x y} :=
    fun x hx y hy => Classical.epsilon_spec (hcross x hx y hy)
  have hcU : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, c x y ∈ U x := by
    intro x hx y hy
    have := Finset.mem_singleton_self (c x y); rw [← hc x hx y hy] at this
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).1
  have hcZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, c x y ∈ Z y := by
    intro x hx y hy
    have := Finset.mem_singleton_self (c x y); rw [← hc x hx y hy] at this
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).2
  have hcuniq : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ v, v ∈ U x → v ∈ Z y → v = c x y := by
    intro x hx y hy v h1 h2
    have : v ∈ (U x).toFinset ∩ (Z y).toFinset :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 h1, List.mem_toFinset.2 h2⟩
    rw [hc x hx y hy] at this
    exact Finset.mem_singleton.1 this
  have rowEq : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ U x' → x = x' := by
    intro x hx x' hx' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hUd x hx x' hx' hne) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  have colEq : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, ∀ w, w ∈ Z y → w ∈ Z y' → y = y' := by
    intro y hy y' hy' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hZd y hy y' hy' hne) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  have hUn : ∀ x ∈ Finset.Icc 1 K, (U x).Nodup := fun x hx => (hUp x hx).2
  have hZn : ∀ y ∈ Finset.Icc 1 K, (Z y).Nodup := fun y hy => (hZp y hy).2
  have hprecU : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K →
      Precedes (U x) (c x y) (c x y') := by
    intro x hx y y' h1 h2 h3
    have hy : y ∈ Finset.Icc 1 K := (hIcc y).2 ⟨h1, by omega⟩
    have hy' : y' ∈ Finset.Icc 1 K := (hIcc y').2 ⟨by omega, h3⟩
    exact (hW2 x hx y y' h1 h2 h3).2.2.2 _ (mem_listGraph_verts.2 (hcZ x hx y hy)) (hcU x hx y hy) _
      (mem_listGraph_verts.2 (hcZ x hx y' hy')) (hcU x hx y' hy')
  have hprecZ : ∀ y ∈ Finset.Icc 1 K, ∀ x x', 1 ≤ x → x < x' → x' ≤ K →
      Precedes (Z y) (c x y) (c x' y) := by
    intro y hy x x' h1 h2 h3
    have hx : x ∈ Finset.Icc 1 K := (hIcc x).2 ⟨h1, by omega⟩
    have hx' : x' ∈ Finset.Icc 1 K := (hIcc x').2 ⟨by omega, h3⟩
    exact (hW3 y hy x x' h1 h2 h3).2.2.2 _ (mem_listGraph_verts.2 (hcU x hx y hy)) (hcZ x hx y hy) _
      (mem_listGraph_verts.2 (hcU x' hx' y hy)) (hcZ x' hx' y hy)
  have hposU : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y ≤ y' → y' ≤ K →
      (U x).idxOf (c x y) ≤ (U x).idxOf (c x y') := by
    intro x hx y y' h1 h2 h3
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact le_rfl
    · exact (Precedes.idxOf_lt (hUn x hx) (hprecU x hx y y' h1 h2 h3)).le
  have hposZ : ∀ y ∈ Finset.Icc 1 K, ∀ x x', 1 ≤ x → x ≤ x' → x' ≤ K →
      (Z y).idxOf (c x y) ≤ (Z y).idxOf (c x' y) := by
    intro y hy x x' h1 h2 h3
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact le_rfl
    · exact (Precedes.idxOf_lt (hZn y hy) (hprecZ y hy x x' h1 h2 h3)).le
  -- the ends of the rows
  have hUst : ∀ x ∈ Finset.Icc 1 K, StartsAt (U x) (c x 1) := by
    intro x hx
    obtain ⟨⟨v, hvZ, hvs⟩, -⟩ := hrowends x hx
    rwa [← hcuniq x hx 1 h1K v (StartsAt.mem hvs) hvZ]
  have hUen : ∀ x ∈ Finset.Icc 1 K, EndsAt (U x) (c x K) := by
    intro x hx
    obtain ⟨-, ⟨v, hvZ, hve⟩⟩ := hrowends x hx
    rwa [← hcuniq x hx K hKK v (EndsAt.mem hve) hvZ]
  have hgU : ∀ x ∈ Finset.Icc 1 K, ∀ w ∈ U x, w ∈ (gridUnion K U Z).verts := fun x hx w hw =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hw⟩)
  have hgZ : ∀ y ∈ Finset.Icc 1 K, ∀ w ∈ Z y, w ∈ (gridUnion K U Z).verts := fun y hy w hw =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, List.mem_toFinset.2 hw⟩)
  have hretK : ∀ x ∈ retRows K (4 * k ^ 2), x ∈ Finset.Icc 1 K := fun x hx => (Finset.mem_filter.1 hx).1
  -- the return paths
  let retP : ℕ → List V := fun x =>
    if h : ∃ Q ∈ R, StartsAt Q (c x K) then Classical.choose h else []
  have hretP : ∀ x ∈ retRows K (4 * k ^ 2), retP x ∈ R ∧ StartsAt (retP x) (c x K) ∧
      EndsAt (retP x) (c (π x) 1) ∧ π x ∈ Finset.Icc 1 (4 * k ^ 2) := by
    intro x hx
    obtain ⟨hπx, Q, hQR, hQh, hQl⟩ := hπ x hx
    have hπK : π x ∈ Finset.Icc 1 K := by
      rw [Finset.mem_Icc] at hπx ⊢; omega
    have hQs : StartsAt Q (c x K) := by rw [StartsAt, hQh]; exact hUen x (hretK x hx)
    have hQe : EndsAt Q (c (π x) 1) := by rw [EndsAt, hQl]; exact hUst (π x) hπK
    have hex : ∃ Q ∈ R, StartsAt Q (c x K) := ⟨Q, hQR, hQs⟩
    have hspec := Classical.choose_spec hex
    have heq : retP x = Classical.choose hex := by simp only [retP, hex, dite_true]
    have hQQ : Classical.choose hex = Q := IsLinkage.eq_of_startsAt hld hR.1 hspec.1 hQR hspec.2 hQs
    rw [heq, hQQ]
    exact ⟨hQR, hQs, hQe, hπx⟩
  -- the subdivision of the ordinary grid
  let φ : ℕ × ℕ → V := fun p => c p.1 p.2
  let P : (ℕ × ℕ) × (ℕ × ℕ) → List V := fun e =>
    if e.1.1 = e.2.1 then subpath (U e.1.1) (φ e.1) (φ e.2)
    else if e.1.2 = e.2.2 then subpath (Z e.1.2) (φ e.1) (φ e.2) else retP e.1.1
  have hPH : ∀ r h, P ((r, h), (r, h + 1)) = subpath (U r) (c r h) (c r (h + 1)) := by
    intro r h; simp [P, φ]
  have hPV : ∀ r h, P ((r, h), (r + 1, h)) = subpath (Z h) (c r h) (c (r + 1) h) := by
    intro r h; simp [P, φ]
  have hPR : ∀ x ∈ retRows K (4 * k ^ 2), P ((x, K), (π x, 1)) = retP x := by
    intro x hx
    have h1 := (hretP x hx).2.2.2
    simp only [retRows, Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc] at h1
    have hne1 : x ≠ π x := by omega
    have hne2 : K ≠ 1 := by omega
    simp [P, hne1, hne2]
  have innerH : ∀ r ∈ Finset.Icc 1 K, ∀ h, 1 ≤ h → h < K →
      ∀ w ∈ innerVerts (subpath (U r) (c r h) (c r (h + 1))),
      w ∈ U r ∧ (∀ y ∈ Finset.Icc 1 K, w ∉ Z y) ∧ (U r).idxOf (c r h) < (U r).idxOf w ∧
        (U r).idxOf w < (U r).idxOf (c r (h + 1)) := by
    intro r hr h h1 h2 w hw
    have hpr := hprecU r hr h (h + 1) h1 (by omega) (by omega)
    obtain ⟨hp1, hp2⟩ := (mem_innerVerts_subpath hsw (hUn r hr) hpr).1 hw
    have hwU := Precedes.mem_right hp1
    have i1 := Precedes.idxOf_lt (hUn r hr) hp1
    have i2 := Precedes.idxOf_lt (hUn r hr) hp2
    refine ⟨hwU, fun y hy hwZ => ?_, i1, i2⟩
    have hwc := hcuniq r hr y hy w hwU hwZ
    rw [hwc] at i1 i2
    rw [hIcc] at hy
    rcases le_or_gt y h with hyh | hyh
    · have := hposU r hr y h hy.1 hyh (by omega); omega
    · have := hposU r hr (h + 1) y (by omega) (by omega) hy.2; omega
  have innerV : ∀ y ∈ Finset.Icc 1 K, ∀ r, 1 ≤ r → r < K →
      ∀ w ∈ innerVerts (subpath (Z y) (c r y) (c (r + 1) y)),
      w ∈ Z y ∧ (∀ x ∈ Finset.Icc 1 K, w ∉ U x) ∧ (Z y).idxOf (c r y) < (Z y).idxOf w ∧
        (Z y).idxOf w < (Z y).idxOf (c (r + 1) y) := by
    intro y hy r h1 h2 w hw
    have hpr := hprecZ y hy r (r + 1) h1 (by omega) (by omega)
    obtain ⟨hp1, hp2⟩ := (mem_innerVerts_subpath hsw (hZn y hy) hpr).1 hw
    have hwZ := Precedes.mem_right hp1
    have i1 := Precedes.idxOf_lt (hZn y hy) hp1
    have i2 := Precedes.idxOf_lt (hZn y hy) hp2
    refine ⟨hwZ, fun x hx hwU => ?_, i1, i2⟩
    have hwc := hcuniq x hx y hy w hwU hwZ
    rw [hwc] at i1 i2
    rw [hIcc] at hx
    rcases le_or_gt x r with hxr | hxr
    · have := hposZ y hy x r hx.1 hxr (by omega); omega
    · have := hposZ y hy (r + 1) x (by omega) (by omega) hx.2; omega
  have innerR : ∀ x ∈ retRows K (4 * k ^ 2), ∀ w ∈ innerVerts (retP x),
      w ∉ (gridUnion K U Z).verts := by
    intro x hx w hw hwg
    exact Finset.disjoint_left.1 (hRint _ (hretP x hx).1) hw hwg
  have hS1 : Set.InjOn φ (ordGrid K (4 * k ^ 2) π).verts := by
    -- the branch vertices are distinct
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' heq
    rw [Finset.mem_coe, Paper.Lib.Stage3b2.mem_ordGrid_verts] at hp hp'
    have heq' : c x y = c x' y' := heq
    simp only at hp hp'
    have hx : x ∈ Finset.Icc 1 K := (hIcc x).2 hp.1
    have hy : y ∈ Finset.Icc 1 K := (hIcc y).2 hp.2
    have hx' : x' ∈ Finset.Icc 1 K := (hIcc x').2 hp'.1
    have hy' : y' ∈ Finset.Icc 1 K := (hIcc y').2 hp'.2
    have e1 := rowEq x hx x' hx' (c x y) (hcU x hx y hy) (heq' ▸ hcU x' hx' y' hy')
    have e2 := colEq y hy y' hy' (c x y) (hcZ x hx y hy) (heq' ▸ hcZ x' hx' y' hy')
    rw [e1, e2]
  have hS2 : ∀ x ∈ (ordGrid K (4 * k ^ 2) π).verts, φ x ∈ (retUnion K U Z R).verts := by
    rintro ⟨x, y⟩ hp
    rw [Paper.Lib.Stage3b2.mem_ordGrid_verts] at hp
    have hx : x ∈ Finset.Icc 1 K := (hIcc x).2 hp.1
    have hy : y ∈ Finset.Icc 1 K := (hIcc y).2 hp.2
    exact Finset.mem_union_left _ (hgU x hx _ (hcU x hx y hy))
  have hS3 : ∀ e ∈ (ordGrid K (4 * k ^ 2) π).arcs, IsPath (retUnion K U Z R) (P e) ∧ StartsAt (P e) (φ e.1) ∧
      EndsAt (P e) (φ e.2) := by
    intro e he
    rcases mem_ordGrid_arcs_cases he with ⟨r, h, h1, h2, h3, h4, rfl⟩ |
      ⟨r, h, h1, h2, h3, h4, rfl⟩ | ⟨x, hx, -, -, rfl⟩
    · rw [hPH]
      have hr : r ∈ Finset.Icc 1 K := (hIcc r).2 ⟨h1, h2⟩
      have hh : h ∈ Finset.Icc 1 K := (hIcc h).2 ⟨h3, by omega⟩
      have hpr := hprecU r hr h (h + 1) h3 (by omega) (by omega)
      exact ⟨IsPath.subpath hsw (hUp r hr) (hcU r hr h hh) (Or.inr hpr),
        startsAt_subpath' hsw (hUn r hr) (hcU r hr h hh) (Or.inr hpr),
        endsAt_subpath' hsw (hUn r hr) (hcU r hr h hh) (Or.inr hpr)⟩
    · rw [hPV]
      have hh : h ∈ Finset.Icc 1 K := (hIcc h).2 ⟨h3, h4⟩
      have hr : r ∈ Finset.Icc 1 K := (hIcc r).2 ⟨h1, by omega⟩
      have hpr := hprecZ h hh r (r + 1) h1 (by omega) (by omega)
      exact ⟨IsPath.subpath hsw (hZp h hh) (hcZ r hr h hh) (Or.inr hpr),
        startsAt_subpath' hsw (hZn h hh) (hcZ r hr h hh) (Or.inr hpr),
        endsAt_subpath' hsw (hZn h hh) (hcZ r hr h hh) (Or.inr hpr)⟩
    · rw [hPR x hx]
      obtain ⟨hQR, hQs, hQe, -⟩ := hretP x hx
      exact ⟨hR.1.1 _ hQR, hQs, hQe⟩
  have hS4 : ∀ e ∈ (ordGrid K (4 * k ^ 2) π).arcs, ∀ f ∈ (ordGrid K (4 * k ^ 2) π).arcs, e ≠ f →
      Disjoint (innerVerts (P e)) (innerVerts (P f)) := by
    intro e he f hf hef
    rw [Finset.disjoint_left]
    intro w hwe hwf
    rcases mem_ordGrid_arcs_cases he with ⟨r, h, h1, h2, h3, h4, rfl⟩ |
      ⟨r, h, h1, h2, h3, h4, rfl⟩ | ⟨x, hx, -, -, rfl⟩ <;>
    rcases mem_ordGrid_arcs_cases hf with ⟨r', h', h1', h2', h3', h4', rfl⟩ |
      ⟨r', h', h1', h2', h3', h4', rfl⟩ | ⟨x', hx', -, -, rfl⟩
    · rw [hPH] at hwe hwf
      have hr : r ∈ Finset.Icc 1 K := (hIcc r).2 ⟨h1, h2⟩
      have hr' : r' ∈ Finset.Icc 1 K := (hIcc r').2 ⟨h1', h2'⟩
      obtain ⟨hwU, -, a1, a2⟩ := innerH r hr h h3 h4 w hwe
      obtain ⟨hwU', -, b1, b2⟩ := innerH r' hr' h' h3' h4' w hwf
      have := rowEq r hr r' hr' w hwU hwU'
      subst this
      have hhh : h ≠ h' := fun hh => hef (by rw [hh])
      rcases lt_or_gt_of_ne hhh with hlt | hlt
      · have := hposU r hr (h + 1) h' (by omega) (by omega) (by omega); omega
      · have := hposU r hr (h' + 1) h (by omega) (by omega) (by omega); omega
    · rw [hPH] at hwe; rw [hPV] at hwf
      have hr : r ∈ Finset.Icc 1 K := (hIcc r).2 ⟨h1, h2⟩
      have hh' : h' ∈ Finset.Icc 1 K := (hIcc h').2 ⟨h3', h4'⟩
      exact (innerH r hr h h3 h4 w hwe).2.1 h' hh' (innerV h' hh' r' h1' h2' w hwf).1
    · rw [hPH] at hwe; rw [hPR x' hx'] at hwf
      have hr : r ∈ Finset.Icc 1 K := (hIcc r).2 ⟨h1, h2⟩
      exact innerR x' hx' w hwf (hgU r hr w (innerH r hr h h3 h4 w hwe).1)
    · rw [hPV] at hwe; rw [hPH] at hwf
      have hr' : r' ∈ Finset.Icc 1 K := (hIcc r').2 ⟨h1', h2'⟩
      have hh : h ∈ Finset.Icc 1 K := (hIcc h).2 ⟨h3, h4⟩
      exact (innerH r' hr' h' h3' h4' w hwf).2.1 h hh (innerV h hh r h1 h2 w hwe).1
    · rw [hPV] at hwe hwf
      have hh : h ∈ Finset.Icc 1 K := (hIcc h).2 ⟨h3, h4⟩
      have hh' : h' ∈ Finset.Icc 1 K := (hIcc h').2 ⟨h3', h4'⟩
      obtain ⟨hwZ, -, a1, a2⟩ := innerV h hh r h1 h2 w hwe
      obtain ⟨hwZ', -, b1, b2⟩ := innerV h' hh' r' h1' h2' w hwf
      have := colEq h hh h' hh' w hwZ hwZ'
      subst this
      have hrr : r ≠ r' := fun hh => hef (by rw [hh])
      rcases lt_or_gt_of_ne hrr with hlt | hlt
      · have := hposZ h hh (r + 1) r' (by omega) (by omega) (by omega); omega
      · have := hposZ h hh (r' + 1) r (by omega) (by omega) (by omega); omega
    · rw [hPV] at hwe; rw [hPR x' hx'] at hwf
      have hh : h ∈ Finset.Icc 1 K := (hIcc h).2 ⟨h3, h4⟩
      exact innerR x' hx' w hwf (hgZ h hh w (innerV h hh r h1 h2 w hwe).1)
    · rw [hPR x hx] at hwe; rw [hPH] at hwf
      have hr' : r' ∈ Finset.Icc 1 K := (hIcc r').2 ⟨h1', h2'⟩
      exact innerR x hx w hwe (hgU r' hr' w (innerH r' hr' h' h3' h4' w hwf).1)
    · rw [hPR x hx] at hwe; rw [hPV] at hwf
      have hh' : h' ∈ Finset.Icc 1 K := (hIcc h').2 ⟨h3', h4'⟩
      exact innerR x hx w hwe (hgZ h' hh' w (innerV h' hh' r' h1' h2' w hwf).1)
    · rw [hPR x hx] at hwe; rw [hPR x' hx'] at hwf
      have hxx : x ≠ x' := fun hh => hef (by rw [hh])
      obtain ⟨hQR, hQs, -, -⟩ := hretP x hx
      obtain ⟨hQR', hQs', -, -⟩ := hretP x' hx'
      have hne : retP x ≠ retP x' := by
        intro heq
        rw [heq] at hQs
        have := StartsAt.unique hQs hQs'
        exact hxx (rowEq x (hretK x hx) x' (hretK x' hx') _ (hcU x (hretK x hx) K hKK)
          (this ▸ hcU x' (hretK x' hx') K hKK))
      exact Finset.disjoint_left.1 (hR.1.2 hQR hQR' hne) (innerVerts_subset _ hwe)
        (innerVerts_subset _ hwf)
  have hS5 : ∀ e ∈ (ordGrid K (4 * k ^ 2) π).arcs, ∀ x ∈ (ordGrid K (4 * k ^ 2) π).verts, φ x ∉ innerVerts (P e) := by
    intro e he ⟨x, y⟩ hp hin
    rw [Paper.Lib.Stage3b2.mem_ordGrid_verts] at hp
    have hx : x ∈ Finset.Icc 1 K := (hIcc x).2 hp.1
    have hy : y ∈ Finset.Icc 1 K := (hIcc y).2 hp.2
    rcases mem_ordGrid_arcs_cases he with ⟨r, h, h1, h2, h3, h4, rfl⟩ |
      ⟨r, h, h1, h2, h3, h4, rfl⟩ | ⟨x', hx', -, -, rfl⟩
    · rw [hPH] at hin
      have hr : r ∈ Finset.Icc 1 K := (hIcc r).2 ⟨h1, h2⟩
      exact (innerH r hr h h3 h4 _ hin).2.1 y hy (hcZ x hx y hy)
    · rw [hPV] at hin
      have hh : h ∈ Finset.Icc 1 K := (hIcc h).2 ⟨h3, h4⟩
      exact (innerV h hh r h1 h2 _ hin).2.1 x hx (hcU x hx y hy)
    · rw [hPR x' hx'] at hin
      exact innerR x' hx' _ hin (hgU x hx _ (hcU x hx y hy))
  -- the union consists exactly of the crossings and of the subdivision paths
  have hK2 : 2 ≤ K := by omega
  have hZst : ∀ y ∈ Finset.Icc 1 K, StartsAt (Z y) (c 1 y) := by
    intro y hy
    obtain ⟨⟨v, hvU, hvs⟩, -⟩ := hcolends y hy
    rwa [← hcuniq 1 h1K y hy v hvU (StartsAt.mem hvs)]
  have hZen : ∀ y ∈ Finset.Icc 1 K, EndsAt (Z y) (c K y) := by
    intro y hy
    obtain ⟨-, ⟨v, hvU, hve⟩⟩ := hcolends y hy
    rwa [← hcuniq K hKK y hy v hvU (EndsAt.mem hve)]
  have hRret : ∀ Q ∈ R, ∃ x ∈ retRows K (4 * k ^ 2), Q = retP x := by
    intro Q hQ
    obtain ⟨⟨v, hv, hQv⟩, -⟩ := hR.2 Q hQ
    obtain ⟨x, hx, hxv⟩ := mem_lastRowEnds.1 hv
    have hvc : v = c x K := Option.some.inj (hxv.symm.trans (hUen x (hretK x hx)))
    subst hvc
    exact ⟨x, hx, IsLinkage.eq_of_startsAt hld hR.1 hQ (hretP x hx).1 hQv (hretP x hx).2.1⟩
  have hhor : ∀ r ∈ Finset.Icc 1 K, ∀ h, 1 ≤ h → h < K →
      ((r, h), (r, h + 1)) ∈ (ordGrid K (4 * k ^ 2) π).arcs := by
    intro r hr h h1 h2; rw [hIcc] at hr
    exact Paper.Lib.Stage3b2.mem_ordGrid_arcs_h hr.1 hr.2 h1 h2
  have hver : ∀ y ∈ Finset.Icc 1 K, ∀ r, 1 ≤ r → r < K →
      ((r, y), (r + 1, y)) ∈ (ordGrid K (4 * k ^ 2) π).arcs := by
    intro y hy r h1 h2; rw [hIcc] at hy
    exact Paper.Lib.Stage3b2.mem_ordGrid_arcs_v h1 h2 hy.1 hy.2
  have hretarc : ∀ x ∈ retRows K (4 * k ^ 2),
      ((x, K), (π x, 1)) ∈ (ordGrid K (4 * k ^ 2) π).arcs := by
    intro x hx
    have hπx := (hretP x hx).2.2.2
    simp only [retRows, Finset.mem_filter, Finset.mem_Icc] at hx hπx
    simp only [ordGrid, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc]
    refine ⟨Or.inr ⟨x, ⟨⟨hx.1.1, hx.1.2⟩, hx.2⟩, rfl⟩, ⟨⟨hx.1.1, hx.1.2⟩, by omega, le_rfl⟩,
      ⟨⟨hπx.1, by omega⟩, le_rfl, by omega⟩, ?_⟩
    simp only [ne_eq, Prod.mk.injEq, not_and]; intro _; omega
  have hE1 : (retUnion K U Z R).verts = (ordGrid K (4 * k ^ 2) π).verts.image φ ∪
      (ordGrid K (4 * k ^ 2) π).arcs.biUnion (fun e => (P e).toFinset) := by
    ext v
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · intro hv
      right
      rcases mem_retUnion_verts hv with ⟨x, hx, hvx⟩ | ⟨y, hy, hvy⟩ | ⟨Q, hQ, hvQ⟩
      · obtain ⟨h, h1, h2, hmem⟩ := (list_seg_cover (hUn x hx) (fun h => c x h) hK2 (hUst x hx)
          (hUen x hx)).1 v hvx
        exact ⟨_, hhor x hx h h1 h2, by rw [hPH]; exact List.mem_toFinset.2 hmem⟩
      · obtain ⟨r, h1, h2, hmem⟩ := (list_seg_cover (hZn y hy) (fun r => c r y) hK2 (hZst y hy)
          (hZen y hy)).1 v hvy
        exact ⟨_, hver y hy r h1 h2, by rw [hPV]; exact List.mem_toFinset.2 hmem⟩
      · obtain ⟨x, hx, rfl⟩ := hRret Q hQ
        exact ⟨_, hretarc x hx, by rw [hPR x hx]; exact List.mem_toFinset.2 hvQ⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨e, he, hve⟩)
      · exact hS2 p hp
      · exact IsPath.mem_verts (hS3 e he).1 (List.mem_toFinset.1 hve)
  have hE2 : (retUnion K U Z R).arcs =
      (ordGrid K (4 * k ^ 2) π).arcs.biUnion (fun e => (listGraph (P e)).arcs) := by
    ext f
    rw [Finset.mem_biUnion]
    constructor
    · intro hf
      have hne : f.1 ≠ f.2 := (retUnion K U Z R).loopless f hf
      rcases mem_retUnion_arcs hf with ⟨x, hx, hfx⟩ | ⟨y, hy, hfy⟩ | ⟨Q, hQ, hfQ⟩
      · obtain ⟨h, h1, h2, hmem⟩ := (list_seg_cover (hUn x hx) (fun h => c x h) hK2 (hUst x hx)
          (hUen x hx)).2 f hfx
        exact ⟨_, hhor x hx h h1 h2, by rw [hPH]; exact mem_listGraph_arcs.2 ⟨hmem, hne⟩⟩
      · obtain ⟨r, h1, h2, hmem⟩ := (list_seg_cover (hZn y hy) (fun r => c r y) hK2 (hZst y hy)
          (hZen y hy)).2 f hfy
        exact ⟨_, hver y hy r h1 h2, by rw [hPV]; exact mem_listGraph_arcs.2 ⟨hmem, hne⟩⟩
      · obtain ⟨x, hx, rfl⟩ := hRret Q hQ
        exact ⟨_, hretarc x hx, by rw [hPR x hx]; exact mem_listGraph_arcs.2 ⟨hfQ, hne⟩⟩
    · rintro ⟨e, he, hfe⟩
      exact IsPath.mem_arcs (hS3 e he).1 (mem_listGraph_arcs.1 hfe).1
  exact contracts_of_isSubdivisionOf ⟨φ, P, hS1, hS2, hS3, hS4, hS5, hE1, hE2⟩

/-- Lines 9790-9792: "Next, we contract the part of each row before its first crossing into its first
crossing, using arcs whose tails have out-degree one, and the part after its last crossing into its last
crossing, using arcs whose heads have in-degree one. ... These contractions move the endpoints of the
paths of `𝓡` to the first and last crossings of the rows." The arcs of a row before its first crossing are
the only arcs leaving their tails, those after its last crossing the only arcs entering their heads (no
column meets the row there, by the crossing form, and the paths of `𝓡` only leave the row ends and
enter the row starts); contracting them, from the far end of each part (`buttContracts_quotBy`), maps
the part before the first crossing to the start of the row and the part after the last crossing to the
last crossing. The images of the rows, columns and paths of `𝓡` form a grid in row-crossing form
(`transport_grid`). Tacit uses: `sec_prelim_digraphs.linkage_distinct_ends` (distinct return paths have
distinct starts and ends, so the images form a linkage of the same pairing) and
`sec_prelim_digraphs.path_subgraph` (the image of a path, as a subgraph, lies in the quotient). -/
theorem lem_close_grid.step_contract_row_ends
    (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_close_grid.step_contract_row_ends := by
  intro k hk K hK V _ U Z R π hin hcf hπ
  classical
  obtain ⟨hgrid, hR, hRc, hRint⟩ := hin
  obtain ⟨hK1, ⟨hUp, hUd, hZp, hZd⟩, -, hW2, hW3⟩ := hgrid
  obtain ⟨hcross, hcolends⟩ := hcf
  have hq16 : 16 ≤ 4 * k ^ 2 := by nlinarith
  have hqK : 2 * (4 * k ^ 2) < K := by nlinarith
  have hIcc : ∀ x, x ∈ Finset.Icc 1 K ↔ 1 ≤ x ∧ x ≤ K := fun x => Finset.mem_Icc
  have h1K : (1 : ℕ) ∈ Finset.Icc 1 K := (hIcc 1).2 ⟨le_rfl, hK1⟩
  have hKK : K ∈ Finset.Icc 1 K := (hIcc K).2 ⟨hK1, le_rfl⟩
  have : Nonempty V := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (IsPath.ne_nil (hUp 1 h1K))
    exact ⟨v⟩
  -- the crossings
  let c : ℕ → ℕ → V := fun x y => Classical.epsilon (fun v => (U x).toFinset ∩ (Z y).toFinset = {v})
  have hc : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, (U x).toFinset ∩ (Z y).toFinset = {c x y} :=
    fun x hx y hy => Classical.epsilon_spec (hcross x hx y hy)
  have hcU : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, c x y ∈ U x := by
    intro x hx y hy
    have := Finset.mem_singleton_self (c x y); rw [← hc x hx y hy] at this
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).1
  have hcZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, c x y ∈ Z y := by
    intro x hx y hy
    have := Finset.mem_singleton_self (c x y); rw [← hc x hx y hy] at this
    exact List.mem_toFinset.1 (Finset.mem_inter.1 this).2
  have hcuniq : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ v, v ∈ U x → v ∈ Z y → v = c x y := by
    intro x hx y hy v h1 h2
    have : v ∈ (U x).toFinset ∩ (Z y).toFinset :=
      Finset.mem_inter.2 ⟨List.mem_toFinset.2 h1, List.mem_toFinset.2 h2⟩
    rw [hc x hx y hy] at this
    exact Finset.mem_singleton.1 this
  have rowEq : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ U x' → x = x' := by
    intro x hx x' hx' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hUd x hx x' hx' hne) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  have hUn : ∀ x ∈ Finset.Icc 1 K, (U x).Nodup := fun x hx => (hUp x hx).2
  have hZn : ∀ y ∈ Finset.Icc 1 K, (Z y).Nodup := fun y hy => (hZp y hy).2
  have hprecU : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K →
      Precedes (U x) (c x y) (c x y') := by
    intro x hx y y' h1 h2 h3
    have hy : y ∈ Finset.Icc 1 K := (hIcc y).2 ⟨h1, by omega⟩
    have hy' : y' ∈ Finset.Icc 1 K := (hIcc y').2 ⟨by omega, h3⟩
    exact (hW2 x hx y y' h1 h2 h3).2.2.2 _ (mem_listGraph_verts.2 (hcZ x hx y hy)) (hcU x hx y hy) _
      (mem_listGraph_verts.2 (hcZ x hx y' hy')) (hcU x hx y' hy')
  have hprecZ : ∀ y ∈ Finset.Icc 1 K, ∀ x x', 1 ≤ x → x < x' → x' ≤ K →
      Precedes (Z y) (c x y) (c x' y) := by
    intro y hy x x' h1 h2 h3
    have hx : x ∈ Finset.Icc 1 K := (hIcc x).2 ⟨h1, by omega⟩
    have hx' : x' ∈ Finset.Icc 1 K := (hIcc x').2 ⟨by omega, h3⟩
    exact (hW3 y hy x x' h1 h2 h3).2.2.2 _ (mem_listGraph_verts.2 (hcU x hx y hy)) (hcZ x hx y hy) _
      (mem_listGraph_verts.2 (hcU x' hx' y hy)) (hcZ x' hx' y hy)
  have hgU : ∀ x ∈ Finset.Icc 1 K, ∀ w ∈ U x, w ∈ (gridUnion K U Z).verts := fun x hx w hw =>
    Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hw⟩)
  -- positions of the crossings on a row
  let pos : ℕ → ℕ → ℕ := fun x y => (U x).idxOf (c x y)
  have hposlt : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K → pos x y < pos x y' :=
    fun x hx y y' h1 h2 h3 => Precedes.idxOf_lt (hUn x hx) (hprecU x hx y y' h1 h2 h3)
  have hposle : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y ≤ y' → y' ≤ K → pos x y ≤ pos x y' := by
    intro x hx y y' h1 h2 h3
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2
    · exact le_rfl
    · exact (hposlt x hx y y' h1 h2 h3).le
  have hposK : ∀ x ∈ Finset.Icc 1 K, pos x K < (U x).length := fun x hx =>
    List.idxOf_lt_length_of_mem (hcU x hx K hKK)
  have hgetpos : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
      ∃ h : pos x y < (U x).length, (U x)[pos x y] = c x y := fun x hx y hy =>
    ⟨List.idxOf_lt_length_of_mem (hcU x hx y hy), List.getElem_idxOf _⟩
  have h1lt : ∀ x ∈ Finset.Icc 1 K, pos x 1 < pos x K := fun x hx =>
    hposlt x hx 1 K le_rfl (by omega) le_rfl
  -- the index map of a row: the prefix up to the first crossing goes to the start of the row, the
  -- suffix from the last crossing goes to the last crossing
  let m : ℕ → ℕ → ℕ := fun x i => if i ≤ pos x 1 then 0 else if pos x K ≤ i then pos x K else i
  have hm_mono : ∀ x ∈ Finset.Icc 1 K, ∀ i j, i ≤ j → m x i ≤ m x j := by
    intro x hx i j hij
    have := h1lt x hx
    simp only [m]; split_ifs <;> omega
  have hml : ∀ x ∈ Finset.Icc 1 K, ∀ i, i < (U x).length → m x i < (U x).length := by
    intro x hx i hi
    have := hposK x hx
    simp only [m]; split_ifs <;> omega
  -- the map `ρ`
  let onRow : V → Prop := fun v => ∃ x ∈ Finset.Icc 1 K, v ∈ U x
  let ρ : V → V := fun v => if h : onRow v then
      (U (Classical.choose h)).getD (m (Classical.choose h) ((U (Classical.choose h)).idxOf v)) v
    else v
  have hρidx : ∀ x (hx : x ∈ Finset.Icc 1 K) i (hi : i < (U x).length),
      ρ ((U x)[i]) = (U x)[m x i]'(hml x hx i hi) := by
    intro x hx i hi
    have hon : onRow (U x)[i] := ⟨x, hx, List.getElem_mem _⟩
    have hch := Classical.choose_spec hon
    have hcx : Classical.choose hon = x := rowEq _ hch.1 x hx _ hch.2 (List.getElem_mem _)
    show (if h : onRow (U x)[i] then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hon)]
    simp only [hcx, List.Nodup.idxOf_getElem (hUn x hx)]
    simp only [List.getD, List.getElem?_eq_getElem (hml x hx i hi), Option.getD_some]
  have hρoff : ∀ v, (∀ x ∈ Finset.Icc 1 K, v ∉ U x) → ρ v = v := by
    intro v hv
    have : ¬ onRow v := fun ⟨x, hx, h⟩ => hv x hx h
    show (if h : onRow v then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false this)]
  have hρU : ∀ x ∈ Finset.Icc 1 K, ∀ v ∈ U x, ρ v ∈ U x := by
    intro x hx v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    rw [hρidx x hx i hi]; exact List.getElem_mem _
  have hρback : ∀ x ∈ Finset.Icc 1 K, ∀ v, ρ v ∈ U x → v ∈ U x := by
    intro x hx v hv
    by_cases hon : onRow v
    · obtain ⟨x'', hx'', hvx⟩ := hon
      rwa [rowEq x hx x'' hx'' _ hv (hρU x'' hx'' v hvx)]
    · rwa [hρoff v (fun x hx h => hon ⟨x, hx, h⟩)] at hv
  have hρcross : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
      ∃ h : m x (pos x y) < (U x).length, ρ (c x y) = (U x)[m x (pos x y)] := by
    intro x hx y hy
    obtain ⟨hl, hget⟩ := hgetpos x hx y hy
    refine ⟨hml x hx _ hl, ?_⟩
    conv_lhs => rw [← hget]
    exact hρidx x hx _ hl
  -- the images of the crossings of a row are distinct
  have hmpos : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K →
      m x (pos x y) < m x (pos x y') := by
    intro x hx y y' h1 h2 h3
    have e1 := hposle x hx 1 y le_rfl h1 (by omega)
    have e2 := hposlt x hx y y' h1 h2 h3
    have e3 := hposle x hx y' K (by omega) h3 le_rfl
    have e4 : y = 1 ∨ pos x 1 < pos x y := by
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (hposlt x hx 1 y le_rfl h (by omega))
    have e5 : y' = K ∨ pos x y' < pos x K := by
      rcases Nat.eq_or_lt_of_le h3 with h | h
      · exact Or.inl h
      · exact Or.inr (hposlt x hx y' K (by omega) h le_rfl)
    have h1lt' := h1lt x hx
    simp only [m]
    rcases e4 with rfl | e4 <;> rcases e5 with rfl | e5 <;> split_ifs <;> omega
  have hcne : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' →
      ρ (c x y) ≠ ρ (c x y') := by
    intro x hx y hy y' hy' hne heq
    obtain ⟨hl, hρy⟩ := hρcross x hx y hy
    obtain ⟨hl', hρy'⟩ := hρcross x hx y' hy'
    rw [hρy, hρy'] at heq
    have := (List.Nodup.getElem_inj_iff (hUn x hx)).1 heq
    rw [hIcc] at hy hy'
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmpos x hx y y' hy.1 h hy'.2; omega
    · have := hmpos x hx y' y hy'.1 h hy.2; omega
  -- the arcs to contract: the parts of the rows before the first and after the last crossing
  have hrowarc : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ e ∈ listArcs (U x),
      ∀ f ∈ listArcs (U x'), (e.1 = f.1 ∨ e.2 = f.2) → e = f := by
    intro x hx x' hx' e he f hf h
    obtain ⟨e1, e2⟩ := e
    obtain ⟨f1, f2⟩ := f
    rcases h with h | h
    · simp only at h; subst h
      have := rowEq x hx x' hx' e1 (fst_mem_of_mem_listArcs he) (fst_mem_of_mem_listArcs hf)
      subst this
      rw [Paper.Lib.Stage3b2.listArcs_fst_unique (hUn x hx) he hf]
    · simp only at h; subst h
      have := rowEq x hx x' hx' e2 (snd_mem_of_mem_listArcs he) (snd_mem_of_mem_listArcs hf)
      subst this
      rw [Paper.Lib.Stage3b2.listArcs_snd_unique (hUn x hx) he hf]
  let A : Finset (V × V) := (Finset.Icc 1 K).biUnion (fun x =>
    ((listArcs (U x)).filter (fun e => (U x).idxOf e.2 ≤ pos x 1 ∨ pos x K ≤ (U x).idxOf e.1)).toFinset)
  have hmemA : ∀ e, e ∈ A ↔ ∃ x ∈ Finset.Icc 1 K, e ∈ listArcs (U x) ∧
      ((U x).idxOf e.2 ≤ pos x 1 ∨ pos x K ≤ (U x).idxOf e.1) := by
    intro e; simp [A]
  let κ : V × V → Prop := fun e => ∃ x ∈ Finset.Icc 1 K, e ∈ listArcs (U x) ∧ pos x K ≤ (U x).idxOf e.1
  let r : V → ℕ := fun v => if h : onRow v then (U (Classical.choose h)).idxOf v else 0
  have hr : ∀ x ∈ Finset.Icc 1 K, ∀ v ∈ U x, r v = (U x).idxOf v := by
    intro x hx v hv
    have hon : onRow v := ⟨x, hx, hv⟩
    have hch := Classical.choose_spec hon
    have hcx : Classical.choose hon = x := rowEq _ hch.1 x hx _ hch.2 hv
    show (if h : onRow v then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hon)]
    simp only [hcx]
  have hhead0 : ∀ (L : List V) (v : V), L.head? = some v → L.idxOf v = 0 := by
    intro L v h
    cases L with
    | nil => simp at h
    | cons a l => simp at h; subst h; simp
  have hBC : ButterflyContracts (retUnion K U Z R) (quotBy (retUnion K U Z R) ρ) := by
    refine buttContracts_quotBy κ r ρ A.card (retUnion K U Z R) A rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨x, hx, heU, -⟩ := (hmemA e).1 he
      exact mem_retUnion_arcs_of_row hx (hUn x hx) heU
    · intro e he _ f hf hef
      obtain ⟨x, hx, heU, -⟩ := (hmemA e).1 he
      obtain ⟨x', hx', hfU, -⟩ := (hmemA f).1 hf
      exact hrowarc x hx x' hx' e heU f hfU (Or.inl hef)
    · intro e he f hf hef
      obtain ⟨x, hx, heU, -⟩ := (hmemA e).1 he
      obtain ⟨x', hx', hfU, -⟩ := (hmemA f).1 hf
      exact hrowarc x hx x' hx' e heU f hfU (Or.inr hef)
    · -- the arcs after the last crossing are the only arcs entering their heads
      intro e _ hκe f hf hfe
      obtain ⟨x, hx, heU, hb⟩ := hκe
      obtain ⟨i, hi, h1, h2, hi1, hi2⟩ := idxOf_of_mem_listArcs (hUn x hx) heU
      have he2U : e.2 ∈ U x := snd_mem_of_mem_listArcs heU
      rcases mem_retUnion_arcs hf with ⟨x', hx', hfU⟩ | ⟨y, hy, hfZ⟩ | ⟨Q, hQ, hfQ⟩
      · exact hrowarc x' hx' x hx f hfU e heU (Or.inr hfe)
      · exfalso
        have he2Z : e.2 ∈ Z y := hfe ▸ snd_mem_of_mem_listArcs hfZ
        have := hcuniq x hx y hy e.2 he2U he2Z
        have hp : (U x).idxOf e.2 = pos x y := by rw [this]
        have := hposle x hx y K ((hIcc y).1 hy).1 ((hIcc y).1 hy).2 le_rfl
        omega
      · exfalso
        have hQn : Q.Nodup := (hR.1.1 Q hQ).2
        have he2Q : e.2 ∈ Q := hfe ▸ snd_mem_of_mem_listArcs hfQ
        rcases (internallyDisjoint_iff hQn).1 (hRint Q hQ) e.2 he2Q (hgU x hx _ he2U) with hs | hen
        · exact Paper.Lib.Stage3b2.listArcs_snd_ne_head hQn hfQ (hfe ▸ hs)
        · obtain ⟨-, ⟨bb, hbb, hQbb⟩⟩ := hR.2 Q hQ
          have hbbe : bb = e.2 := EndsAt.unique hQbb hen
          subst hbbe
          obtain ⟨x'', hx'', hxb⟩ := mem_firstRowStarts.1 hbb
          have hx''K : x'' ∈ Finset.Icc 1 K := by
            rw [Finset.mem_Icc] at hx'' ⊢; omega
          have := rowEq x'' hx''K x hx _ (List.mem_of_mem_head? hxb) he2U
          subst this
          have := hhead0 _ _ hxb
          omega
    · -- the arcs before the first crossing are the only arcs leaving their tails
      intro e he hκe f hf hfe
      obtain ⟨x, hx, heU, hab⟩ := (hmemA e).1 he
      have ha : (U x).idxOf e.2 ≤ pos x 1 := by
        rcases hab with h | h
        · exact h
        · exact absurd ⟨x, hx, heU, h⟩ hκe
      obtain ⟨i, hi, h1, h2, hi1, hi2⟩ := idxOf_of_mem_listArcs (hUn x hx) heU
      have he1U : e.1 ∈ U x := fst_mem_of_mem_listArcs heU
      rcases mem_retUnion_arcs hf with ⟨x', hx', hfU⟩ | ⟨y, hy, hfZ⟩ | ⟨Q, hQ, hfQ⟩
      · exact hrowarc x' hx' x hx f hfU e heU (Or.inl hfe)
      · exfalso
        have he1Z : e.1 ∈ Z y := hfe ▸ fst_mem_of_mem_listArcs hfZ
        have := hcuniq x hx y hy e.1 he1U he1Z
        have hp : (U x).idxOf e.1 = pos x y := by rw [this]
        have := hposle x hx 1 y le_rfl ((hIcc y).1 hy).1 ((hIcc y).1 hy).2
        omega
      · exfalso
        have hQn : Q.Nodup := (hR.1.1 Q hQ).2
        have he1Q : e.1 ∈ Q := hfe ▸ fst_mem_of_mem_listArcs hfQ
        rcases (internallyDisjoint_iff hQn).1 (hRint Q hQ) e.1 he1Q (hgU x hx _ he1U) with hs | hen
        · obtain ⟨⟨aa, haa, hQaa⟩, -⟩ := hR.2 Q hQ
          have haae : aa = e.1 := StartsAt.unique hQaa hs
          subst haae
          obtain ⟨x'', hx'', hxa⟩ := mem_lastRowEnds.1 haa
          have hx''K : x'' ∈ Finset.Icc 1 K := (Finset.mem_filter.1 hx'').1
          have := rowEq x'' hx''K x hx _ (List.mem_of_getLast? hxa) he1U
          subst this
          exact Paper.Lib.Stage3b2.listArcs_fst_ne_last (hUn x'' hx''K) heU hxa
        · exact Paper.Lib.Stage3b2.listArcs_fst_ne_last hQn hfQ (hfe ▸ hen)
    · -- an arc after an arc after the last crossing is after the last crossing
      intro e _ f hf hef hκe
      obtain ⟨x, hx, heU, hb⟩ := hκe
      obtain ⟨x', hx', hfU, -⟩ := (hmemA f).1 hf
      have := rowEq x hx x' hx' _ (snd_mem_of_mem_listArcs heU) (hef ▸ fst_mem_of_mem_listArcs hfU)
      subst this
      obtain ⟨i, hi, h1, h2, hi1, hi2⟩ := idxOf_of_mem_listArcs (hUn x hx) heU
      refine ⟨x, hx, hfU, ?_⟩
      rw [← hef]; omega
    · intro e he
      obtain ⟨x, hx, heU, -⟩ := (hmemA e).1 he
      obtain ⟨i, hi, h1, h2, hi1, hi2⟩ := idxOf_of_mem_listArcs (hUn x hx) heU
      rw [hr x hx _ (fst_mem_of_mem_listArcs heU), hr x hx _ (snd_mem_of_mem_listArcs heU)]
      omega
    · intro e he
      obtain ⟨x, hx, heU, hab⟩ := (hmemA e).1 he
      obtain ⟨i, hi, h1, h2, hi1, hi2⟩ := idxOf_of_mem_listArcs (hUn x hx) heU
      rw [← h1, ← h2, hρidx x hx i (by omega), hρidx x hx (i + 1) hi]
      have h1lt' := h1lt x hx
      have hmeq : m x (i + 1) = m x i := by
        rw [hi1, hi2] at hab
        simp only [m]; split_ifs <;> omega
      simp only [hmeq]
    · intro v _ hnoA
      by_cases hon : onRow v
      · obtain ⟨x, hx, hvx⟩ := hon
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvx
        rw [hρidx x hx i hi]
        have h1lt' := h1lt x hx
        have hpred : i ≠ 0 → ((U x)[i - 1], (U x)[i]) ∈ A → False := fun h0 hA =>
          hnoA _ hA rfl
        have hidx : ∀ j (hj : j < (U x).length), (U x).idxOf (U x)[j] = j := fun j hj =>
          List.Nodup.idxOf_getElem (hUn x hx) j hj
        by_cases h0 : i = 0
        · subst h0; simp only [m, Nat.zero_le, ↓reduceIte]
        · by_cases ha : i ≤ pos x 1
          · exact absurd ((hmemA _).2 ⟨x, hx, pred_mem_listArcs hi h0, Or.inl (by
              simp only; rw [hidx i hi]; exact ha)⟩) (hpred h0)
          · by_cases hb : pos x K < i
            · exact absurd ((hmemA _).2 ⟨x, hx, pred_mem_listArcs hi h0, Or.inr (by
                simp only; rw [hidx (i - 1) (by omega)]; omega)⟩) (hpred h0)
            · have hmi : m x i = i := by simp only [m]; split_ifs <;> omega
              simp only [hmi]
      · exact hρoff v (fun x hx h => hon ⟨x, hx, h⟩)
  -- the new rows, columns and return paths
  have hT := transport_grid hld hps (F := retUnion K U Z R) (R := R) (π := π) ρ (fun x y => ρ (c x y)) hK1
    hqK hUp hUd hZp hZd
    (fun x hx y y' h1 h2 h3 => ⟨c x y, c x y', hcU x hx y ((hIcc y).2 ⟨h1, by omega⟩),
      hcZ x hx y ((hIcc y).2 ⟨h1, by omega⟩), hcU x hx y' ((hIcc y').2 ⟨by omega, h3⟩),
      hcZ x hx y' ((hIcc y').2 ⟨by omega, h3⟩), hprecU x hx y y' h1 h2 h3⟩)
    (fun y hy x x' h1 h2 h3 => ⟨c x y, c x' y, hcU x ((hIcc x).2 ⟨h1, by omega⟩) y hy,
      hcZ x ((hIcc x).2 ⟨h1, by omega⟩) y hy, hcU x' ((hIcc x').2 ⟨by omega, h3⟩) y hy,
      hcZ x' ((hIcc x').2 ⟨by omega, h3⟩) y hy, hprecZ y hy x x' h1 h2 h3⟩)
    hcolends hR hRc hRint hπ hρU hρoff
    (fun x hx => contig_map_of_index (hUn x hx) (m x) (hm_mono x hx) (hml x hx) (hρidx x hx))
    (fun y hy => contig_map_of_injOn (hZn y hy) (fun v hv w hw hvw => by
      by_cases hon : onRow v
      · obtain ⟨x, hx, hvx⟩ := hon
        have hwx : w ∈ U x := hρback x hx w (hvw ▸ hρU x hx v hvx)
        rw [hcuniq x hx y hy v hvx hv, hcuniq x hx y hy w hwx hw]
      · have hv' := hρoff v (fun x hx h => hon ⟨x, hx, h⟩)
        have hon' : ¬ onRow w := by
          rintro ⟨x, hx, hwx⟩
          exact hon ⟨x, hx, hρback x hx v (hvw.symm ▸ hρU x hx w hwx)⟩
        rw [hv', hρoff w (fun x hx h => hon' ⟨x, hx, h⟩)] at hvw
        exact hvw))
    (fun x hx y hy w hwU hwZ => by rw [hcuniq x hx y hy w hwU hwZ])
    (fun x hx y hy => ⟨c x y, hcU x hx y hy, hcZ x hx y hy⟩) hcne
  obtain ⟨hT1, hT2, hT3, -⟩ := hT
  rw [quotBy_retUnion] at hT1
  refine ⟨fun x => qlist ρ (U x), fun y => qlist ρ (Z y), R.image (qlist ρ), hT1, ⟨hT2, ?_⟩, hT3, ?_⟩
  · -- the new rows start on the first column and end on the last column
    intro x hx
    have hlen : 0 < (U x).length := by have := hposK x hx; omega
    have h1lt' := h1lt x hx
    obtain ⟨hl1, hρ1⟩ := hρcross x hx 1 h1K
    obtain ⟨hlK, hρK⟩ := hρcross x hx K hKK
    have hm1 : m x (pos x 1) = 0 := by simp only [m, le_refl, ↓reduceIte]
    have hmK : m x (pos x K) = pos x K := by simp only [m]; split_ifs <;> omega
    refine ⟨⟨ρ (c x 1), mem_qlist.2 ⟨c x 1, hcZ x hx 1 h1K, rfl⟩, ?_⟩,
      ⟨ρ (c x K), mem_qlist.2 ⟨c x K, hcZ x hx K hKK, rfl⟩, ?_⟩⟩
    · rw [StartsAt, head?_qlist, List.head?_eq_getElem?, List.getElem?_eq_getElem hlen,
        Option.map_some, hρidx x hx 0 hlen, hρ1]
      simp only [hm1, m, Nat.zero_le, ↓reduceIte]
    · rw [EndsAt, getLast?_qlist, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), Option.map_some, hρidx x hx _ (by omega), hρK]
      have hposK' := hposK x hx
      have hmL : m x ((U x).length - 1) = pos x K := by simp only [m]; split_ifs <;> omega
      simp only [hmL, hmK]
  · rw [← quotBy_retUnion]
    exact ⟨retUnion K U Z R, _, isSubgraph_refl _, hBC, isIso_refl _⟩

/-- Lines 9782-9789: "We first normalize the grid and the return linkage, working in the union of `Δ₀` and
of the paths of `𝓡`. We delete from each column the parts before its first and after its last meeting
with a row. Now we consider an arc `uv` of the common path of a row and a column. ... Thus, we can butterfly
contract `uv`. By repeating this, we contract every common path of a row and a column to a single vertex,
which we call the crossing of this row and this column."

After the deletion of the column parts (the trimmed column `Z_y` runs from the first vertex of its common
path with `U_1` to the last vertex of its common path with `U_K`; by (W3) it keeps every vertex that `Z_y`
shares with a row), every arc of a common path is the only arc entering its head
(`step_arc_contractible`). A common path is a subpath of its row and of its column: this is the claim
`def_s3_grid.cell_subpath` (line 8127, "By `obs:subpath`(i), every path `U_x ∩ Z_y` is a subpath of both
`U_x` and `Z_y`", stated after `def:s3-grid` for later use; it describes the common path as a digraph, and
the list is read off with Lib `eq_of_listGraph_eq`).
Contracting the arcs of all common paths, from the last arc of each path backwards (so that every arc is
still the only arc entering its head when its turn comes; `buttContracts_quotBy`), maps every common path
to its first vertex, the crossing. The images of the rows, the trimmed columns and the paths of `𝓡` form
a grid in crossing form with a return linkage of the same pairing (`transport_grid`). Tacit uses:
`def_s3_grid.cell_subpath` (above), `sec_prelim_digraphs.linkage_distinct_ends` and
`sec_prelim_digraphs.path_subgraph` (as in `step_contract_row_ends`), and `sec_prelim_digraphs.subpath_wd`
(the trimmed column `Z_y[a,b]` is a path from `a` to `b`; the common path `U_x[u,v]` starts at `u` and ends
at `v`). -/
theorem lem_close_grid.step_contract_common
    (harc : Paper.Statements.lem_close_grid.step_arc_contractible)
    (hcell : Paper.Statements.def_s3_grid.cell_subpath)
    (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_close_grid.step_contract_common := by
  intro k hk K hK V _ F U Z R π hin hπ
  classical
  have hin0 := hin
  obtain ⟨hgrid, hR, hRc, hRint⟩ := hin
  obtain ⟨hK1, ⟨hUp, hUd, hZp, hZd⟩, hW1, hW2, hW3⟩ := hgrid
  have hq16 : 16 ≤ 4 * k ^ 2 := by nlinarith
  have hqK : 2 * (4 * k ^ 2) < K := by nlinarith
  have hIcc : ∀ x, x ∈ Finset.Icc 1 K ↔ 1 ≤ x ∧ x ≤ K := fun x => Finset.mem_Icc
  have h1K : (1 : ℕ) ∈ Finset.Icc 1 K := (hIcc 1).2 ⟨le_rfl, hK1⟩
  have hKK : K ∈ Finset.Icc 1 K := (hIcc K).2 ⟨hK1, le_rfl⟩
  have : Nonempty V := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (IsPath.ne_nil (hUp 1 h1K))
    exact ⟨v⟩
  have rowEq : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ U x' → x = x' := by
    intro x hx x' hx' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hUd x hx x' hx' hne) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  have colEq : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, ∀ w, w ∈ Z y → w ∈ Z y' → y = y' := by
    intro y hy y' hy' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hZd y hy y' hy' hne) (List.mem_toFinset.2 h1) (List.mem_toFinset.2 h2)
  have hUn : ∀ x ∈ Finset.Icc 1 K, (U x).Nodup := fun x hx => (hUp x hx).2
  have hZn : ∀ y ∈ Finset.Icc 1 K, (Z y).Nodup := fun y hy => (hZp y hy).2
  have hW2' : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K → ∀ w, w ∈ U x → w ∈ Z y →
      ∀ w', w' ∈ U x → w' ∈ Z y' → Precedes (U x) w w' := fun x hx y y' h1 h2 h3 w hw hwy w' hw' hwy' =>
    (hW2 x hx y y' h1 h2 h3).2.2.2 w (mem_listGraph_verts.2 hwy) hw w' (mem_listGraph_verts.2 hwy') hw'
  have hW3' : ∀ y ∈ Finset.Icc 1 K, ∀ x x', 1 ≤ x → x < x' → x' ≤ K → ∀ w, w ∈ U x → w ∈ Z y →
      ∀ w', w' ∈ U x' → w' ∈ Z y → Precedes (Z y) w w' := fun y hy x x' h1 h2 h3 w hw hwy w' hw' hwy' =>
    (hW3 y hy x x' h1 h2 h3).2.2.2 w (mem_listGraph_verts.2 hw) hwy w' (mem_listGraph_verts.2 hw') hwy'
  -- the common paths of the rows and the columns
  let Y : ℕ → ℕ → List V := fun x y => Classical.epsilon (fun L : List V =>
    L ≠ [] ∧ L.Nodup ∧ listGraph L = (listGraph (U x)).inter (listGraph (Z y)))
  have hY : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, Y x y ≠ [] ∧ (Y x y).Nodup ∧
      listGraph (Y x y) = (listGraph (U x)).inter (listGraph (Z y)) :=
    fun x hx y hy => Classical.epsilon_spec (hW1 x hx y hy)
  have hmemY : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ v, v ∈ Y x y ↔ v ∈ U x ∧ v ∈ Z y := by
    intro x hx y hy v
    have h := congrArg Digraph.verts (hY x hx y hy).2.2
    rw [← mem_listGraph_verts, h]
    simp [Digraph.inter]
  have hYsubU : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
      (listGraph (Y x y)).IsSubgraph (listGraph (U x)) := by
    intro x hx y hy; rw [(hY x hx y hy).2.2]; exact inter_isSubgraph_left _ _
  have hYsubZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
      (listGraph (Y x y)).IsSubgraph (listGraph (Z y)) := by
    intro x hx y hy; rw [(hY x hx y hy).2.2]; exact inter_isSubgraph_right _ _
  let v0 : V := Classical.arbitrary V
  let a : ℕ → ℕ → V := fun x y => (Y x y).headD v0
  let b : ℕ → ℕ → V := fun x y => (Y x y).getLastD v0
  have haY : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, StartsAt (Y x y) (a x y) := by
    intro x hx y hy
    obtain ⟨u, l, hul⟩ := List.exists_cons_of_ne_nil (hY x hx y hy).1
    simp only [a, StartsAt, hul, List.headD_cons, List.head?_cons]
  have hbY : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, EndsAt (Y x y) (b x y) := by
    intro x hx y hy
    simp only [b, EndsAt, List.getLastD_eq_getLast?]
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 (hY x hx y hy).1)
    rw [hu]; rfl
  have haUZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, a x y ∈ U x ∧ a x y ∈ Z y :=
    fun x hx y hy => (hmemY x hx y hy _).1 (StartsAt.mem (haY x hx y hy))
  have hbUZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, b x y ∈ U x ∧ b x y ∈ Z y :=
    fun x hx y hy => (hmemY x hx y hy _).1 (EndsAt.mem (hbY x hx y hy))
  -- by `def_s3_grid.cell_subpath` (line 8127), a common path is a subpath of its row and of its column
  have hsubOf : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ (Q : List V) (u v : V), Q.Nodup →
      (u = v ∨ Precedes Q u v) → (listGraph (U x)).inter (listGraph (Z y)) = listGraph (subpath Q u v) →
      Y x y = subpath Q (a x y) (b x y) := by
    intro x hx y hy Q u v hQ huv hI
    have hYeq : Y x y = subpath Q u v :=
      eq_of_listGraph_eq (hY x hx y hy).2.1 ((subpath_sublist _ _ _).nodup hQ)
        ((hY x hx y hy).2.2.trans hI)
    have hu : u ∈ Q := by
      by_contra hu
      apply (hY x hx y hy).1
      rw [hYeq, subpath, List.idxOf_eq_length hu, List.drop_length, List.take_nil]
    have hau : a x y = u := StartsAt.unique (haY x hx y hy) (hYeq ▸ startsAt_subpath' hsw hQ hu huv)
    have hbv : b x y = v := EndsAt.unique (hbY x hx y hy) (hYeq ▸ endsAt_subpath' hsw hQ hu huv)
    rw [hau, hbv]; exact hYeq
  have hYU : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, Y x y = subpath (U x) (a x y) (b x y) := by
    intro x hx y hy
    obtain ⟨⟨u, v, huv, hI⟩, -, -⟩ := hcell V F (U x) (Z y) (hUp x hx) (hZp y hy) (hW1 x hx y hy)
    exact hsubOf x hx y hy (U x) u v (hUn x hx) huv hI
  have hYZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, Y x y = subpath (Z y) (a x y) (b x y) := by
    intro x hx y hy
    obtain ⟨-, ⟨u, v, huv, hI⟩, -⟩ := hcell V F (U x) (Z y) (hUp x hx) (hZp y hy) (hW1 x hx y hy)
    exact hsubOf x hx y hy (Z y) u v (hZn y hy) huv hI
  -- the columns, trimmed to the part from their first meeting with `U_1` to their last meeting with
  -- `U_K` (line 9783)
  have hidxY : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ Z y →
      (Z y).idxOf (a x y) ≤ (Z y).idxOf w ∧ (Z y).idxOf w ≤ (Z y).idxOf (b x y) := by
    intro x hx y hy w hw hwy
    have hwY : w ∈ Y x y := (hmemY x hx y hy w).2 ⟨hw, hwy⟩
    rw [hYZ x hx y hy, mem_subpath_iff (hZn y hy)] at hwY
    exact hwY.2
  let Zt : ℕ → List V := fun y => subpath (Z y) (a 1 y) (b K y)
  have hlo : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ Z y →
      (Z y).idxOf (a 1 y) ≤ (Z y).idxOf w := by
    intro y hy x hx w hw hwy
    rcases Nat.eq_or_lt_of_le ((hIcc x).1 hx).1 with h | h
    · subst h; exact (hidxY 1 hx y hy w hw hwy).1
    · exact (Precedes.idxOf_lt (hZn y hy) (hW3' y hy 1 x le_rfl h ((hIcc x).1 hx).2 _
        (haUZ 1 h1K y hy).1 (haUZ 1 h1K y hy).2 w hw hwy)).le
  have hhi : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ Z y →
      (Z y).idxOf w ≤ (Z y).idxOf (b K y) := by
    intro y hy x hx w hw hwy
    rcases Nat.eq_or_lt_of_le ((hIcc x).1 hx).2 with h | h
    · subst h; exact (hidxY x hx y hy w hw hwy).2
    · exact (Precedes.idxOf_lt (hZn y hy) (hW3' y hy x K ((hIcc x).1 hx).1 h le_rfl w hw hwy _
        (hbUZ K hKK y hy).1 (hbUZ K hKK y hy).2)).le
  have hZt_mem : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ Z y → w ∈ Zt y := by
    intro y hy x hx w hw hwy
    exact (mem_subpath_iff (hZn y hy)).2 ⟨hwy, hlo y hy x hx w hw hwy, hhi y hy x hx w hw hwy⟩
  have hZt_sub : ∀ y, ∀ w ∈ Zt y, w ∈ Z y := fun y w hw => mem_of_mem_subpath hw
  have hle : ∀ y ∈ Finset.Icc 1 K, (Z y).idxOf (a 1 y) ≤ (Z y).idxOf (b K y) := fun y hy =>
    hhi y hy 1 h1K _ (haUZ 1 h1K y hy).1 (haUZ 1 h1K y hy).2
  have hor : ∀ y ∈ Finset.Icc 1 K, a 1 y = b K y ∨ Precedes (Z y) (a 1 y) (b K y) := by
    intro y hy
    rcases Nat.eq_or_lt_of_le (hle y hy) with h | h
    · exact Or.inl ((List.idxOf_inj (haUZ 1 h1K y hy).2).1 h)
    · exact Or.inr ((precedes_iff_idxOf (hZn y hy)).2 ⟨(haUZ 1 h1K y hy).2, (hbUZ K hKK y hy).2, h⟩)
  have hZtne : ∀ y ∈ Finset.Icc 1 K, Zt y ≠ [] := fun y hy =>
    subpath_ne_nil (haUZ 1 h1K y hy).2 (hle y hy)
  have hZtn : ∀ y ∈ Finset.Icc 1 K, (Zt y).Nodup := fun y hy =>
    (subpath_sublist _ _ _).nodup (hZn y hy)
  -- the digraph after the deletion of the column parts
  have hrowsG : ∀ x ∈ Finset.Icc 1 K, (listGraph (U x)).IsSubgraph (gridUnion K U Zt) := fun x hx =>
    IsSubgraph.trans (isSubgraph_biUnion (f := fun x => listGraph (U x)) hx)
      (isSubgraph_union_left (Digraph.biUnion (Finset.Icc 1 K) (fun x => listGraph (U x)))
        (Digraph.biUnion (Finset.Icc 1 K) (fun y => listGraph (Zt y))))
  have hcolsG : ∀ y ∈ Finset.Icc 1 K, (listGraph (Zt y)).IsSubgraph (gridUnion K U Zt) := fun y hy =>
    IsSubgraph.trans (isSubgraph_biUnion (f := fun y => listGraph (Zt y)) hy)
      (isSubgraph_union_right (Digraph.biUnion (Finset.Icc 1 K) (fun x => listGraph (U x)))
        (Digraph.biUnion (Finset.Icc 1 K) (fun y => listGraph (Zt y))))
  have hgF₁ : (gridUnion K U Zt).IsSubgraph (retUnion K U Zt R) :=
    isSubgraph_union_left (gridUnion K U Zt) (linkGraph R)
  have hgrid_sub : (gridUnion K U Zt).IsSubgraph (gridUnion K U Z) := by
    refine union_isSubgraph (isSubgraph_union_left (Digraph.biUnion (Finset.Icc 1 K)
      (fun x => listGraph (U x))) (Digraph.biUnion (Finset.Icc 1 K) (fun y => listGraph (Z y)))) ?_
    refine biUnion_isSubgraph (fun y hy => IsSubgraph.trans
      (listGraph_isSubgraph_of_infix (subpath_infix _ _ _)) ?_)
    exact IsSubgraph.trans (isSubgraph_biUnion (f := fun y => listGraph (Z y)) hy)
      (isSubgraph_union_right (Digraph.biUnion (Finset.Icc 1 K) (fun x => listGraph (U x)))
        (Digraph.biUnion (Finset.Icc 1 K) (fun y => listGraph (Z y))))
  have hF₁sub : (retUnion K U Zt R).IsSubgraph (retUnion K U Z R) :=
    union_isSubgraph (IsSubgraph.trans hgrid_sub (isSubgraph_union_left (gridUnion K U Z) (linkGraph R)))
      (isSubgraph_union_right (gridUnion K U Z) (linkGraph R))
  have hUF₁ : ∀ x ∈ Finset.Icc 1 K, IsPath (retUnion K U Zt R) (U x) := fun x hx =>
    isPath_of_listGraph (IsPath.ne_nil (hUp x hx)) (hUn x hx) (IsSubgraph.trans (hrowsG x hx) hgF₁)
  have hZtF₁ : ∀ y ∈ Finset.Icc 1 K, IsPath (retUnion K U Zt R) (Zt y) := fun y hy =>
    isPath_of_listGraph (hZtne y hy) (hZtn y hy) (IsSubgraph.trans (hcolsG y hy) hgF₁)
  -- the map `ρ`: every common path goes to its first vertex
  let ρ : V → V := fun v =>
    if h : ∃ p : ℕ × ℕ, p.1 ∈ Finset.Icc 1 K ∧ p.2 ∈ Finset.Icc 1 K ∧ v ∈ U p.1 ∧ v ∈ Z p.2 then
      a (Classical.choose h).1 (Classical.choose h).2 else v
  have hρUZ : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ v, v ∈ U x → v ∈ Z y → ρ v = a x y := by
    intro x hx y hy v hv hvy
    have h : ∃ p : ℕ × ℕ, p.1 ∈ Finset.Icc 1 K ∧ p.2 ∈ Finset.Icc 1 K ∧ v ∈ U p.1 ∧ v ∈ Z p.2 :=
      ⟨(x, y), hx, hy, hv, hvy⟩
    obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec h
    have e1 := rowEq _ h1 x hx v h3 hv
    have e2 := colEq _ h2 y hy v h4 hvy
    show (if h : _ then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true h), e1, e2]
  have hρoff : ∀ v, (∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ¬ (v ∈ U x ∧ v ∈ Z y)) → ρ v = v := by
    intro v hv
    have h : ¬ ∃ p : ℕ × ℕ, p.1 ∈ Finset.Icc 1 K ∧ p.2 ∈ Finset.Icc 1 K ∧ v ∈ U p.1 ∧ v ∈ Z p.2 := by
      rintro ⟨p, h1, h2, h3, h4⟩; exact hv p.1 h1 p.2 h2 ⟨h3, h4⟩
    show (if h : _ then _ else _) = _
    rw [dite_eq_right_of_eq_false (eq_false h)]
  have hρU : ∀ x ∈ Finset.Icc 1 K, ∀ v ∈ U x, ρ v ∈ U x := by
    intro x hx v hv
    by_cases h : ∃ y ∈ Finset.Icc 1 K, v ∈ Z y
    · obtain ⟨y, hy, hvy⟩ := h
      rw [hρUZ x hx y hy v hv hvy]; exact (haUZ x hx y hy).1
    · rw [hρoff v (fun x' _ y hy hvv => h ⟨y, hy, hvv.2⟩)]; exact hv
  have hρid : ∀ v, (∀ x ∈ Finset.Icc 1 K, v ∉ U x) → ρ v = v := fun v hv =>
    hρoff v (fun x hx _ _ hvv => hv x hx hvv.1)
  -- the arcs to contract: the arcs of the common paths
  let A : Finset (V × V) :=
    (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).biUnion (fun p => (listArcs (Y p.1 p.2)).toFinset)
  have hmemA : ∀ e, e ∈ A ↔ ∃ x ∈ Finset.Icc 1 K, ∃ y ∈ Finset.Icc 1 K, e ∈ listArcs (Y x y) := by
    intro e
    simp only [A, Finset.mem_biUnion, Finset.mem_product, List.mem_toFinset]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩; exact ⟨x, hx, y, hy, he⟩
    · rintro ⟨x, hx, y, hy, he⟩; exact ⟨(x, y), ⟨hx, hy⟩, he⟩
  have hAU : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ e ∈ listArcs (Y x y), e ∈ listArcs (U x) := by
    intro x hx y hy e he
    rw [hYU x hx y hy] at he
    exact listArcs_subset_of_infix (subpath_infix _ _ _) he
  have hAin : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ e ∈ listArcs (Y x y),
      ∀ f ∈ (retUnion K U Z R).arcs, f.2 = e.2 → f = e := by
    intro x hx y hy e he f hf hfe
    have he' : (e.1, e.2) ∈ ((listGraph (U x)).inter (listGraph (Z y))).arcs := by
      rw [← (hY x hx y hy).2.2]
      exact mem_listGraph_arcs.2 ⟨he, ne_of_mem_listArcs_of_nodup (hY x hx y hy).2.1 he⟩
    exact (harc k hk K hK V F U Z R hin0 x hx y hy e.1 e.2 he').2.2 f hf hfe
  let onRow : V → Prop := fun v => ∃ x ∈ Finset.Icc 1 K, v ∈ U x
  let r : V → ℕ := fun v => if h : onRow v then (U (Classical.choose h)).idxOf v else 0
  have hr : ∀ x ∈ Finset.Icc 1 K, ∀ v ∈ U x, r v = (U x).idxOf v := by
    intro x hx v hv
    have hon : onRow v := ⟨x, hx, hv⟩
    have hch := Classical.choose_spec hon
    have hcx : Classical.choose hon = x := rowEq _ hch.1 x hx _ hch.2 hv
    show (if h : onRow v then _ else _) = _
    rw [dite_eq_left_of_eq_true (eq_true hon)]
    simp only [hcx]
  have hBC : ButterflyContracts (retUnion K U Zt R) (quotBy (retUnion K U Zt R) ρ) := by
    refine buttContracts_quotBy (fun _ => True) r ρ A.card (retUnion K U Zt R) A rfl ?_
      (fun _ _ hk => absurd trivial hk) ?_ ?_ (fun _ _ hk => absurd trivial hk)
      (fun _ _ _ _ _ _ => trivial) ?_ ?_ ?_
    · intro e he
      obtain ⟨x, hx, y, hy, he⟩ := (hmemA e).1 he
      exact mem_retUnion_arcs_of_row hx (hUn x hx) (hAU x hx y hy e he)
    · intro e he f hf hef
      obtain ⟨x, hx, y, hy, he'⟩ := (hmemA e).1 he
      obtain ⟨x', hx', y', hy', hf'⟩ := (hmemA f).1 hf
      exact (hAin x hx y hy e he' f
        (hF₁sub.2 (mem_retUnion_arcs_of_row hx' (hUn x' hx') (hAU x' hx' y' hy' f hf'))) hef.symm).symm
    · intro e he _ f hf hfe
      obtain ⟨x, hx, y, hy, he'⟩ := (hmemA e).1 he
      exact hAin x hx y hy e he' f (hF₁sub.2 hf) hfe
    · intro e he
      obtain ⟨x, hx, y, hy, he'⟩ := (hmemA e).1 he
      have heU := hAU x hx y hy e he'
      obtain ⟨i, hi, h1, h2, hi1, hi2⟩ := idxOf_of_mem_listArcs (hUn x hx) heU
      rw [hr x hx _ (fst_mem_of_mem_listArcs heU), hr x hx _ (snd_mem_of_mem_listArcs heU)]
      omega
    · intro e he
      obtain ⟨x, hx, y, hy, he'⟩ := (hmemA e).1 he
      have h1 := (hmemY x hx y hy _).1 (fst_mem_of_mem_listArcs he')
      have h2 := (hmemY x hx y hy _).1 (snd_mem_of_mem_listArcs he')
      rw [hρUZ x hx y hy _ h1.1 h1.2, hρUZ x hx y hy _ h2.1 h2.2]
    · intro v _ hnoA
      by_cases h : ∃ x ∈ Finset.Icc 1 K, ∃ y ∈ Finset.Icc 1 K, v ∈ U x ∧ v ∈ Z y
      · obtain ⟨x, hx, y, hy, hv, hvy⟩ := h
        rw [hρUZ x hx y hy v hv hvy]
        have hvY := (hmemY x hx y hy v).2 ⟨hv, hvy⟩
        obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvY
        by_cases h0 : i = 0
        · subst h0
          have := haY x hx y hy
          rw [StartsAt, List.head?_eq_getElem?, List.getElem?_eq_getElem hi, hvi] at this
          exact (Option.some_injective _ this).symm
        · exfalso
          have hp := pred_mem_listArcs hi h0
          rw [hvi] at hp
          exact hnoA _ ((hmemA _).2 ⟨x, hx, y, hy, hp⟩) rfl
      · exact hρoff v (fun x hx y hy hvv => h ⟨x, hx, y, hy, hvv⟩)
  -- contiguity of the images along the rows and the trimmed columns
  have hcontU : ∀ x ∈ Finset.Icc 1 K, Contig ((U x).map ρ) := by
    intro x hx
    apply contig_of_getElem
    intro i j k hi hj hk hij hjk he
    simp only [List.length_map] at hi hj hk
    simp only [List.getElem_map] at he ⊢
    have hiU : (U x)[i] ∈ U x := List.getElem_mem _
    have hkU : (U x)[k] ∈ U x := List.getElem_mem _
    by_cases hcol : ∃ y ∈ Finset.Icc 1 K, (U x)[i] ∈ Z y
    · obtain ⟨y, hy, hiZ⟩ := hcol
      rw [hρUZ x hx y hy _ hiU hiZ] at he ⊢
      have hkZ : (U x)[k] ∈ Z y := by
        by_cases hcol' : ∃ y' ∈ Finset.Icc 1 K, (U x)[k] ∈ Z y'
        · obtain ⟨y', hy', hkZ'⟩ := hcol'
          rw [hρUZ x hx y' hy' _ hkU hkZ'] at he
          have := colEq y hy y' hy' _ (haUZ x hx y hy).2 (he ▸ (haUZ x hx y' hy').2)
          rwa [this]
        · rw [hρoff _ (fun x' _ y' hy' hh => hcol' ⟨y', hy', hh.2⟩)] at he
          rw [← he]; exact (haUZ x hx y hy).2
      have h1 : (U x)[i] ∈ subpath (U x) (a x y) (b x y) := by
        rw [← hYU x hx y hy]; exact (hmemY x hx y hy _).2 ⟨hiU, hiZ⟩
      have h2 : (U x)[k] ∈ subpath (U x) (a x y) (b x y) := by
        rw [← hYU x hx y hy]; exact (hmemY x hx y hy _).2 ⟨hkU, hkZ⟩
      have h3 := mem_subpath_of_between (hUn x hx) (List.infix_refl _) hi hj hk hij hjk h1 h2
      rw [← hYU x hx y hy, hmemY x hx y hy] at h3
      exact hρUZ x hx y hy _ h3.1 h3.2
    · rw [hρoff _ (fun x' _ y hy hh => hcol ⟨y, hy, hh.2⟩)] at he
      have hk' : ¬ ∃ y ∈ Finset.Icc 1 K, (U x)[k] ∈ Z y := by
        rintro ⟨y', hy', hkZ'⟩
        rw [hρUZ x hx y' hy' _ hkU hkZ'] at he
        exact hcol ⟨y', hy', he ▸ (haUZ x hx y' hy').2⟩
      rw [hρoff _ (fun x' _ y hy hh => hk' ⟨y, hy, hh.2⟩)] at he
      have hik : i = k := (List.Nodup.getElem_inj_iff (hUn x hx)).1 he
      have : j = i := by omega
      subst this; rfl
  have hcontZ : ∀ y ∈ Finset.Icc 1 K, Contig ((Zt y).map ρ) := by
    intro y hy
    apply contig_of_getElem
    intro i j k hi hj hk hij hjk he
    simp only [List.length_map] at hi hj hk
    simp only [List.getElem_map] at he ⊢
    have hiZ : (Zt y)[i] ∈ Z y := hZt_sub y _ (List.getElem_mem _)
    have hkZ : (Zt y)[k] ∈ Z y := hZt_sub y _ (List.getElem_mem _)
    by_cases hrow : ∃ x ∈ Finset.Icc 1 K, (Zt y)[i] ∈ U x
    · obtain ⟨x, hx, hiU⟩ := hrow
      rw [hρUZ x hx y hy _ hiU hiZ] at he ⊢
      have hkU : (Zt y)[k] ∈ U x := by
        by_cases hrow' : ∃ x' ∈ Finset.Icc 1 K, (Zt y)[k] ∈ U x'
        · obtain ⟨x', hx', hkU'⟩ := hrow'
          rw [hρUZ x' hx' y hy _ hkU' hkZ] at he
          have := rowEq x hx x' hx' _ (haUZ x hx y hy).1 (he ▸ (haUZ x' hx' y hy).1)
          rwa [this]
        · rw [hρoff _ (fun x' hx' _ _ hh => hrow' ⟨x', hx', hh.1⟩)] at he
          rw [← he]; exact (haUZ x hx y hy).1
      have h1 : (Zt y)[i] ∈ subpath (Z y) (a x y) (b x y) := by
        rw [← hYZ x hx y hy]; exact (hmemY x hx y hy _).2 ⟨hiU, hiZ⟩
      have h2 : (Zt y)[k] ∈ subpath (Z y) (a x y) (b x y) := by
        rw [← hYZ x hx y hy]; exact (hmemY x hx y hy _).2 ⟨hkU, hkZ⟩
      have h3 := mem_subpath_of_between (hZn y hy) (subpath_infix _ _ _) hi hj hk hij hjk h1 h2
      rw [← hYZ x hx y hy, hmemY x hx y hy] at h3
      exact hρUZ x hx y hy _ h3.1 h3.2
    · rw [hρoff _ (fun x hx _ _ hh => hrow ⟨x, hx, hh.1⟩)] at he
      have hk' : ¬ ∃ x ∈ Finset.Icc 1 K, (Zt y)[k] ∈ U x := by
        rintro ⟨x', hx', hkU'⟩
        rw [hρUZ x' hx' y hy _ hkU' hkZ] at he
        exact hrow ⟨x', hx', he ▸ (haUZ x' hx' y hy).1⟩
      rw [hρoff _ (fun x hx _ _ hh => hk' ⟨x, hx, hh.1⟩)] at he
      have hik : i = k := (List.Nodup.getElem_inj_iff (hZtn y hy)).1 he
      have : j = i := by omega
      subst this; rfl
  -- the new rows, columns and return paths
  have hT := transport_grid hld hps (F := retUnion K U Zt R) (U := U) (Z := Zt) (R := R) (π := π) ρ a hK1 hqK
    hUF₁ hUd hZtF₁
    (fun y hy y' hy' hne => Finset.disjoint_of_subset_left
      (fun w hw => List.mem_toFinset.2 (hZt_sub y w (List.mem_toFinset.1 hw)))
      (Finset.disjoint_of_subset_right
        (fun w hw => List.mem_toFinset.2 (hZt_sub y' w (List.mem_toFinset.1 hw))) (hZd y hy y' hy' hne)))
    (fun x hx y y' h1 h2 h3 => by
      have hy : y ∈ Finset.Icc 1 K := (hIcc y).2 ⟨h1, by omega⟩
      have hy' : y' ∈ Finset.Icc 1 K := (hIcc y').2 ⟨by omega, h3⟩
      exact ⟨a x y, a x y', (haUZ x hx y hy).1,
        hZt_mem y hy x hx _ (haUZ x hx y hy).1 (haUZ x hx y hy).2, (haUZ x hx y' hy').1,
        hZt_mem y' hy' x hx _ (haUZ x hx y' hy').1 (haUZ x hx y' hy').2,
        hW2' x hx y y' h1 h2 h3 _ (haUZ x hx y hy).1 (haUZ x hx y hy).2 _ (haUZ x hx y' hy').1
          (haUZ x hx y' hy').2⟩)
    (fun y hy x x' h1 h2 h3 => by
      have hx : x ∈ Finset.Icc 1 K := (hIcc x).2 ⟨h1, by omega⟩
      have hx' : x' ∈ Finset.Icc 1 K := (hIcc x').2 ⟨by omega, h3⟩
      have hm1 := hZt_mem y hy x hx _ (haUZ x hx y hy).1 (haUZ x hx y hy).2
      have hm2 := hZt_mem y hy x' hx' _ (haUZ x' hx' y hy).1 (haUZ x' hx' y hy).2
      exact ⟨a x y, a x' y, (haUZ x hx y hy).1, hm1, (haUZ x' hx' y hy).1, hm2,
        (precedes_iff_of_infix (hZn y hy) (subpath_infix _ _ _) hm1 hm2).2
          (hW3' y hy x x' h1 h2 h3 _ (haUZ x hx y hy).1 (haUZ x hx y hy).2 _ (haUZ x' hx' y hy).1
            (haUZ x' hx' y hy).2)⟩)
    (fun y hy => ⟨⟨a 1 y, (haUZ 1 h1K y hy).1, startsAt_subpath' hsw (hZn y hy) (haUZ 1 h1K y hy).2
        (hor y hy)⟩,
      ⟨b K y, (hbUZ K hKK y hy).1, endsAt_subpath' hsw (hZn y hy) (haUZ 1 h1K y hy).2 (hor y hy)⟩⟩)
    ⟨⟨fun Q hQ => isPath_of_listGraph (IsPath.ne_nil (hR.1.1 Q hQ)) (hR.1.1 Q hQ).2
        (IsSubgraph.trans (listGraph_isSubgraph_linkGraph hQ)
          (isSubgraph_union_right (gridUnion K U Zt) (linkGraph R))), hR.1.2⟩, hR.2⟩
    hRc (fun Q hQ => InternallyDisjoint.mono (hRint Q hQ) hgrid_sub) hπ hρU hρid hcontU hcontZ
    (fun x hx y hy w hw hwy => hρUZ x hx y hy w hw (hZt_sub y w hwy))
    (fun x hx y hy => ⟨a x y, (haUZ x hx y hy).1,
      hZt_mem y hy x hx _ (haUZ x hx y hy).1 (haUZ x hx y hy).2⟩)
    (fun x hx y hy y' hy' hne heq => hne (colEq y hy y' hy' _ (haUZ x hx y hy).2
      (heq ▸ (haUZ x hx y' hy').2)))
  obtain ⟨hT1, hT2, hT3, -⟩ := hT
  rw [quotBy_retUnion] at hT1
  refine ⟨fun x => qlist ρ (U x), fun y => qlist ρ (Zt y), R.image (qlist ρ), hT1, hT2, hT3, ?_⟩
  rw [← quotBy_retUnion]
  exact ⟨retUnion K U Zt R, _, hF₁sub, hBC, isIso_refl _⟩

end Paper.Proofs
