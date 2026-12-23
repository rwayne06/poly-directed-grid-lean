import Paper.Checks.Stage3bSetting
import Paper.Checks.Stage3bGrid
import Paper.Checks.LibCopy

/-!
# Non-vacuity checks for the proof of `thm:stage3`: a rooted acyclic grid of size `44` and a return
linkage in the complete bipartite cycle

For `k = 2` (`K = 11k² = 44`, `q = 4k² = 16`), in the cycle `hD N (L + 1)` of
`Paper.Checks.Stage3bInst` (width `N ≥ 44`, clusters `S_0, …, S_L`, `L ≥ 45 · 44`):

* the rows `cU L x` (`x ∈ [44]`) are the references through `S_1, …, S_L`;
* the column `Z_y` (`cZ (colStart y)`) runs diagonally through the clusters `o, …, o + 44`
  (`o = 45(y-1) + 1`): `b_{o,1} a_{o+1,1} b_{o+1,2} a_{o+2,2} ⋯ b_{o+43,44} a_{o+44,44}`, so that it
  meets the row `U_x` in the joining arc `b_{o+x-1,x} a_{o+x,x}`;
* the return path from the end `b_{L,x'}` of the row `U_{x'}` (`x' ∈ [29,44]`) to the start `a_{1,x'-28}`
  of the row `U_{x'-28}` uses the return linkage, an arc of `S_0` and the joining linkage `𝓟_0`.
-/

namespace Paper.Checks

open Paper.Defs S3bAux S3bGrid

namespace S3bCyc

/-- The row `U_x`: the reference with label `x` through `S_1, …, S_L`. -/
def cU (L x : ℕ) : List SV := (List.range (2 * L)).map (fun k => (k / 2 + 1, k % 2, x))

/-- The diagonal column starting at `b_{o,1}` and ending at `a_{o+44,44}`. -/
def cZ (o : ℕ) : List SV := (List.range (2 * 44)).map (fun k => (o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1))

/-- The first cluster of the column `Z_y`. -/
def colStart (y : ℕ) : ℕ := 45 * (y - 1) + 1

theorem mem_cU {L x a t c : ℕ} : (a, t, c) ∈ cU L x ↔ c = x ∧ 1 ≤ a ∧ a ≤ L ∧ t ≤ 1 := by
  simp only [cU, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨2 * (a - 1) + t, by omega, by omega, by omega, h1.symm⟩

theorem mem_cZ {o a t c : ℕ} :
    (a, t, c) ∈ cZ o ↔ 1 ≤ c ∧ c ≤ 44 ∧ ((t = 1 ∧ a + 1 = o + c) ∨ (t = 0 ∧ a = o + c)) := by
  simp only [cZ, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
    · exact ⟨2 * (c - 1), by omega, by omega, by omega, by omega⟩
    · exact ⟨2 * c - 1, by omega, by omega, by omega, by omega⟩

theorem cU_arcs {L x : ℕ} {e : SV × SV} :
    e ∈ (listGraph (cU L x)).arcs ↔
      ∃ k, k + 1 < 2 * L ∧ e = ((k / 2 + 1, k % 2, x), ((k + 1) / 2 + 1, (k + 1) % 2, x)) :=
  mem_listGraph_map_range_arcs (f := fun k => (k / 2 + 1, k % 2, x))
    (fun k => by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ _; omega)

theorem cZ_arcs {o : ℕ} {e : SV × SV} :
    e ∈ (listGraph (cZ o)).arcs ↔
      ∃ k, k + 1 < 2 * 44 ∧ e = ((o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1),
        (o + (k + 1 + 1) / 2, (k + 1 + 1) % 2, (k + 1) / 2 + 1)) :=
  mem_listGraph_map_range_arcs (f := fun k => (o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1))
    (fun k => by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ _; omega)

theorem cU_nodup (L x : ℕ) : (cU L x).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem cZ_nodup (o : ℕ) : (cZ o).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem cross_ne (o x : ℕ) : ((o + x - 1, 1, x) : SV) ≠ (o + x, 0, x) := by simp

theorem c_inter_verts {L o x : ℕ} (ho : 1 ≤ o) (hoL : o + 44 ≤ L) (hx : 1 ≤ x ∧ x ≤ 44) (v : SV) :
    (v ∈ cU L x ∧ v ∈ cZ o) ↔ v ∈ [(o + x - 1, 1, x), (o + x, 0, x)] := by
  obtain ⟨a, t, c⟩ := v
  rw [mem_cU, mem_cZ]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

theorem c_inter_arcs {L o x : ℕ} (ho : 1 ≤ o) (hoL : o + 44 ≤ L) (hx : 1 ≤ x ∧ x ≤ 44) (e : SV × SV) :
    (e ∈ (listGraph (cU L x)).arcs ∧ e ∈ (listGraph (cZ o)).arcs) ↔
      e = ((o + x - 1, 1, x), (o + x, 0, x)) := by
  rw [cU_arcs, cZ_arcs]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, ⟨m, hm, h⟩⟩
    simp only [Prod.mk.injEq, and_true] at h ⊢
    omega
  · rintro rfl
    refine ⟨⟨2 * (o + x - 2) + 1, by omega, ?_⟩, ⟨2 * (x - 1), by omega, ?_⟩⟩ <;>
      simp only [Prod.mk.injEq, and_true] <;> omega

theorem c_inter_UZ {L o x : ℕ} (ho : 1 ≤ o) (hoL : o + 44 ≤ L) (hx : 1 ≤ x ∧ x ≤ 44) :
    (listGraph (cU L x)).inter (listGraph (cZ o)) = listGraph [(o + x - 1, 1, x), (o + x, 0, x)] := by
  apply Paper.Lib.Digraph.ext'
  · ext v
    show v ∈ (cU L x).toFinset ∩ (cZ o).toFinset ↔ v ∈ [(o + x - 1, 1, x), (o + x, 0, x)].toFinset
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset]
    exact c_inter_verts ho hoL hx v
  · rw [listGraph_pair_arcs (cross_ne o x)]
    ext e
    rw [Finset.mem_singleton]
    exact Finset.mem_inter.trans (c_inter_arcs ho hoL hx e)

theorem c_inter_ZU {L o x : ℕ} (ho : 1 ≤ o) (hoL : o + 44 ≤ L) (hx : 1 ≤ x ∧ x ≤ 44) :
    (listGraph (cZ o)).inter (listGraph (cU L x)) = listGraph [(o + x - 1, 1, x), (o + x, 0, x)] := by
  apply Paper.Lib.Digraph.ext'
  · ext v
    show v ∈ (cZ o).toFinset ∩ (cU L x).toFinset ↔ v ∈ [(o + x - 1, 1, x), (o + x, 0, x)].toFinset
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, and_comm]
    exact c_inter_verts ho hoL hx v
  · rw [listGraph_pair_arcs (cross_ne o x)]
    ext e
    rw [Finset.mem_singleton]
    exact Finset.mem_inter.trans (and_comm.trans (c_inter_arcs ho hoL hx e))

theorem cU_getElem? {L x k : ℕ} (hk : k < 2 * L) : (cU L x)[k]? = some (k / 2 + 1, k % 2, x) :=
  getElem?_map_range (f := fun k => (k / 2 + 1, k % 2, x)) hk

theorem cZ_getElem? {o k : ℕ} (hk : k < 2 * 44) :
    (cZ o)[k]? = some (o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1) :=
  getElem?_map_range (f := fun k => (o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1)) hk

theorem cU_startsAt {L x : ℕ} (hL : 1 ≤ L) : StartsAt (cU L x) (1, 0, x) := by
  have := startsAt_map_range (n := 2 * L) (f := fun k => (k / 2 + 1, k % 2, x)) (by omega)
  exact this

theorem cU_endsAt {L x : ℕ} (hL : 1 ≤ L) : EndsAt (cU L x) (L, 1, x) := by
  have := endsAt_map_range (n := 2 * L) (f := fun k => (k / 2 + 1, k % 2, x)) (by omega)
  have e1 : (2 * L - 1) / 2 + 1 = L := by omega
  have e2 : (2 * L - 1) % 2 = 1 := by omega
  simp only [e1, e2] at this
  exact this

section Instance

variable {N L : ℕ}

theorem cU_isPath (hN : 44 ≤ N) (hL : 1 ≤ L) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ 44) :
    IsPath ((hData N (L + 1)).part 1 L) (cU L x) := by
  refine ⟨isWalk_map_range (by omega) (fun k hk => ?_) (fun k hk => ?_), cU_nodup L x⟩
  · exact part_verts_of_cluster (i := k / 2 + 1) ⟨by omega, by omega⟩ (mem_hS_verts.2 ⟨rfl, by omega, by omega, by omega⟩)
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · have e1 : 2 * j / 2 = j := by omega
      have e2 : 2 * j % 2 = 0 := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp only [e1, e2, e3, e4]
      exact part_arcs_of_cluster (i := j + 1) ⟨by omega, by omega⟩ (mem_hS_arcs.2 (by omega))
    · have e1 : (2 * j + 1) / 2 = j := by omega
      have e2 : (2 * j + 1) % 2 = 1 := by omega
      have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e4 : (2 * j + 1 + 1) % 2 = 0 := by omega
      simp only [e1, e2, e3, e4]
      have := part_arcs_of_join (N := N) (n := L + 1) (g := 1) (h := L) (i := j + 1) (c := x)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rwa [hNext_of_lt (by omega)] at this

theorem cZ_isPath (hN : 44 ≤ N) {o : ℕ} (ho : 1 ≤ o) (hoL : o + 44 ≤ L) :
    IsPath ((hData N (L + 1)).part 1 L) (cZ o) := by
  refine ⟨isWalk_map_range (by omega) (fun k hk => ?_) (fun k hk => ?_), cZ_nodup o⟩
  · exact part_verts_of_cluster (i := o + (k + 1) / 2) ⟨by omega, by omega⟩
      (mem_hS_verts.2 ⟨rfl, by omega, by omega, by omega⟩)
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · have e1 : (2 * j + 1) / 2 = j := by omega
      have e2 : (2 * j + 1) % 2 = 1 := by omega
      have e3 : 2 * j / 2 = j := by omega
      have e4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e5 : (2 * j + 1 + 1) % 2 = 0 := by omega
      simp only [e1, e2, e3, e4, e5]
      have := part_arcs_of_join (N := N) (n := L + 1) (g := 1) (h := L) (i := o + j) (c := j + 1)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rwa [hNext_of_lt (by omega), show o + j + 1 = o + (j + 1) by ring] at this
    · have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      have e4 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
      have e5 : (2 * j + 1 + 1 + 1) % 2 = 1 := by omega
      simp only [e1, e2, e3, e4, e5]
      exact part_arcs_of_cluster (i := o + (j + 1)) ⟨by omega, by omega⟩ (mem_hS_arcs.2 (by omega))

theorem colStart_bounds {L y : ℕ} (hL : 45 * 44 ≤ L) (hy : 1 ≤ y ∧ y ≤ 44) :
    1 ≤ colStart y ∧ colStart y + 44 ≤ L := by
  unfold colStart; omega

/-- The rows `cU L x` and the columns `cZ (colStart y)` form an acyclic grid of size `44` in
`D_{1,L}`. -/
theorem cGrid (hN : 44 ≤ N) (hL : 45 * 44 ≤ L) :
    IsAcyclicGrid ((hData N (L + 1)).part 1 L) 44 (cU L) (fun y => cZ (colStart y)) := by
  refine ⟨by norm_num, ⟨fun x hx => cU_isPath hN (by omega) (Finset.mem_Icc.1 hx), ?_,
    fun y hy => cZ_isPath hN (colStart_bounds hL (Finset.mem_Icc.1 hy)).1
      (colStart_bounds hL (Finset.mem_Icc.1 hy)).2, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ x' _ hxx'
    rw [Finset.disjoint_left]
    rintro ⟨a, b, t⟩ h h'
    rw [List.mem_toFinset, mem_cU] at h h'
    omega
  · intro y hy y' hy' hyy'
    have := Finset.mem_Icc.1 hy
    have := Finset.mem_Icc.1 hy'
    rw [Finset.disjoint_left]
    rintro ⟨a, t, c⟩ h h'
    simp only [List.mem_toFinset, mem_cZ, colStart] at h h'
    omega
  · intro x hx y hy
    have hb := colStart_bounds hL (Finset.mem_Icc.1 hy)
    show IsPathDigraph ((listGraph (cU L x)).inter (listGraph (cZ (colStart y))))
    rw [c_inter_UZ hb.1 hb.2 (Finset.mem_Icc.1 hx)]
    exact isPathDigraph_listGraph (by simp) (by simp)
  · intro x hx y y' hy hyy' hy'
    have hx' := Finset.mem_Icc.1 hx
    have hb := colStart_bounds hL ⟨hy, by omega⟩
    have hb' := colStart_bounds hL ⟨by omega, hy'⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show IsPathDigraph ((listGraph (cZ (colStart y))).inter (listGraph (cU L x)))
      rw [c_inter_ZU hb.1 hb.2 hx']; exact isPathDigraph_listGraph (by simp) (by simp)
    · show IsPathDigraph ((listGraph (cZ (colStart y'))).inter (listGraph (cU L x)))
      rw [c_inter_ZU hb'.1 hb'.2 hx']; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [Finset.disjoint_left]
      rintro ⟨a, t, c⟩ h h'
      simp only [Finset.mem_inter, Paper.Lib.listGraph_verts, List.mem_toFinset, mem_cU, mem_cZ,
        colStart] at h h'
      omega
    · rintro ⟨a, t, c⟩ hu hu' ⟨a', t', c'⟩ hv hv'
      simp only [Paper.Lib.listGraph_verts, List.mem_toFinset, mem_cZ, colStart] at hu hv
      rw [mem_cU] at hu' hv'
      refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, 2 * (a - 1) + t, 2 * (a' - 1) + t',
        by omega, ?_, ?_⟩
      · rw [cU_getElem? (k := 2 * (a - 1) + t) (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega
      · rw [cU_getElem? (k := 2 * (a' - 1) + t') (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega
  · intro y hy x x' hx hxx' hx'
    have hb := colStart_bounds hL (Finset.mem_Icc.1 hy)
    refine ⟨?_, ?_, ?_, ?_⟩
    · show IsPathDigraph ((listGraph (cU L x)).inter (listGraph (cZ (colStart y))))
      rw [c_inter_UZ hb.1 hb.2 ⟨hx, by omega⟩]; exact isPathDigraph_listGraph (by simp) (by simp)
    · show IsPathDigraph ((listGraph (cU L x')).inter (listGraph (cZ (colStart y))))
      rw [c_inter_UZ hb.1 hb.2 ⟨by omega, hx'⟩]; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [Finset.disjoint_left]
      rintro ⟨a, t, c⟩ h h'
      simp only [Finset.mem_inter, Paper.Lib.listGraph_verts, List.mem_toFinset, mem_cU] at h h'
      omega
    · rintro ⟨a, t, c⟩ hu hu' ⟨a', t', c'⟩ hv hv'
      simp only [Paper.Lib.listGraph_verts, List.mem_toFinset, mem_cU] at hu hv
      rw [mem_cZ] at hu' hv'
      refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, 2 * (c - 1) + 1 - t, 2 * (c' - 1) + 1 - t',
        by omega, ?_, ?_⟩
      · rw [cZ_getElem? (k := 2 * (c - 1) + 1 - t) (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega
      · rw [cZ_getElem? (k := 2 * (c' - 1) + 1 - t') (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega

/-- The grid is rooted in the path `S_1, …, S_L`. -/
theorem cRooted (hN : 44 ≤ N) (hL : 45 * 44 ≤ L) :
    IsRootedIn (hData N (L + 1)) 1 L 44 (cU L) (fun y => cZ (colStart y)) := by
  refine ⟨Paper.Lib.union_isSubgraph (Paper.Lib.biUnion_isSubgraph fun x hx =>
      Paper.Checks.LibCopy.IsPath.listGraph_isSubgraph (cU_isPath hN (by omega) (Finset.mem_Icc.1 hx)))
    (Paper.Lib.biUnion_isSubgraph fun y hy =>
      Paper.Checks.LibCopy.IsPath.listGraph_isSubgraph (cZ_isPath hN (colStart_bounds hL (Finset.mem_Icc.1 hy)).1
        (colStart_bounds hL (Finset.mem_Icc.1 hy)).2)), fun x hx => ?_⟩
  have hx' := Finset.mem_Icc.1 hx
  refine ⟨⟨(1, 0, x), ?_, cU_startsAt (by omega)⟩, ⟨(L, 1, x), ?_, cU_endsAt (by omega)⟩⟩
  · show (1, 0, x) ∈ hA N 1
    rw [mem_hA]; omega
  · show (L, 1, x) ∈ hB N L
    rw [mem_hB]; omega

/-- The return path from the end of the row `U_{x'}` to the start of the row `U_{x'-28}`. -/
def cRet (L x : ℕ) : List SV := [(L, 1, x), (0, 0, x), (0, 1, x - 28), (1, 0, x - 28)]

/-- The return linkage: the paths `cRet L x'` for the last `16` rows `x' ∈ [29, 44]`. -/
def cR (L : ℕ) : Finset (List SV) := (retRows 44 16).image (cRet L)

theorem mem_retRows_44 {x : ℕ} : x ∈ retRows 44 16 ↔ 29 ≤ x ∧ x ≤ 44 := by
  simp only [retRows, Finset.mem_filter, Finset.mem_Icc]; omega

theorem cRet_isPath (hN : 44 ≤ N) (hL : 45 * 44 ≤ L) {x : ℕ} (hx : 29 ≤ x ∧ x ≤ 44) :
    IsPath (stage3CycleUnion (hData N (L + 1)) (L + 1)) (cRet L x) := by
  have a1 : ((L, 1, x), (0, 0, x)) ∈ (hD N (L + 1)).arcs := by
    have := (hP_isPath_hD (N := N) (n := L + 1) (i := L) (c := x) (by omega) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1.2.2
    rw [show hNext (L + 1) L = 0 by simp [hNext]] at this
    simpa [List.isChain_pair] using this
  have a2 : ((0, 0, x), (0, 1, x - 28)) ∈ (hD N (L + 1)).arcs :=
    (hS_isSubgraph_hD (N := N) (n := L + 1) (i := 0) (by omega)).2 (mem_hS_arcs.2 (by omega))
  have a3 : ((0, 1, x - 28), (1, 0, x - 28)) ∈ (hD N (L + 1)).arcs := by
    have := (hP_isPath_hD (N := N) (n := L + 1) (i := 0) (c := x - 28) (by omega)
      (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).1.2.2
    rw [hNext_of_lt (by omega)] at this
    simpa [List.isChain_pair] using this
  refine ⟨⟨by simp [cRet], ?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [cRet, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ((hD N (L + 1)).arcs_sub _ a1).1
    · exact ((hD N (L + 1)).arcs_sub _ a2).1
    · exact ((hD N (L + 1)).arcs_sub _ a3).1
    · exact ((hD N (L + 1)).arcs_sub _ a3).2
  · simp only [cRet, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨a1, a2, a3⟩
  · simp only [cRet, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, Prod.mk.injEq, not_and, not_or, true_implies, not_false_eq_true]
    omega

theorem cR_linkage (hN : 44 ≤ N) (hL : 45 * 44 ≤ L) :
    IsXYLinkage (stage3CycleUnion (hData N (L + 1)) (L + 1)) (lastRowEnds 44 16 (cU L))
      (firstRowStarts 16 (cU L)) (cR L) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    exact cRet_isPath hN hL (mem_retRows_44.1 hx)
  · intro Q hQ Q' hQ' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    have h1 := mem_retRows_44.1 hx
    have h2 := mem_retRows_44.1 hx'
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [cRet, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl | rfl | rfl <;> rcases hv' with h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    have h1 := mem_retRows_44.1 hx
    refine ⟨⟨(L, 1, x), ?_, rfl⟩, ⟨(1, 0, x - 28), ?_, rfl⟩⟩
    · exact Finset.mem_biUnion.2 ⟨x, hx, by rw [cU_endsAt (by omega)]; exact Finset.mem_singleton_self _⟩
    · refine Finset.mem_biUnion.2 ⟨x - 28, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      rw [cU_startsAt (by omega)]; exact Finset.mem_singleton_self _

theorem cR_card (L : ℕ) : (cR L).card = 16 := by
  rw [cR, Finset.card_image_of_injective _ (fun x x' h => by
    simp only [cRet, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2.2), retRows_eq 44 16 (by norm_num),
    Nat.card_Icc]

theorem cR_inner {Q : List SV} (hQ : Q ∈ cR L) :
    Disjoint (innerVerts Q) ((hData N (L + 1)).part 1 L).verts := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [cRet, innerVerts, List.drop_one, List.tail_cons, List.dropLast_cons_cons, List.dropLast_singleton,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert, Finset.mem_singleton] at hv
  -- the vertices of the part `D_{1,L}` lie in the clusters `S_1, …, S_L`
  have key : ∀ c t, ((0, t, c) : SV) ∉ ((hData N (L + 1)).part 1 L).verts := by
    intro c t h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 h
      have := (mem_hS_verts.1 hv).1
      have := (Finset.mem_Icc.1 hi).1
      omega
    · obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.1 h
      obtain ⟨i, hi, hQ'⟩ := Finset.mem_biUnion.1 hQ
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hQ'
      have hi' := Finset.mem_Ico.1 hi
      rw [hNext_of_lt (by omega)] at hvQ
      simp only [Paper.Lib.listGraph_verts, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hvQ
      omega
  rcases hv with rfl | rfl
  · exact key _ _ hv'
  · exact key _ _ hv'

end Instance

/-! ### The parameters for `k = 2` -/

theorem w₃_two_ge : 44 ≤ w₃ 2 := by
  norm_num [w₃, anchorW, anchorN, bufferN, assemblyW]

theorem anchorC_44_ge : 45 * 44 ≤ anchorC 44 := by
  have h1 : 1 ≤ anchorLA 44 := Nat.one_le_pow _ _ (by norm_num [assemblyW])
  have h2 : assemblyQ 44 = 3784 := by norm_num [assemblyQ]
  have h3 : assemblyQ 44 * 1 ≤ assemblyQ 44 * anchorLA 44 := Nat.mul_le_mul_left _ h1
  unfold anchorC
  omega

theorem ℓ₃_two : ℓ₃ 2 = anchorC 44 + 1 := by norm_num [ℓ₃]

end S3bCyc

open S3bCyc

/-- `thm_stage3.step_return_linkage`: `k = 2`, the complete bipartite cycle of width `w₃(2)` and length
`ℓ₃(2)`, and the acyclic grid of size `44` with the rows `cU` and the diagonal columns `cZ`, rooted in
`S_1, …, S_{ℓ-1}`. -/
theorem thm_stage3_step_return_linkage_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (w ℓ : ℕ)
      (U Z : ℕ → List V), IsWLCycle D P w ℓ ∧ w₃ k ≤ w ∧ ℓ₃ k ≤ ℓ ∧
      IsAcyclicGrid (P.part 1 (ℓ - 1)) (11 * k ^ 2) U Z ∧ IsRootedIn P 1 (ℓ - 1) (11 * k ^ 2) U Z := by
  refine ⟨2, le_refl _, SV, inferInstance, hD (w₃ 2) (anchorC 44 + 1), hData (w₃ 2) (anchorC 44 + 1),
    w₃ 2, anchorC 44 + 1, cU (anchorC 44), fun y => cZ (colStart y),
    hData_isWLCycle (by have := w₃_two_ge; omega) (by omega), le_refl _, by rw [ℓ₃_two], ?_, ?_⟩
  · rw [show anchorC 44 + 1 - 1 = anchorC 44 by omega, show 11 * 2 ^ 2 = 44 by norm_num]
    exact cGrid w₃_two_ge anchorC_44_ge
  · rw [show anchorC 44 + 1 - 1 = anchorC 44 by omega, show 11 * 2 ^ 2 = 44 by norm_num]
    exact cRooted w₃_two_ge anchorC_44_ge

/-- `thm_stage3.step_close`: as `thm_stage3_step_return_linkage_hyps`, with the return linkage `cR` of
order `16` through `S_0`. -/
theorem thm_stage3_step_close_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (w ℓ : ℕ)
      (U Z : ℕ → List V) (R : Finset (List V)), IsWLCycle D P w ℓ ∧ w₃ k ≤ w ∧ ℓ₃ k ≤ ℓ ∧
      IsAcyclicGrid (P.part 1 (ℓ - 1)) (11 * k ^ 2) U Z ∧ IsRootedIn P 1 (ℓ - 1) (11 * k ^ 2) U Z ∧
      IsXYLinkage (stage3CycleUnion P ℓ) (lastRowEnds (11 * k ^ 2) (4 * k ^ 2) U)
        (firstRowStarts (4 * k ^ 2) U) R ∧ R.card = 4 * k ^ 2 ∧
      (∀ Q ∈ R, Disjoint (innerVerts Q) (P.part 1 (ℓ - 1)).verts) := by
  have e1 : anchorC 44 + 1 - 1 = anchorC 44 := by omega
  have e2 : (11 * 2 ^ 2 : ℕ) = 44 := by norm_num
  have e3 : (4 * 2 ^ 2 : ℕ) = 16 := by norm_num
  refine ⟨2, le_refl _, SV, inferInstance, hD (w₃ 2) (anchorC 44 + 1), hData (w₃ 2) (anchorC 44 + 1),
    w₃ 2, anchorC 44 + 1, cU (anchorC 44), fun y => cZ (colStart y), cR (anchorC 44),
    hData_isWLCycle (by have := w₃_two_ge; omega) (by omega), le_refl _, by rw [ℓ₃_two], ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [e1, e2]; exact cGrid w₃_two_ge anchorC_44_ge
  · rw [e1, e2]; exact cRooted w₃_two_ge anchorC_44_ge
  · rw [e2, e3]; exact cR_linkage w₃_two_ge anchorC_44_ge
  · rw [e3]; exact cR_card _
  · rw [e1]; exact fun Q hQ => cR_inner hQ

end Paper.Checks
