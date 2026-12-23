import Paper.Checks.Stage3b
import Paper.Checks.Stage3bInst
import Paper.Lib.Walks

/-!
# Non-vacuity checks for `lem:close-grid`: explicit acyclic grids with return linkages

Two instances of the hypotheses of `lem:close-grid` (`IsCloseGridInput`), for `k = 2`, `q = 4k² = 16`
and `K = 2q + k² + k = 38`, with the pairing `x' ↦ x' - 22` of the last `16` rows onto `[16]`:

* the ordinary grid (`gU`, `gZ`, `gR`): rows `U_x = v_{x,1} ⋯ v_{x,K}`, columns `Z_y = v_{1,y} ⋯ v_{K,y}`,
  return paths `v_{x',K} v_{π x',1}`; it is in crossing form and in row-crossing form, and so it
  witnesses all the normalization steps;
* the grid with doubled crossings (`dU`, `dZ`, `dR`): every crossing `v_{x,y}` is replaced by an arc
  `(x,y,0) (x,y,1)` common to `U_x` and `Z_y`; it witnesses `lem_close_grid.step_arc_contractible`, whose
  hypotheses require an arc on a common path of a row and a column.
-/

namespace Paper.Checks

open Paper.Defs S3bAux

namespace S3bGrid

section ListFacts

variable {V : Type}

theorem mem_listArcs_map_range {n : ℕ} {f : ℕ → V} {e : V × V} :
    e ∈ listArcs ((List.range n).map f) ↔ ∃ k, k + 1 < n ∧ e = (f k, f (k + 1)) := by
  simp only [listArcs, List.mem_iff_getElem, List.getElem_zip, List.length_zip, List.length_tail,
    List.length_map, List.length_range, List.getElem_tail, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, by omega, rfl⟩

theorem mem_listGraph_map_range_arcs [DecidableEq V] {n : ℕ} {f : ℕ → V} (hf : ∀ k, f k ≠ f (k + 1))
    {e : V × V} : e ∈ (listGraph ((List.range n).map f)).arcs ↔ ∃ k, k + 1 < n ∧ e = (f k, f (k + 1)) := by
  rw [Paper.Lib.mem_listGraph_arcs, mem_listArcs_map_range]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk, rfl⟩, hf k⟩

theorem getElem?_map_range {n : ℕ} {f : ℕ → V} {k : ℕ} (hk : k < n) :
    ((List.range n).map f)[k]? = some (f k) := by
  rw [List.getElem?_map, List.getElem?_range hk]; rfl

theorem isPathDigraph_listGraph [DecidableEq V] {Y : List V} (h1 : Y ≠ []) (h2 : Y.Nodup) :
    IsPathDigraph (listGraph Y) := ⟨Y, h1, h2, rfl⟩

theorem listGraph_singleton_arcs [DecidableEq V] (v : V) : (listGraph [v]).arcs = ∅ := by
  simp [listGraph, listArcs]

end ListFacts

/-! ### The ordinary grid -/

/-- The row `U_x = v_{x,1} ⋯ v_{x,K}`. -/
def gU (K x : ℕ) : List (ℕ × ℕ) := (List.range K).map (fun h => (x, h + 1))

/-- The column `Z_y = v_{1,y} ⋯ v_{K,y}`. -/
def gZ (K y : ℕ) : List (ℕ × ℕ) := (List.range K).map (fun r => (r + 1, y))

/-- The return paths `v_{x',K} v_{π x',1}`, `K - q < x' ≤ K`. -/
def gR (K q : ℕ) (π : ℕ → ℕ) : Finset (List (ℕ × ℕ)) :=
  (retRows K q).image (fun x => [(x, K), (π x, 1)])

/-- The union of the grid and of the return paths. -/
def gF (K q : ℕ) (π : ℕ → ℕ) : Digraph (ℕ × ℕ) := retUnion K (gU K) (gZ K) (gR K q π)

theorem mem_gU {K x a b : ℕ} : (a, b) ∈ gU K x ↔ a = x ∧ 1 ≤ b ∧ b ≤ K := by
  simp only [gU, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hh, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨b - 1, by omega, h1.symm, by omega⟩

theorem mem_gZ {K y a b : ℕ} : (a, b) ∈ gZ K y ↔ b = y ∧ 1 ≤ a ∧ a ≤ K := by
  simp only [gZ, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h, hh, h1, h2⟩; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨a - 1, by omega, by omega, h1.symm⟩

theorem gU_arcs {K x : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ (listGraph (gU K x)).arcs ↔ ∃ k, k + 1 < K ∧ e = ((x, k + 1), (x, k + 1 + 1)) :=
  mem_listGraph_map_range_arcs (f := fun h => (x, h + 1)) (fun k => by simp)

theorem gZ_arcs {K y : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ (listGraph (gZ K y)).arcs ↔ ∃ k, k + 1 < K ∧ e = ((k + 1, y), (k + 1 + 1, y)) :=
  mem_listGraph_map_range_arcs (f := fun r => (r + 1, y)) (fun k => by simp)

theorem gU_nodup (K x : ℕ) : (gU K x).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem gZ_nodup (K y : ℕ) : (gZ K y).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem inter_UZ {K x y : ℕ} (hx : 1 ≤ x ∧ x ≤ K) (hy : 1 ≤ y ∧ y ≤ K) :
    (listGraph (gU K x)).inter (listGraph (gZ K y)) = listGraph [(x, y)] := by
  apply Paper.Lib.Digraph.ext'
  · ext ⟨a, b⟩
    show (a, b) ∈ (gU K x).toFinset ∩ (gZ K y).toFinset ↔ (a, b) ∈ [(x, y)].toFinset
    simp only [Finset.mem_inter, List.mem_toFinset, mem_gU, mem_gZ, List.mem_singleton, Prod.mk.injEq]
    omega
  · rw [listGraph_singleton_arcs]
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
    obtain ⟨k, _, rfl⟩ := gU_arcs.1 h1
    obtain ⟨k', _, h⟩ := gZ_arcs.1 h2
    simp only [Prod.mk.injEq] at h
    omega

theorem inter_ZU {K x y : ℕ} (hx : 1 ≤ x ∧ x ≤ K) (hy : 1 ≤ y ∧ y ≤ K) :
    (listGraph (gZ K y)).inter (listGraph (gU K x)) = listGraph [(x, y)] := by
  apply Paper.Lib.Digraph.ext'
  · ext ⟨a, b⟩
    show (a, b) ∈ (gZ K y).toFinset ∩ (gU K x).toFinset ↔ (a, b) ∈ [(x, y)].toFinset
    simp only [Finset.mem_inter, List.mem_toFinset, mem_gU, mem_gZ, List.mem_singleton, Prod.mk.injEq]
    omega
  · rw [listGraph_singleton_arcs]
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    obtain ⟨h2, h1⟩ := Finset.mem_inter.1 he
    obtain ⟨k, _, rfl⟩ := gU_arcs.1 h1
    obtain ⟨k', _, h⟩ := gZ_arcs.1 h2
    simp only [Prod.mk.injEq] at h
    omega

theorem gU_getElem? {K x k : ℕ} (hk : k < K) : (gU K x)[k]? = some (x, k + 1) :=
  getElem?_map_range (f := fun h => (x, h + 1)) hk

theorem gZ_getElem? {K y k : ℕ} (hk : k < K) : (gZ K y)[k]? = some (k + 1, y) :=
  getElem?_map_range (f := fun r => (r + 1, y)) hk

theorem gU_startsAt {K x : ℕ} (hK : 1 ≤ K) : StartsAt (gU K x) (x, 1) := by
  have := startsAt_map_range (n := K) (f := fun h => (x, h + 1)) (by omega)
  exact this

theorem gU_endsAt {K x : ℕ} (hK : 1 ≤ K) : EndsAt (gU K x) (x, K) := by
  have := endsAt_map_range (n := K) (f := fun h => (x, h + 1)) (by omega)
  simp only [Nat.sub_add_cancel hK] at this
  exact this

theorem gZ_startsAt {K y : ℕ} (hK : 1 ≤ K) : StartsAt (gZ K y) (1, y) := by
  have := startsAt_map_range (n := K) (f := fun r => (r + 1, y)) (by omega)
  exact this

theorem gZ_endsAt {K y : ℕ} (hK : 1 ≤ K) : EndsAt (gZ K y) (K, y) := by
  have := endsAt_map_range (n := K) (f := fun r => (r + 1, y)) (by omega)
  simp only [Nat.sub_add_cancel hK] at this
  exact this

theorem retRows_eq (K q : ℕ) (hq : q ≤ K) : retRows K q = Finset.Icc (K + 1 - q) K := by
  ext x; simp only [retRows, Finset.mem_filter, Finset.mem_Icc]; omega

section Instance

variable {K q : ℕ} {π : ℕ → ℕ}

theorem rowGraph_sub {x : ℕ} (hx : x ∈ Finset.Icc 1 K) : (listGraph (gU K x)).IsSubgraph (gF K q π) :=
  ⟨fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, hv⟩)),
    fun _ he => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, he⟩))⟩

theorem colGraph_sub {y : ℕ} (hy : y ∈ Finset.Icc 1 K) : (listGraph (gZ K y)).IsSubgraph (gF K q π) :=
  ⟨fun _ hv => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, hv⟩)),
    fun _ he => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, he⟩))⟩

theorem retGraph_sub {Q : List (ℕ × ℕ)} (hQ : Q ∈ gR K q π) : (listGraph Q).IsSubgraph (gF K q π) :=
  ⟨fun _ hv => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨Q, hQ, hv⟩),
    fun _ he => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨Q, hQ, he⟩)⟩

theorem gU_isPath {x : ℕ} (hx : x ∈ Finset.Icc 1 K) : IsPath (gF K q π) (gU K x) := by
  have hK : 1 ≤ K := (Finset.mem_Icc.1 hx).1.trans (Finset.mem_Icc.1 hx).2
  refine ⟨isWalk_map_range (by omega) (fun k hk => ?_) (fun k hk => ?_), gU_nodup K x⟩
  · exact (rowGraph_sub (q := q) (π := π) hx).1 (List.mem_toFinset.2 (mem_gU.2 ⟨rfl, by omega, by omega⟩))
  · exact (rowGraph_sub (q := q) (π := π) hx).2 (gU_arcs.2 ⟨k, hk, rfl⟩)

theorem gZ_isPath {y : ℕ} (hy : y ∈ Finset.Icc 1 K) : IsPath (gF K q π) (gZ K y) := by
  refine ⟨isWalk_map_range (by have := Finset.mem_Icc.1 hy; omega) (fun k hk => ?_) (fun k hk => ?_),
    gZ_nodup K y⟩
  · exact (colGraph_sub (q := q) (π := π) hy).1 (List.mem_toFinset.2 (mem_gZ.2 ⟨rfl, by omega, by omega⟩))
  · exact (colGraph_sub (q := q) (π := π) hy).2 (gZ_arcs.2 ⟨k, hk, rfl⟩)

theorem gGrid (hK : 1 ≤ K) : IsAcyclicGrid (gF K q π) K (gU K) (gZ K) := by
  refine ⟨hK, ⟨fun x hx => gU_isPath hx, ?_, fun y hy => gZ_isPath hy, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ x' _ hxx'
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    rw [List.mem_toFinset, mem_gU] at h h'
    omega
  · intro y _ y' _ hyy'
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    rw [List.mem_toFinset, mem_gZ] at h h'
    omega
  · intro x hx y hy
    rw [inter_UZ (Finset.mem_Icc.1 hx) (Finset.mem_Icc.1 hy)]
    exact isPathDigraph_listGraph (by simp) (by simp)
  · intro x hx y y' hy hyy' hy'
    have hx' := Finset.mem_Icc.1 hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [inter_ZU hx' ⟨hy, by omega⟩]; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [inter_ZU hx' ⟨by omega, hy'⟩]; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h h'
      simp only [Finset.mem_inter, Paper.Lib.listGraph_verts, List.mem_toFinset, mem_gU, mem_gZ] at h h'
      omega
    · rintro ⟨a, b⟩ hu hu' ⟨c, d⟩ hv hv'
      simp only [Paper.Lib.listGraph_verts, List.mem_toFinset, mem_gZ] at hu hv
      rw [mem_gU] at hu' hv'
      have e1 : ((a, b) : ℕ × ℕ) = (x, y) := by simp only [Prod.mk.injEq]; omega
      have e2 : ((c, d) : ℕ × ℕ) = (x, y') := by simp only [Prod.mk.injEq]; omega
      rw [e1, e2]
      refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, y - 1, y' - 1, by omega, ?_, ?_⟩
      · rw [gU_getElem? (k := y - 1) (by omega)]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
      · rw [gU_getElem? (k := y' - 1) (by omega)]; simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega
  · intro y hy x x' hx hxx' hx'
    have hy' := Finset.mem_Icc.1 hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [inter_UZ ⟨hx, by omega⟩ hy']; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [inter_UZ ⟨by omega, hx'⟩ hy']; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h h'
      simp only [Finset.mem_inter, Paper.Lib.listGraph_verts, List.mem_toFinset, mem_gU, mem_gZ] at h h'
      omega
    · rintro ⟨a, b⟩ hu hu' ⟨c, d⟩ hv hv'
      simp only [Paper.Lib.listGraph_verts, List.mem_toFinset, mem_gU] at hu hv
      rw [mem_gZ] at hu' hv'
      have e1 : ((a, b) : ℕ × ℕ) = (x, y) := by simp only [Prod.mk.injEq]; omega
      have e2 : ((c, d) : ℕ × ℕ) = (x', y) := by simp only [Prod.mk.injEq]; omega
      rw [e1, e2]
      refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, x - 1, x' - 1, by omega, ?_, ?_⟩
      · rw [gZ_getElem? (k := x - 1) (by omega)]; simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
      · rw [gZ_getElem? (k := x' - 1) (by omega)]; simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega

/-- The hypotheses on the pairing: `π` maps the last `q` rows injectively into `[q]`. -/
structure IsPairing (K q : ℕ) (π : ℕ → ℕ) : Prop where
  maps : ∀ x ∈ retRows K q, 1 ≤ π x ∧ π x ≤ q
  inj : Set.InjOn π (retRows K q : Set ℕ)

theorem gR_mem {x : ℕ} (hx : x ∈ retRows K q) : [(x, K), (π x, 1)] ∈ gR K q π :=
  Finset.mem_image_of_mem _ hx

theorem gR_ne (hK : 2 ≤ K) (x : ℕ) : ((x, K) : ℕ × ℕ) ≠ (π x, 1) := by
  simp only [ne_eq, Prod.mk.injEq, not_and]; intro _; omega

theorem gInput (hK : 2 ≤ K) (hq : q ≤ K) (hπ : IsPairing K q π) :
    IsCloseGridInput (gF K q π) K q (gU K) (gZ K) (gR K q π) := by
  refine ⟨gGrid (by omega), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    apply isPath_pair
    refine (retGraph_sub (gR_mem hx)).2 ?_
    rw [listGraph_pair_arcs (gR_ne hK x)]
    exact Finset.mem_singleton_self _
  · intro Q hQ Q' hQ' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    have hπx : π x ≠ π x' := fun h => hxx (hπ.inj hx hx' h)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨⟨(x, K), ?_, rfl⟩, ⟨(π x, 1), ?_, rfl⟩⟩
    · exact Finset.mem_biUnion.2 ⟨x, hx, by rw [gU_endsAt (by omega)]; exact Finset.mem_singleton_self _⟩
    · refine Finset.mem_biUnion.2 ⟨π x, Finset.mem_Icc.2 (hπ.maps x hx), ?_⟩
      rw [gU_startsAt (by omega)]; exact Finset.mem_singleton_self _
  · rw [gR, Finset.card_image_of_injective _ (fun x x' h => by
      simp only [List.cons.injEq, Prod.mk.injEq] at h; exact h.1.1), retRows_eq K q hq,
      Nat.card_Icc]
    omega
  · intro Q hQ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hQ
    simp [InternallyDisjoint, innerVerts]

theorem gCrossing (hK : 1 ≤ K) : IsCrossingForm K (gU K) (gZ K) := by
  refine ⟨fun x hx y hy => ⟨(x, y), ?_⟩, fun y _ => ⟨⟨(1, y), ?_, gZ_startsAt hK⟩, ⟨(K, y), ?_, gZ_endsAt hK⟩⟩⟩
  · have hx' := Finset.mem_Icc.1 hx
    have hy' := Finset.mem_Icc.1 hy
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, List.mem_toFinset, mem_gU, mem_gZ, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · rw [mem_gU]; have := Finset.mem_Icc.1 ‹y ∈ Finset.Icc 1 K›; omega
  · rw [mem_gU]; have := Finset.mem_Icc.1 ‹y ∈ Finset.Icc 1 K›; omega

theorem gRowCrossing (hK : 1 ≤ K) : IsRowCrossingForm K (gU K) (gZ K) := by
  refine ⟨gCrossing hK, fun x hx => ⟨⟨(x, 1), ?_, gU_startsAt hK⟩, ⟨(x, K), ?_, gU_endsAt hK⟩⟩⟩
  · rw [mem_gZ]; have := Finset.mem_Icc.1 hx; omega
  · rw [mem_gZ]; have := Finset.mem_Icc.1 hx; omega

theorem gRetPairing (hK : 1 ≤ K) (hπ : IsPairing K q π) : IsRetPairing K q (gU K) (gR K q π) π := by
  intro x hx
  refine ⟨Finset.mem_Icc.2 (hπ.maps x hx), [(x, K), (π x, 1)], gR_mem hx, ?_, ?_⟩
  · rw [gU_endsAt hK]; rfl
  · rw [gU_startsAt hK]; rfl

end Instance

theorem s3bCloseGridPi_isPairing : IsPairing 38 (4 * 2 ^ 2) s3bCloseGridPi :=
  ⟨fun _ hx => s3bCloseGridPi_bijOn.1 hx |> Finset.mem_Icc.1, s3bCloseGridPi_bijOn.2.1⟩

/-- The instance of `lem:close-grid` (`k = 2`, `K = 38`): the ordinary grid with its return paths. -/
theorem gInput38 : IsCloseGridInput (gF 38 (4 * 2 ^ 2) s3bCloseGridPi) 38 (4 * 2 ^ 2) (gU 38) (gZ 38)
    (gR 38 (4 * 2 ^ 2) s3bCloseGridPi) :=
  gInput (by norm_num) (by norm_num) s3bCloseGridPi_isPairing

/-! ### The grid with doubled crossings -/

/-- The row `U_x`: the vertices `(x, h, 0), (x, h, 1)` for `h = 1, …, K`, in this order. -/
def dU (K x : ℕ) : List (ℕ × ℕ × ℕ) := (List.range (2 * K)).map (fun n => (x, n / 2 + 1, n % 2))

/-- The column `Z_y`: the vertices `(r, y, 0), (r, y, 1)` for `r = 1, …, K`, in this order. -/
def dZ (K y : ℕ) : List (ℕ × ℕ × ℕ) := (List.range (2 * K)).map (fun n => (n / 2 + 1, y, n % 2))

/-- The return paths `(x', K, 1) (π x', 1, 0)`, `K - q < x' ≤ K`. -/
def dR (K q : ℕ) (π : ℕ → ℕ) : Finset (List (ℕ × ℕ × ℕ)) :=
  (retRows K q).image (fun x => [(x, K, 1), (π x, 1, 0)])

/-- The union of the grid and of the return paths. -/
def dF (K q : ℕ) (π : ℕ → ℕ) : Digraph (ℕ × ℕ × ℕ) := retUnion K (dU K) (dZ K) (dR K q π)

theorem mem_dU {K x a b t : ℕ} : (a, b, t) ∈ dU K x ↔ a = x ∧ 1 ≤ b ∧ b ≤ K ∧ t ≤ 1 := by
  simp only [dU, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨2 * (b - 1) + t, by omega, h1.symm, by omega, by omega⟩

theorem mem_dZ {K y a b t : ℕ} : (a, b, t) ∈ dZ K y ↔ b = y ∧ 1 ≤ a ∧ a ≤ K ∧ t ≤ 1 := by
  simp only [dZ, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨n, hn, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨2 * (a - 1) + t, by omega, by omega, h1.symm, by omega⟩

theorem dU_arcs {K x : ℕ} {e : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} :
    e ∈ (listGraph (dU K x)).arcs ↔
      ∃ n, n + 1 < 2 * K ∧ e = ((x, n / 2 + 1, n % 2), (x, (n + 1) / 2 + 1, (n + 1) % 2)) :=
  mem_listGraph_map_range_arcs (f := fun n => (x, n / 2 + 1, n % 2))
    (fun n => by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ _; omega)

theorem dZ_arcs {K y : ℕ} {e : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)} :
    e ∈ (listGraph (dZ K y)).arcs ↔
      ∃ n, n + 1 < 2 * K ∧ e = ((n / 2 + 1, y, n % 2), ((n + 1) / 2 + 1, y, (n + 1) % 2)) :=
  mem_listGraph_map_range_arcs (f := fun n => (n / 2 + 1, y, n % 2))
    (fun n => by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ _; omega)

theorem dU_nodup (K x : ℕ) : (dU K x).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem dZ_nodup (K y : ℕ) : (dZ K y).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem crossing_ne (x y : ℕ) : ((x, y, 0) : ℕ × ℕ × ℕ) ≠ (x, y, 1) := by simp

theorem d_inter_verts {K x y : ℕ} (hx : 1 ≤ x ∧ x ≤ K) (hy : 1 ≤ y ∧ y ≤ K) (v : ℕ × ℕ × ℕ) :
    (v ∈ dU K x ∧ v ∈ dZ K y) ↔ v ∈ [(x, y, 0), (x, y, 1)] := by
  obtain ⟨a, b, t⟩ := v
  rw [mem_dU, mem_dZ]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

theorem d_inter_arcs {K x y : ℕ} (hx : 1 ≤ x ∧ x ≤ K) (hy : 1 ≤ y ∧ y ≤ K)
    (e : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :
    (e ∈ (listGraph (dU K x)).arcs ∧ e ∈ (listGraph (dZ K y)).arcs) ↔ e = ((x, y, 0), (x, y, 1)) := by
  rw [dU_arcs, dZ_arcs]
  constructor
  · rintro ⟨⟨n, hn, rfl⟩, ⟨m, hm, h⟩⟩
    simp only [Prod.mk.injEq, true_and] at h ⊢
    omega
  · rintro rfl
    refine ⟨⟨2 * (y - 1), by omega, ?_⟩, ⟨2 * (x - 1), by omega, ?_⟩⟩ <;>
      simp only [Prod.mk.injEq, true_and] <;> omega

theorem d_inter_UZ {K x y : ℕ} (hx : 1 ≤ x ∧ x ≤ K) (hy : 1 ≤ y ∧ y ≤ K) :
    (listGraph (dU K x)).inter (listGraph (dZ K y)) = listGraph [(x, y, 0), (x, y, 1)] := by
  apply Paper.Lib.Digraph.ext'
  · ext v
    show v ∈ (dU K x).toFinset ∩ (dZ K y).toFinset ↔ v ∈ [(x, y, 0), (x, y, 1)].toFinset
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset]
    exact d_inter_verts hx hy v
  · rw [listGraph_pair_arcs (crossing_ne x y)]
    ext e
    rw [Finset.mem_singleton]
    exact (Finset.mem_inter).trans (d_inter_arcs hx hy e)

theorem d_inter_ZU {K x y : ℕ} (hx : 1 ≤ x ∧ x ≤ K) (hy : 1 ≤ y ∧ y ≤ K) :
    (listGraph (dZ K y)).inter (listGraph (dU K x)) = listGraph [(x, y, 0), (x, y, 1)] := by
  apply Paper.Lib.Digraph.ext'
  · ext v
    show v ∈ (dZ K y).toFinset ∩ (dU K x).toFinset ↔ v ∈ [(x, y, 0), (x, y, 1)].toFinset
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, and_comm]
    exact d_inter_verts hx hy v
  · rw [listGraph_pair_arcs (crossing_ne x y)]
    ext e
    rw [Finset.mem_singleton]
    exact Finset.mem_inter.trans (and_comm.trans (d_inter_arcs hx hy e))

theorem dU_getElem? {K x n : ℕ} (hn : n < 2 * K) : (dU K x)[n]? = some (x, n / 2 + 1, n % 2) :=
  getElem?_map_range (f := fun n => (x, n / 2 + 1, n % 2)) hn

theorem dZ_getElem? {K y n : ℕ} (hn : n < 2 * K) : (dZ K y)[n]? = some (n / 2 + 1, y, n % 2) :=
  getElem?_map_range (f := fun n => (n / 2 + 1, y, n % 2)) hn

theorem dU_startsAt {K x : ℕ} (hK : 1 ≤ K) : StartsAt (dU K x) (x, 1, 0) := by
  have := startsAt_map_range (n := 2 * K) (f := fun n => (x, n / 2 + 1, n % 2)) (by omega)
  exact this

theorem dU_endsAt {K x : ℕ} (hK : 1 ≤ K) : EndsAt (dU K x) (x, K, 1) := by
  have := endsAt_map_range (n := 2 * K) (f := fun n => (x, n / 2 + 1, n % 2)) (by omega)
  have e1 : (2 * K - 1) / 2 + 1 = K := by omega
  have e2 : (2 * K - 1) % 2 = 1 := by omega
  simp only [e1, e2] at this
  exact this

section DInstance

variable {K q : ℕ} {π : ℕ → ℕ}

theorem d_rowGraph_sub {x : ℕ} (hx : x ∈ Finset.Icc 1 K) :
    (listGraph (dU K x)).IsSubgraph (dF K q π) :=
  ⟨fun _ hv => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, hv⟩)),
    fun _ he => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, he⟩))⟩

theorem d_colGraph_sub {y : ℕ} (hy : y ∈ Finset.Icc 1 K) :
    (listGraph (dZ K y)).IsSubgraph (dF K q π) :=
  ⟨fun _ hv => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, hv⟩)),
    fun _ he => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, he⟩))⟩

theorem d_retGraph_sub {Q : List (ℕ × ℕ × ℕ)} (hQ : Q ∈ dR K q π) : (listGraph Q).IsSubgraph (dF K q π) :=
  ⟨fun _ hv => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨Q, hQ, hv⟩),
    fun _ he => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨Q, hQ, he⟩)⟩

theorem dU_isPath {x : ℕ} (hx : x ∈ Finset.Icc 1 K) : IsPath (dF K q π) (dU K x) := by
  have hK : 1 ≤ K := (Finset.mem_Icc.1 hx).1.trans (Finset.mem_Icc.1 hx).2
  refine ⟨isWalk_map_range (by omega) (fun n hn => ?_) (fun n hn => ?_), dU_nodup K x⟩
  · exact (d_rowGraph_sub (q := q) (π := π) hx).1
      (List.mem_toFinset.2 (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩))
  · exact (d_rowGraph_sub (q := q) (π := π) hx).2 (dU_arcs.2 ⟨n, hn, rfl⟩)

theorem dZ_isPath {y : ℕ} (hy : y ∈ Finset.Icc 1 K) : IsPath (dF K q π) (dZ K y) := by
  have hK : 1 ≤ K := (Finset.mem_Icc.1 hy).1.trans (Finset.mem_Icc.1 hy).2
  refine ⟨isWalk_map_range (by omega) (fun n hn => ?_) (fun n hn => ?_), dZ_nodup K y⟩
  · exact (d_colGraph_sub (q := q) (π := π) hy).1
      (List.mem_toFinset.2 (List.mem_map.2 ⟨n, List.mem_range.2 hn, rfl⟩))
  · exact (d_colGraph_sub (q := q) (π := π) hy).2 (dZ_arcs.2 ⟨n, hn, rfl⟩)

theorem dGrid (hK : 1 ≤ K) : IsAcyclicGrid (dF K q π) K (dU K) (dZ K) := by
  refine ⟨hK, ⟨fun x hx => dU_isPath hx, ?_, fun y hy => dZ_isPath hy, ?_⟩, ?_, ?_, ?_⟩
  · intro x _ x' _ hxx'
    rw [Finset.disjoint_left]
    rintro ⟨a, b, t⟩ h h'
    rw [List.mem_toFinset, mem_dU] at h h'
    omega
  · intro y _ y' _ hyy'
    rw [Finset.disjoint_left]
    rintro ⟨a, b, t⟩ h h'
    rw [List.mem_toFinset, mem_dZ] at h h'
    omega
  · intro x hx y hy
    rw [d_inter_UZ (Finset.mem_Icc.1 hx) (Finset.mem_Icc.1 hy)]
    exact isPathDigraph_listGraph (by simp) (by simp)
  · intro x hx y y' hy hyy' hy'
    have hx' := Finset.mem_Icc.1 hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [d_inter_ZU hx' ⟨hy, by omega⟩]; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [d_inter_ZU hx' ⟨by omega, hy'⟩]; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [Finset.disjoint_left]
      rintro ⟨a, b, t⟩ h h'
      simp only [Finset.mem_inter, Paper.Lib.listGraph_verts, List.mem_toFinset, mem_dU, mem_dZ] at h h'
      omega
    · rintro ⟨a, b, t⟩ hu hu' ⟨c, d, t'⟩ hv hv'
      simp only [Paper.Lib.listGraph_verts, List.mem_toFinset, mem_dZ] at hu hv
      rw [mem_dU] at hu' hv'
      refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, 2 * (b - 1) + t, 2 * (d - 1) + t',
        by omega, ?_, ?_⟩
      · rw [dU_getElem? (n := 2 * (b - 1) + t) (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega
      · rw [dU_getElem? (n := 2 * (d - 1) + t') (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega
  · intro y hy x x' hx hxx' hx'
    have hy' := Finset.mem_Icc.1 hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [d_inter_UZ ⟨hx, by omega⟩ hy']; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [d_inter_UZ ⟨by omega, hx'⟩ hy']; exact isPathDigraph_listGraph (by simp) (by simp)
    · rw [Finset.disjoint_left]
      rintro ⟨a, b, t⟩ h h'
      simp only [Finset.mem_inter, Paper.Lib.listGraph_verts, List.mem_toFinset, mem_dU, mem_dZ] at h h'
      omega
    · rintro ⟨a, b, t⟩ hu hu' ⟨c, d, t'⟩ hv hv'
      simp only [Paper.Lib.listGraph_verts, List.mem_toFinset, mem_dU] at hu hv
      rw [mem_dZ] at hu' hv'
      refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, 2 * (a - 1) + t, 2 * (c - 1) + t',
        by omega, ?_, ?_⟩
      · rw [dZ_getElem? (n := 2 * (a - 1) + t) (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega
      · rw [dZ_getElem? (n := 2 * (c - 1) + t') (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq]; omega

theorem dR_mem {x : ℕ} (hx : x ∈ retRows K q) : [(x, K, 1), (π x, 1, 0)] ∈ dR K q π :=
  Finset.mem_image_of_mem _ hx

theorem dInput (hK : 2 ≤ K) (hq : q ≤ K) (hπ : IsPairing K q π) :
    IsCloseGridInput (dF K q π) K q (dU K) (dZ K) (dR K q π) := by
  refine ⟨dGrid (by omega), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    apply isPath_pair
    refine (d_retGraph_sub (dR_mem hx)).2 ?_
    rw [listGraph_pair_arcs (by simp)]
    exact Finset.mem_singleton_self _
  · intro Q hQ Q' hQ' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    have hπx : π x ≠ π x' := fun h => hxx (hπ.inj hx hx' h)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  · intro Q hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨⟨(x, K, 1), ?_, rfl⟩, ⟨(π x, 1, 0), ?_, rfl⟩⟩
    · exact Finset.mem_biUnion.2 ⟨x, hx, by rw [dU_endsAt (by omega)]; exact Finset.mem_singleton_self _⟩
    · refine Finset.mem_biUnion.2 ⟨π x, Finset.mem_Icc.2 (hπ.maps x hx), ?_⟩
      rw [dU_startsAt (by omega)]; exact Finset.mem_singleton_self _
  · rw [dR, Finset.card_image_of_injective _ (fun x x' h => by
      simp only [List.cons.injEq, Prod.mk.injEq] at h; exact h.1.1), retRows_eq K q hq, Nat.card_Icc]
    omega
  · intro Q hQ
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hQ
    simp [InternallyDisjoint, innerVerts]

end DInstance

/-- The instance with doubled crossings (`k = 2`, `K = 38`). -/
theorem dInput38 : IsCloseGridInput (dF 38 (4 * 2 ^ 2) s3bCloseGridPi) 38 (4 * 2 ^ 2) (dU 38) (dZ 38)
    (dR 38 (4 * 2 ^ 2) s3bCloseGridPi) :=
  dInput (by norm_num) (by norm_num) s3bCloseGridPi_isPairing

end S3bGrid

open S3bGrid

/-- `lem_close_grid`: `k = 2`, `K = 38`, the ordinary grid with return paths. -/
theorem lem_close_grid_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      ∃ (V : Type) (_ : DecidableEq V) (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)),
        IsCloseGridInput F K (4 * k ^ 2) U Z R :=
  ⟨2, le_refl _, 38, s3bCloseGrid_K_bound, ℕ × ℕ, inferInstance, _, _, _, _, gInput38⟩

/-- `lem_close_grid.step_pairing`. -/
theorem lem_close_grid_step_pairing_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      ∃ (V : Type) (_ : DecidableEq V) (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)),
        IsCloseGridInput F K (4 * k ^ 2) U Z R := lem_close_grid_hyps

/-- `lem_close_grid.step_contract_common` (with the pairing `π`). -/
theorem lem_close_grid_step_contract_common_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      ∃ (V : Type) (_ : DecidableEq V) (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V))
        (π : ℕ → ℕ), IsCloseGridInput F K (4 * k ^ 2) U Z R ∧ IsRetPairing K (4 * k ^ 2) U R π :=
  ⟨2, le_refl _, 38, s3bCloseGrid_K_bound, ℕ × ℕ, inferInstance, _, _, _, _, s3bCloseGridPi, gInput38,
    gRetPairing (by norm_num) s3bCloseGridPi_isPairing⟩

/-- `lem_close_grid.step_contract_row_ends`: the ordinary grid is in crossing form. -/
theorem lem_close_grid_step_contract_row_ends_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      ∃ (V : Type) (_ : DecidableEq V) (U Z : ℕ → List V) (R : Finset (List V)) (π : ℕ → ℕ),
        IsCloseGridInput (retUnion K U Z R) K (4 * k ^ 2) U Z R ∧ IsCrossingForm K U Z ∧
        IsRetPairing K (4 * k ^ 2) U R π :=
  ⟨2, le_refl _, 38, s3bCloseGrid_K_bound, ℕ × ℕ, inferInstance, _, _, _, s3bCloseGridPi, gInput38,
    gCrossing (by norm_num), gRetPairing (by norm_num) s3bCloseGridPi_isPairing⟩

/-- `lem_close_grid.step_suppress`: the ordinary grid is in row-crossing form. -/
theorem lem_close_grid_step_suppress_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      ∃ (V : Type) (_ : DecidableEq V) (U Z : ℕ → List V) (R : Finset (List V)) (π : ℕ → ℕ),
        IsCloseGridInput (retUnion K U Z R) K (4 * k ^ 2) U Z R ∧ IsRowCrossingForm K U Z ∧
        IsRetPairing K (4 * k ^ 2) U R π :=
  ⟨2, le_refl _, 38, s3bCloseGrid_K_bound, ℕ × ℕ, inferInstance, _, _, _, s3bCloseGridPi, gInput38,
    gRowCrossing (by norm_num), gRetPairing (by norm_num) s3bCloseGridPi_isPairing⟩

/-- Application of the strengthened `lem_close_grid.step_suppress` to the witness of its hypotheses: the
ordinary grid of size `38` with its return paths contracts to a copy of `ordGrid 38 16 π`. -/
example (h : Paper.Statements.lem_close_grid.step_suppress) :
    ∃ G : Digraph (ℕ × ℕ), ButterflyContracts (retUnion 38 (gU 38) (gZ 38)
      (gR 38 (4 * 2 ^ 2) s3bCloseGridPi)) G ∧ IsIso G (ordGrid 38 (4 * 2 ^ 2) s3bCloseGridPi) :=
  h 2 le_rfl 38 s3bCloseGrid_K_bound (ℕ × ℕ) (gU 38) (gZ 38) (gR 38 (4 * 2 ^ 2) s3bCloseGridPi)
    s3bCloseGridPi gInput38 (gRowCrossing (by norm_num))
    (gRetPairing (by norm_num) s3bCloseGridPi_isPairing)

/-- `lem_close_grid.step_arc_contractible`: the grid with doubled crossings; the arc
`(1,1,0) (1,1,1)` lies on the common path of `U_1` and `Z_1`. -/
theorem lem_close_grid_step_arc_contractible_hyps :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K ∧
      ∃ (V : Type) (_ : DecidableEq V) (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)),
        IsCloseGridInput F K (4 * k ^ 2) U Z R ∧ ∃ x ∈ Finset.Icc 1 K, ∃ y ∈ Finset.Icc 1 K, ∃ u v : V,
          (u, v) ∈ ((listGraph (U x)).inter (listGraph (Z y))).arcs := by
  refine ⟨2, le_refl _, 38, s3bCloseGrid_K_bound, ℕ × ℕ × ℕ, inferInstance, _, _, _, _, dInput38, 1,
    by decide, 1, by decide, (1, 1, 0), (1, 1, 1), ?_⟩
  rw [d_inter_UZ (K := 38) (x := 1) (y := 1) (by norm_num) (by norm_num),
    listGraph_pair_arcs (crossing_ne 1 1)]
  exact Finset.mem_singleton_self _

end Paper.Checks
