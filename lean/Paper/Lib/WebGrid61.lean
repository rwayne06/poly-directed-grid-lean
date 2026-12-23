import Paper.Lib.WebGrid
import Paper.Defs.Time

/-!
# The web of [HKMM26b, Observation 6.1] in the cylindrical grid `G_{2k}`

Helpers for the proofs of `Paper.Statements.sec_intro.webs_questions.obs61` and
`Paper.Statements.sec_intro.webs_questions.grid_web_minimal` (line 330), and of
`Paper.Statements.sec_intro.webs_questions.q64_remark` (line 328), which lifts the split web of
`obs61_isSplitWeb` from the grid to a digraph that contains it as a butterfly minor
(`Paper.Lib.WebMinimal`). `obs61_isSplitWeb` (the web, with any set of kept columns, splits into two
disjoint pieces per path) is a property of the construction that is stronger than the `2`-horizontality
claimed in `obs61` and `grid_web_minimal` (it implies it, see `Paper.Lib.WebSplit`); the proof of
`q64_remark` uses it because the lifting through butterfly contractions needs disjoint pieces (the
decompositions of a `2`-horizontal web share a junction vertex), so the `2`-horizontal conjunct of
`grid_web_minimal` is not used there. The other statements are facts about the construction and lists.

The web is defined in `Paper.Defs.Intro` (`obs61Hor`, `obs61Ver`, `obs61H`, `obs61V`): in `G_{2k}`
(vertices `(i, j)`, level `i ∈ [2k]`, position `j ∈ [4k]`), the `t`-th horizontal path goes down the
even column `2t` from level `2k` to level `1`; the `p`-th vertical path runs along the cycle `C_p` from
position `2` to the odd position `j_p = 4k + 1 - 2p`, climbs the column `j_p` to the level `k + p`, and
runs along the cycle `C_{k+p}` to the position `4k`, through the arc `v_{k+p,4k} v_{k+p,1}`, and on to
the position `2k`.

* `obs61_isSplitWeb`: for every set `T ⊆ [k]` of columns, the horizontal paths of the columns `2t`,
  `t ∈ T`, and all the vertical paths form a split web (`Paper.Lib.WebSplit.IsSplitWeb`) of `G_{2k}`.
  The horizontal paths are split between the levels `k + 1` and `k` (the pieces of `Lib.WebGrid` with
  `v' = k`); the first piece of the `p`-th vertical path is its part on `C_p`.
* `isMinimalWrt_of_cuts`: a generic criterion for minimality (`def:minimal`, `IsMinimalWrt`): if for
  every arc `e` of `D(𝓡)` that is not an arc of `G` there is a vertex set `S` that contains `st(𝓡)`,
  misses `en(𝓡)`, is left by `e`, and is left by at most `|𝓡|` arcs of `D(𝓡 ∪ G)`, then `𝓡` is
  `G`-minimal. (A linkage of order `|𝓡|` in `D(𝓡 ∪ G) - e` from `st(𝓡)` to `en(𝓡)` would need `|𝓡|`
  distinct arcs leaving `S`, one for each of its paths, and only `|𝓡| - 1` remain.)
* `obs61_cut`: the level cut. If a kept horizontal path is split at the arc from level `l + 1` to
  level `l`, the set `S` of the vertices of level `> l` contains all starts (level `2k`), misses all ends
  (level `1`), and the only arcs of the union of the paths that leave `S` are the arcs from level
  `l + 1` to level `l` of the kept horizontal paths: the arcs of a vertical path never decrease the
  level (the cycle arcs keep it, the arcs of the odd columns raise it).
* `isTwoHorizontalWebHKMM26b_subset`: a `2`-horizontal web stays one when horizontal paths are
  removed (the decompositions restrict).

Membership in every list is described by linear conditions on the coordinates, so that the
disjointness and intersection conditions reduce to `omega`.
-/

namespace Paper.Lib.WebGrid61

open Paper.Defs Paper.Lib Paper.Lib.WebSplit

/-! ### The pieces of the vertical paths -/

/-- First piece of the `p`-th vertical path: `(p, 2), (p, 3), …, (p, 4k + 1 - 2p)`, along `C_p`. -/
def verA (k p : ℕ) : List (ℕ × ℕ) := (List.range' 2 (4 * k - 2 * p)).map (fun j => (p, j))

/-- Second piece of the `p`-th vertical path: up the odd column `4k + 1 - 2p` from level `p + 1` to
level `k + p`, then along `C_{k+p}` from position `4k + 2 - 2p` to `4k` and from `1` to `2k`. -/
def verB (k p : ℕ) : List (ℕ × ℕ) :=
  (List.range' (p + 1) k).map (fun i => (i, 4 * k + 1 - 2 * p)) ++
    (List.range' (4 * k + 2 - 2 * p) (2 * p - 1)).map (fun j => (k + p, j)) ++
    (List.range' 1 (2 * k)).map (fun j => (k + p, j))

theorem obs61Ver_eq (k p : ℕ) : obs61Ver k p = verA k p ++ verB k p := by
  simp only [obs61Ver, verA, verB, List.append_assoc]

theorem mem_verA {k p : ℕ} {z : ℕ × ℕ} :
    z ∈ verA k p ↔ z.1 = p ∧ 2 ≤ z.2 ∧ z.2 < 2 + (4 * k - 2 * p) := by
  simp only [verA, WebGrid.mem_map_range'_left]

theorem mem_verB {k p : ℕ} {z : ℕ × ℕ} :
    z ∈ verB k p ↔ (z.2 = 4 * k + 1 - 2 * p ∧ p + 1 ≤ z.1 ∧ z.1 < p + 1 + k) ∨
      (z.1 = k + p ∧ 4 * k + 2 - 2 * p ≤ z.2 ∧ z.2 < 4 * k + 2 - 2 * p + (2 * p - 1)) ∨
      (z.1 = k + p ∧ 1 ≤ z.2 ∧ z.2 < 1 + 2 * k) := by
  simp only [verB, List.mem_append, WebGrid.mem_map_range'_left, WebGrid.mem_map_range'_right]
  tauto

theorem mem_obs61Ver {k p : ℕ} {z : ℕ × ℕ} :
    z ∈ obs61Ver k p ↔ (z.1 = p ∧ 2 ≤ z.2 ∧ z.2 < 2 + (4 * k - 2 * p)) ∨
      (z.2 = 4 * k + 1 - 2 * p ∧ p + 1 ≤ z.1 ∧ z.1 < p + 1 + k) ∨
      (z.1 = k + p ∧ 4 * k + 2 - 2 * p ≤ z.2 ∧ z.2 < 4 * k + 2 - 2 * p + (2 * p - 1)) ∨
      (z.1 = k + p ∧ 1 ≤ z.2 ∧ z.2 < 1 + 2 * k) := by
  rw [obs61Ver_eq, List.mem_append, mem_verA, mem_verB]

theorem verA_ne_nil {k p : ℕ} (hp : p ≤ k) (hk : 1 ≤ k) : verA k p ≠ [] :=
  WebGrid.map_range'_ne_nil _ (by omega)

theorem verB_ne_nil (k p : ℕ) (hk : 1 ≤ k) : verB k p ≠ [] := by
  unfold verB
  rw [List.append_assoc]
  exact List.append_ne_nil_of_left_ne_nil (WebGrid.map_range'_ne_nil _ (by omega)) _

theorem head?_obs61Ver {k p : ℕ} (hp : p ≤ k) (hk : 1 ≤ k) : (obs61Ver k p).head? = some (p, 2) := by
  rw [obs61Ver_eq]
  exact WebGrid.head?_append_of_some (WebGrid.head?_map_range' _ (by omega))

/-- Consecutive vertices of a vertical path form arcs of `G_{2k}`, and the level does not decrease. -/
theorem isChain_obs61Ver {k p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ k) :
    (obs61Ver k p).IsChain (fun u w => (u, w) ∈ (cylGrid (2 * k)).arcs ∧ u.1 ≤ w.1) := by
  have hj3 : (4 * k + 1 - 2 * p) % 2 = 1 := by omega
  have hA := WebGrid.isChain_map_range'
    (R := fun u w => (u, w) ∈ (cylGrid (2 * k)).arcs ∧ u.1 ≤ w.1)
    (fun j => (p, j)) 2 (4 * k - 2 * p) (fun b hb1 hb2 =>
      ⟨WebGrid.grid_cyc_arc rfl rfl (by omega) (by omega) (by omega) (by omega), le_rfl⟩)
  have hB := WebGrid.isChain_map_range'
    (R := fun u w => (u, w) ∈ (cylGrid (2 * k)).arcs ∧ u.1 ≤ w.1)
    (fun i => (i, 4 * k + 1 - 2 * p)) (p + 1) k (fun b hb1 hb2 =>
      ⟨WebGrid.grid_up_arc rfl rfl (by omega) (by omega) (by omega) (by omega) hj3, by simp⟩)
  have hC := WebGrid.isChain_map_range'
    (R := fun u w => (u, w) ∈ (cylGrid (2 * k)).arcs ∧ u.1 ≤ w.1)
    (fun j => (k + p, j)) (4 * k + 2 - 2 * p) (2 * p - 1) (fun b hb1 hb2 =>
      ⟨WebGrid.grid_cyc_arc rfl rfl (by omega) (by omega) (by omega) (by omega), le_rfl⟩)
  have hE := WebGrid.isChain_map_range'
    (R := fun u w => (u, w) ∈ (cylGrid (2 * k)).arcs ∧ u.1 ≤ w.1)
    (fun j => (k + p, j)) 1 (2 * k) (fun b hb1 hb2 =>
      ⟨WebGrid.grid_cyc_arc rfl rfl (by omega) (by omega) (by omega) (by omega), le_rfl⟩)
  have hAl := WebGrid.getLast?_map_range' (fun j => (p, j)) (s := 2) (n := 4 * k - 2 * p)
    (by omega)
  have hBh := WebGrid.head?_map_range' (fun i => (i, 4 * k + 1 - 2 * p)) (s := p + 1) (n := k)
    (by omega)
  have hBl := WebGrid.getLast?_map_range' (fun i => (i, 4 * k + 1 - 2 * p)) (s := p + 1) (n := k)
    (by omega)
  have hCh := WebGrid.head?_map_range' (fun j => (k + p, j)) (s := 4 * k + 2 - 2 * p)
    (n := 2 * p - 1) (by omega)
  have hCl := WebGrid.getLast?_map_range' (fun j => (k + p, j)) (s := 4 * k + 2 - 2 * p)
    (n := 2 * p - 1) (by omega)
  have hEh := WebGrid.head?_map_range' (fun j => (k + p, j)) (s := 1) (n := 2 * k) (by omega)
  unfold obs61Ver
  refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨List.isChain_append.2
    ⟨hA, hB, WebGrid.junction hAl hBh ?_⟩, hC,
    WebGrid.junction (WebGrid.getLast?_append_of_some hBl) hCh ?_⟩, hE,
    WebGrid.junction (WebGrid.getLast?_append_of_some hCl) hEh ?_⟩
  · exact ⟨WebGrid.grid_up_arc rfl (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), by simp⟩
  · refine ⟨WebGrid.grid_cyc_arc (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), ?_⟩
    simp only
    omega
  · exact ⟨WebGrid.grid_wrap_arc rfl (by omega) rfl (by omega) (by omega), le_rfl⟩

/-- The vertical paths are paths of `G_{2k}`. -/
theorem isPath_obs61Ver {k p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ k) :
    IsPath (cylGrid (2 * k)) (obs61Ver k p) := by
  refine ⟨⟨?_, ?_, (isChain_obs61Ver hp1 hp).imp fun _ _ h => h.1⟩, ?_⟩
  · rw [obs61Ver_eq]
    exact List.append_ne_nil_of_left_ne_nil (verA_ne_nil hp (by omega)) _
  · intro z hz
    rw [WebGrid.mem_cylGrid_verts]
    rw [mem_obs61Ver] at hz
    omega
  · rw [obs61Ver_eq, List.nodup_append]
    refine ⟨WebGrid.nodup_map_range'_left _ _ _, ?_, ?_⟩
    · unfold verB
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨WebGrid.nodup_map_range'_right _ _ _, WebGrid.nodup_map_range'_left _ _ _, ?_⟩,
        WebGrid.nodup_map_range'_left _ _ _, ?_⟩
      · rintro a ha b hb rfl
        rw [WebGrid.mem_map_range'_right] at ha
        rw [WebGrid.mem_map_range'_left] at hb
        omega
      · rintro a ha b hb rfl
        rw [List.mem_append, WebGrid.mem_map_range'_right, WebGrid.mem_map_range'_left] at ha
        rw [WebGrid.mem_map_range'_left] at hb
        omega
    · rintro a ha b hb rfl
      rw [mem_verA] at ha
      rw [mem_verB] at hb
      omega

/-- Distinct vertical paths are disjoint. -/
theorem disjoint_obs61Ver {k p q : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ k) (hq1 : 1 ≤ q) (hq : q ≤ k)
    (hpq : p ≠ q) : Disjoint (obs61Ver k p).toFinset (obs61Ver k q).toFinset := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [List.mem_toFinset, mem_obs61Ver] at hz hz'
  omega

/-! ### The horizontal paths -/

/-- The `t`-th horizontal path is the concatenation of the two pieces of `Lib.WebGrid` with `v' = k`:
the part at the levels `2k, …, k + 1` and the part at the levels `k, …, 1`. -/
theorem obs61Hor_eq (k t : ℕ) : WebGrid.H1 k t ++ WebGrid.H2 k t = obs61Hor k t := by
  rw [WebGrid.H_eq]
  rfl

theorem mem_obs61Hor {k t : ℕ} {z : ℕ × ℕ} :
    z ∈ obs61Hor k t ↔ z.2 = 2 * t ∧ 1 ≤ z.1 ∧ z.1 ≤ 2 * k := by
  rw [← obs61Hor_eq, WebGrid.mem_H]

/-- The arcs of the `t`-th horizontal path: from `(2k - b, 2t)` to `(2k - (b + 1), 2t)`, `b + 1 < 2k`. -/
theorem mem_listArcs_obs61Hor {k t : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ listArcs (obs61Hor k t) ↔
      ∃ b, b + 1 < 2 * k ∧ e = ((2 * k - b, 2 * t), (2 * k - (b + 1), 2 * t)) := by
  unfold obs61Hor
  rw [WebGrid.mem_listArcs_map_range']
  constructor
  · rintro ⟨b, -, hb, rfl⟩
    exact ⟨b, by omega, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, by omega, by omega, rfl⟩

theorem head?_obs61Hor {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (obs61Hor k t).head? = some (2 * k, 2 * t) := by
  unfold obs61Hor
  rw [WebGrid.head?_map_range' _ (by omega)]
  simp

theorem getLast?_obs61Hor {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (obs61Hor k t).getLast? = some (1, 2 * t) := by
  unfold obs61Hor
  rw [WebGrid.getLast?_map_range' _ (by omega)]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

/-- The horizontal paths are pairwise distinct (`k ≥ 1`). -/
theorem obs61Hor_injective {k : ℕ} (hk : 1 ≤ k) : Function.Injective (obs61Hor k) := by
  intro t t' h
  have h' := congrArg List.head? h
  rw [head?_obs61Hor hk, head?_obs61Hor hk] at h'
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h'
  omega

/-- `|obs61H k| = k`. -/
theorem card_obs61H (k : ℕ) : (obs61H k).card = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [obs61H]
  · rw [obs61H, Finset.card_image_of_injective _ (obs61Hor_injective hk)]
    simp

/-- `|obs61V k| = k`. -/
theorem card_obs61V (k : ℕ) : (obs61V k).card = k := by
  rw [obs61V, Finset.card_image_of_injOn]
  · simp
  · intro p hp q hq h
    rw [Finset.coe_Icc, Set.mem_Icc] at hp hq
    have h' := congrArg List.head? h
    rw [head?_obs61Ver hp.2 (by omega), head?_obs61Ver hq.2 (by omega)] at h'
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h'
    exact h'

/-! ### G1: the split web -/

/-- **G1.** The web of Observation 6.1 with the horizontal paths of the columns `2t`, `t ∈ T`, as a
split web of `G_{2k}`: the horizontal paths are split between the levels `k + 1` and `k`, the vertical
paths after their part on the lower cycle `C_p`. -/
theorem obs61_isSplitWeb (k : ℕ) (hk : 1 ≤ k) (T : Finset ℕ) (hT : T ⊆ Finset.Icc 1 k) :
    ∃ (H1 H2 : Fin T.card → List (ℕ × ℕ)) (V1 V2 : Fin k → List (ℕ × ℕ)),
      IsSplitWeb (cylGrid (2 * k)) H1 H2 V1 V2 ∧
      Finset.univ.image (fun i => H1 i ++ H2 i) = T.image (obs61Hor k) ∧
      Finset.univ.image (fun j => V1 j ++ V2 j) = obs61V k := by
  set τ := T.orderEmbOfFin rfl with hτdef
  have hτ : ∀ i, 1 ≤ τ i ∧ τ i ≤ k := fun i =>
    Finset.mem_Icc.1 (hT (T.orderEmbOfFin_mem rfl i))
  refine ⟨fun i => WebGrid.H1 k (τ i), fun i => WebGrid.H2 k (τ i), fun j => verA k (j.val + 1),
    fun j => verB k (j.val + 1), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- horizontal paths
    intro i
    obtain ⟨h1, h2⟩ := hτ i
    exact ⟨WebGrid.isPath_H hk (by omega) h1 (by omega), WebGrid.map_range'_ne_nil _ (by omega),
      WebGrid.map_range'_ne_nil _ (by omega)⟩
  · -- vertical paths
    intro j
    have hj := j.isLt
    refine ⟨?_, verA_ne_nil (by omega) hk, verB_ne_nil _ _ hk⟩
    rw [← obs61Ver_eq]
    exact isPath_obs61Ver (by omega) (by omega)
  · -- distinct horizontal paths are disjoint
    intro i i' hii
    exact WebGrid.disjoint_H (fun h => hii (τ.injective h))
  · -- distinct vertical paths are disjoint
    intro j j' hjj
    have hj := j.isLt
    have hj' := j'.isLt
    rw [← obs61Ver_eq, ← obs61Ver_eq]
    exact disjoint_obs61Ver (by omega) (by omega) (by omega) (by omega)
      (fun h => hjj (Fin.ext (by omega)))
  · -- the three intersection conditions
    intro i j
    obtain ⟨hi1, hi2⟩ := hτ i
    have hj := j.isLt
    refine ⟨⟨(j.val + 1, 2 * τ i), ?_, ?_⟩, ?_, ⟨(k + (j.val + 1), 2 * τ i), ?_, ?_⟩⟩
    · rw [mem_verA]; dsimp only; omega
    · rw [WebGrid.mem_H2]; dsimp only; omega
    · intro x hx hxH
      rw [mem_verB] at hx
      rw [WebGrid.mem_H] at hxH
      rw [WebGrid.mem_H1]
      omega
    · rw [mem_verB]; dsimp only; omega
    · rw [WebGrid.mem_H1]; dsimp only; omega
  · -- the horizontal paths
    have hf : (fun i => WebGrid.H1 k (τ i) ++ WebGrid.H2 k (τ i)) = obs61Hor k ∘ τ :=
      funext fun i => obs61Hor_eq k (τ i)
    rw [hf, ← Finset.image_image, hτdef, Finset.image_orderEmbOfFin_univ]
  · -- the vertical paths
    have hf : (fun j : Fin k => verA k (j.val + 1) ++ verB k (j.val + 1)) =
        obs61Ver k ∘ fun j : Fin k => j.val + 1 :=
      funext fun j => (obs61Ver_eq k (j.val + 1)).symm
    have hI : Finset.univ.image (fun j : Fin k => j.val + 1) = Finset.Icc 1 k := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨j, rfl⟩
        have := j.isLt
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨⟨x - 1, by omega⟩, by simp only; omega⟩
    rw [hf, ← Finset.image_image, hI]
    rfl

/-! ### G2: minimality from cuts -/

/-- A list from a vertex of `S` to a vertex outside `S` traverses a pair that leaves `S`. -/
theorem exists_listArcs_leaving {V : Type} {S : Finset V} :
    ∀ {P : List V} {u v : V}, P.head? = some u → P.getLast? = some v → u ∈ S → v ∉ S →
      ∃ f ∈ listArcs P, f.1 ∈ S ∧ f.2 ∉ S
  | [], _, _, hu, _, _, _ => by simp at hu
  | [x], u, v, hu, hv, huS, hvS => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu; subst hv; exact absurd huS hvS
  | x :: y :: rest, u, v, hu, hv, huS, hvS => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    by_cases hy : y ∈ S
    · obtain ⟨f, hf, h1, h2⟩ := exists_listArcs_leaving (P := y :: rest) (by simp)
        (by rwa [List.getLast?_cons_cons] at hv) hy hvS
      exact ⟨f, by rw [listArcs_cons_cons]; exact List.mem_cons_of_mem _ hf, h1, h2⟩
    · exact ⟨(x, y), by rw [listArcs_cons_cons]; exact List.mem_cons_self, huS, hy⟩

/-- **G2.** A cut for every arc gives minimality: if for every arc `e` of `D(𝓡)` that is not an arc of
`G` there is a set `S` of vertices that contains `st(𝓡)`, misses `en(𝓡)`, has `e` leaving it, and is
left by at most `|𝓡|` arcs of `D(𝓡 ∪ G)`, then `𝓡` is `G`-minimal (`def:minimal`). Every path of an
`st(𝓡)`-`en(𝓡)`-linkage of `D(𝓡 ∪ G) - e` traverses an arc other than `e` that leaves `S`; these arcs
are distinct (their tails lie on disjoint paths), and there are at most `|𝓡| - 1` of them. -/
theorem isMinimalWrt_of_cuts {V : Type} [DecidableEq V] {𝓡 : Finset (List V)} {G : Digraph V}
    (hcut : ∀ e ∈ (linkGraph 𝓡).arcs, e ∉ G.arcs → ∃ S : Finset V, starts 𝓡 ⊆ S ∧
      Disjoint (ends 𝓡) S ∧ e.1 ∈ S ∧ e.2 ∉ S ∧ (outArcs (linkUnion 𝓡 G).arcs S).card ≤ 𝓡.card) :
    IsMinimalWrt G 𝓡 := by
  classical
  rintro e he heG ⟨L, ⟨⟨hLp, hLd⟩, hLxy⟩, hLc⟩
  obtain ⟨S, hst, hen, he1, he2, hcard⟩ := hcut e he heG
  set O := outArcs (linkUnion 𝓡 G).arcs S with hO
  have heO : e ∈ O := by
    refine mem_outArcs.2 ⟨?_, he1, he2⟩
    simp only [linkUnion, Digraph.union_arcs]
    exact Finset.mem_union_left _ he
  -- an arc leaving `S` on each path of `L`
  have hpick : ∀ Q ∈ L, ∃ f ∈ listArcs Q, f ∈ O.erase e := by
    intro Q hQ
    obtain ⟨⟨x, hx, hQx⟩, ⟨y, hy, hQy⟩⟩ := hLxy Q hQ
    obtain ⟨f, hf, hf1, hf2⟩ := exists_listArcs_leaving hQx hQy (hst hx)
      (fun hyS => Finset.disjoint_left.1 hen hy hyS)
    have hfA := (isChain_iff_listArcs.1 (hLp Q hQ).1.2.2) f hf
    simp only [Digraph.deleteArc_arcs] at hfA
    obtain ⟨hne, hfU⟩ := Finset.mem_erase.1 hfA
    exact ⟨f, hf, Finset.mem_erase.2 ⟨hne, mem_outArcs.2 ⟨hfU, hf1, hf2⟩⟩⟩
  have : Nonempty (V × V) := ⟨e⟩
  choose! φ hφ hφO using hpick
  have hinj : Set.InjOn φ (L : Set (List V)) := by
    intro Q hQ Q' hQ' h
    by_contra hne
    have h1 : (φ Q).1 ∈ Q.toFinset := List.mem_toFinset.2 (fst_mem_of_mem_listArcs (hφ Q hQ))
    have h2 : (φ Q').1 ∈ Q'.toFinset :=
      List.mem_toFinset.2 (fst_mem_of_mem_listArcs (hφ Q' hQ'))
    rw [← h] at h2
    exact Finset.disjoint_left.1 (hLd hQ hQ' hne) h1 h2
  have hle : L.card ≤ (O.erase e).card :=
    Finset.card_le_card_of_injOn φ (fun Q hQ => hφO Q hQ) hinj
  have h2 := Finset.card_erase_add_one heO
  omega

/-! ### G3: the level cut -/

/-- **G3.** The level cut in `G_{2k}` for any set `𝓗` of kept horizontal paths: for the arc `e` of a
kept path from level `l + 1` to level `l`, the set of the vertices of level `> l` contains the starts
(level `2k`), misses the ends (level `1`), and is left only by the arcs from level `l + 1` to level `l`
of the kept paths, one for each kept path. -/
theorem obs61_cut {k : ℕ} (hk : 1 ≤ k) {𝓗 : Finset (List (ℕ × ℕ))} (h𝓗 : 𝓗 ⊆ obs61H k) :
    ∀ e ∈ (linkGraph 𝓗).arcs, e ∉ (linkGraph (obs61V k)).arcs → ∃ S : Finset (ℕ × ℕ),
      starts 𝓗 ⊆ S ∧ Disjoint (ends 𝓗) S ∧ e.1 ∈ S ∧ e.2 ∉ S ∧
      (outArcs (linkUnion 𝓗 (linkGraph (obs61V k))).arcs S).card ≤ 𝓗.card := by
  have hmem : ∀ Q ∈ 𝓗, ∃ t, 1 ≤ t ∧ t ≤ k ∧ Q = obs61Hor k t := by
    intro Q hQ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (h𝓗 hQ)
    rw [Finset.mem_Icc] at ht
    exact ⟨t, ht.1, ht.2, rfl⟩
  intro e he _
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  obtain ⟨t, ht1, ht2, rfl⟩ := hmem Q hQ
  obtain ⟨b, hb, rfl⟩ := mem_listArcs_obs61Hor.1 (mem_listGraph_arcs.1 heQ).1
  -- the level `l = 2k - (b + 1)`
  refine ⟨WebGrid.above (2 * k) (2 * k - (b + 1)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨Q', hQ', hQ'x⟩ := mem_starts.1 hx
    obtain ⟨t', ht'1, ht'2, rfl⟩ := hmem Q' hQ'
    rw [StartsAt, head?_obs61Hor hk, Option.some.injEq] at hQ'x
    subst hQ'x
    rw [WebGrid.mem_above]
    dsimp only
    omega
  · rw [Finset.disjoint_left]
    intro x hx hxS
    obtain ⟨Q', hQ', hQ'x⟩ := mem_ends.1 hx
    obtain ⟨t', ht'1, ht'2, rfl⟩ := hmem Q' hQ'
    rw [EndsAt, getLast?_obs61Hor hk, Option.some.injEq] at hQ'x
    subst hQ'x
    rw [WebGrid.mem_above] at hxS
    dsimp only at hxS
    omega
  · rw [WebGrid.mem_above]
    dsimp only
    omega
  · rw [WebGrid.mem_above]
    dsimp only
    omega
  · -- the arcs leaving `S`: one for each kept path
    set l := 2 * k - (b + 1) with hl
    have hl1 : 1 ≤ l := by omega
    have hl2 : l + 1 ≤ 2 * k := by omega
    refine Finset.card_le_card_of_injOn (fun f => obs61Hor k (f.1.2 / 2)) ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, mem_outArcs] at hf
      obtain ⟨hfU, hf1, hf2⟩ := hf
      simp only [linkUnion, Digraph.union_arcs, Finset.mem_union] at hfU
      rcases hfU with hH | hW
      · obtain ⟨Q', hQ', hfQ'⟩ := mem_linkGraph_arcs.1 hH
        obtain ⟨t', ht'1, ht'2, rfl⟩ := hmem Q' hQ'
        obtain ⟨b', hb', rfl⟩ := mem_listArcs_obs61Hor.1 (mem_listGraph_arcs.1 hfQ').1
        rw [Finset.mem_coe]
        have : 2 * t' / 2 = t' := by omega
        simp only [this]
        exact hQ'
      · exfalso
        obtain ⟨Q', hQ', hfQ'⟩ := mem_linkGraph_arcs.1 hW
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hQ'
        rw [Finset.mem_Icc] at hp
        have hc := (isChain_iff_listArcs.1 (isChain_obs61Ver hp.1 hp.2)) f
          (mem_listGraph_arcs.1 hfQ').1
        have hv := Digraph.snd_mem_verts hc.1
        rw [WebGrid.mem_cylGrid_verts] at hv
        rw [WebGrid.mem_above] at hf1 hf2
        exact hf2 ⟨hv, lt_of_lt_of_le hf1.2 hc.2⟩
    · -- an arc leaving `S` is determined by its column
      have hform : ∀ f ∈ outArcs (linkUnion 𝓗 (linkGraph (obs61V k))).arcs
          (WebGrid.above (2 * k) l), ∃ t', f = ((l + 1, 2 * t'), (l, 2 * t')) := by
        intro f hf
        rw [mem_outArcs] at hf
        obtain ⟨hfU, hf1, hf2⟩ := hf
        simp only [linkUnion, Digraph.union_arcs, Finset.mem_union] at hfU
        rcases hfU with hH | hW
        · obtain ⟨Q', hQ', hfQ'⟩ := mem_linkGraph_arcs.1 hH
          obtain ⟨t', ht'1, ht'2, rfl⟩ := hmem Q' hQ'
          obtain ⟨b', hb', rfl⟩ := mem_listArcs_obs61Hor.1 (mem_listGraph_arcs.1 hfQ').1
          rw [WebGrid.mem_above] at hf1 hf2
          dsimp only at hf1 hf2
          refine ⟨t', ?_⟩
          simp only [Prod.mk.injEq, and_true]
          omega
        · exfalso
          obtain ⟨Q', hQ', hfQ'⟩ := mem_linkGraph_arcs.1 hW
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hQ'
          rw [Finset.mem_Icc] at hp
          have hc := (isChain_iff_listArcs.1 (isChain_obs61Ver hp.1 hp.2)) f
            (mem_listGraph_arcs.1 hfQ').1
          have hv := Digraph.snd_mem_verts hc.1
          rw [WebGrid.mem_cylGrid_verts] at hv
          rw [WebGrid.mem_above] at hf1 hf2
          exact hf2 ⟨hv, lt_of_lt_of_le hf1.2 hc.2⟩
      intro f hf f' hf' h
      obtain ⟨s, rfl⟩ := hform f hf
      obtain ⟨s', rfl⟩ := hform f' hf'
      have hs := obs61Hor_injective hk h
      simp only at hs
      have : s = s' := by omega
      rw [this]

/-! ### T1: restriction of a `2`-horizontal web -/

/-- A `2`-horizontal web of [HKMM26b] stays one when horizontal paths are removed: the decompositions
of the remaining paths and the conditions on them are unchanged. -/
theorem isTwoHorizontalWebHKMM26b_subset {V : Type} [DecidableEq V] {D : Digraph V}
    {𝓗 𝓗' 𝓥 : Finset (List V)} (h : IsTwoHorizontalWebHKMM26b D 𝓗 𝓥) (h' : 𝓗' ⊆ 𝓗) :
    IsTwoHorizontalWebHKMM26b D 𝓗' 𝓥 := by
  obtain ⟨⟨hH, hV, hX⟩, h₁, h₂, v₁, v₂, hdH, hdV, hc⟩ := h
  exact ⟨⟨IsLinkage.subset hH h', hV, fun Q hQ P hP => hX Q hQ P (h' hP)⟩, h₁, h₂, v₁, v₂,
    fun P hP => hdH P (h' hP), hdV, fun P hP Q hQ => hc P (h' hP) Q hQ⟩

end Paper.Lib.WebGrid61
