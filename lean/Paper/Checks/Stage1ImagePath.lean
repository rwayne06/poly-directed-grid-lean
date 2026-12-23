import Paper.Checks.Stage1

/-!
# Check for Section 11 (`sec:stage1`): the hypotheses of the step `thm_core.part_core_4.image_path`

The step needs a path of well-linked sets of width `4w ≥ 4` with clusters `S_1, …, S_{ℓ+3}` inside the
union `D'(𝒢'_p ∪ 𝒢'_{p'})` of two linkages of the routing digraph `D'`, entered along one of them. In a
union of two linkages every vertex has in- and out-degree at most `2`, so the clusters cannot be complete
bipartite digraphs; they are directed grids here.

* `gridD g m`: the directed grid on `{0, …, m}²` without the corner `(m, 0)` (arcs downwards on the
  columns `x < m`, to the right on the rows `1 ≤ y ≤ m`), embedded by a map `g` injective on its
  vertices. Its column tops
  `A = {g(x,0) | x < m}` are well-linked to its row ends `B = {g(m,y) | 1 ≤ y ≤ m}`
  (`wellLinkedTo_gridD`): for `X' ⊆ A`, `Y' ⊆ B` of size `k`, the `t`-th column from the left goes down
  to the `t`-th row from the bottom and then right (L-shaped paths, pairwise disjoint).
* `lift3 u L v = [u⁺] ++ L ++ [v⁻]`: a path of the routing digraph of a complete digraph, for any list
  `L` of distinct vertices outside `𝕏` (`isPath_lift3`).
* The instance (`ipD`, four nodes with blocks of size `20` in the complete digraph on `{0, …, 239}`,
  `𝒥 = {(0,1), (2,3)}`): four grids with `m = 4` on the vertices `80 + 32 i + 6 x + y`; the linkage
  `𝒯 = 𝒢'_{01}` consists of the lifts of the sixteen rows and of four trivial lifts, the linkage
  `𝒱 = 𝒢'_{23}` of the lifts of the sixteen columns (the column `x` of the grid `i ≥ 2` starts at the row
  end `(4, x+1)` of the grid `i - 1`, which gives the joining linkages) and of four exit paths through the
  row ends of the last grid. The clusters `S_1, …, S_4` form a path of well-linked sets of width `4` in
  `D'(𝒯 ∪ 𝒱)`, entered along `𝒱` ((D1): the columns of `S_1` and the exit paths). So the witness has
  `w = 1` and `ℓ = 1`, in the range of `thm:core` (the clusters are `S_1, …, S_{ℓ+3}`).
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Statements ES1

namespace ES1

/-! ### The directed grid and its well-linkedness -/

/-- The vertices of the grid: `(x, y)` with `x < m`, `y ≤ m` (columns), and `(m, y)` with
`1 ≤ y ≤ m` (row ends). -/
def gV (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m ×ˢ Finset.range (m + 1)) ∪ ({m} ×ˢ Finset.Icc 1 m)

theorem mem_gV {m : ℕ} {v : ℕ × ℕ} :
    v ∈ gV m ↔ (v.1 < m ∧ v.2 ≤ m) ∨ (v.1 = m ∧ 1 ≤ v.2 ∧ v.2 ≤ m) := by
  obtain ⟨a, b⟩ := v
  simp only [gV, Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    Finset.mem_Icc]
  omega

/-- The arcs of the grid: down on the columns, right on the rows `1, …, m`. -/
def gA (m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (Finset.range m ×ˢ Finset.range m).image (fun p => (p, (p.1, p.2 + 1))) ∪
    (Finset.range m ×ˢ Finset.Icc 1 m).image (fun p => (p, (p.1 + 1, p.2)))

theorem mem_gA {m : ℕ} {u v : ℕ × ℕ} :
    (u, v) ∈ gA m ↔ (u.1 < m ∧ u.2 < m ∧ v = (u.1, u.2 + 1)) ∨
      (u.1 < m ∧ 1 ≤ u.2 ∧ u.2 ≤ m ∧ v = (u.1 + 1, u.2)) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [gA, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (⟨x, y, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ | ⟨x, y, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩) <;>
      subst h3 h4 <;> omega
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨a, b, ⟨h1, h2⟩, ⟨rfl, rfl⟩, h3.symm, h4.symm⟩
    · exact Or.inr ⟨a, b, ⟨h1, h2, h3⟩, ⟨rfl, rfl⟩, h4.symm, h5.symm⟩

theorem gA_sub {m : ℕ} {u v : ℕ × ℕ} (h : (u, v) ∈ gA m) : u ∈ gV m ∧ v ∈ gV m := by
  rw [mem_gA] at h
  rw [mem_gV, mem_gV]
  rcases h with ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;> simp only <;> omega

theorem gA_ne {m : ℕ} {u v : ℕ × ℕ} (h : (u, v) ∈ gA m) : u ≠ v := by
  rw [mem_gA] at h
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> intro h' <;> simp [Prod.ext_iff] at h'

variable {V : Type} [DecidableEq V]

/-- The grid embedded by a map `g` injective on its vertices. -/
def gridD (g : ℕ × ℕ → V) (m : ℕ) (hg : Set.InjOn g (gV m)) : Digraph V where
  verts := (gV m).image g
  arcs := (gA m).image (fun e => (g e.1, g e.2))
  arcs_sub := by
    intro e he
    obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 he
    exact ⟨Finset.mem_image_of_mem g (gA_sub h).1, Finset.mem_image_of_mem g (gA_sub h).2⟩
  loopless := by
    intro e he
    obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.1 he
    exact fun h' => gA_ne h (hg (Finset.mem_coe.2 (gA_sub h).1) (Finset.mem_coe.2 (gA_sub h).2) h')

/-! #### Lists of the form `f 0, …, f (n-1)` -/

omit [DecidableEq V] in
theorem isWalk_map_range' {D : Digraph V} {n : ℕ} {f : ℕ → V} (hn : n ≠ 0)
    (hv : ∀ k < n, f k ∈ D.verts) (ha : ∀ k, k + 1 < n → (f k, f (k + 1)) ∈ D.arcs) :
    IsWalk D ((List.range n).map f) := by
  refine ⟨by simpa using hn, ?_, ?_⟩
  · intro v hv'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv'
    exact hv k (List.mem_range.1 hk)
  · rw [List.isChain_map, List.isChain_range]
    intro k hk
    exact ha k (by omega)

omit [DecidableEq V] in
theorem nodup_map_range' {n : ℕ} {f : ℕ → V} (hf : ∀ a < n, ∀ b < n, f a = f b → a = b) :
    ((List.range n).map f).Nodup :=
  List.Nodup.map_on (fun a ha b hb h => hf a (List.mem_range.1 ha) b (List.mem_range.1 hb) h)
    List.nodup_range

omit [DecidableEq V] in
theorem startsAt_map_range' {n : ℕ} {f : ℕ → V} (hn : n ≠ 0) :
    StartsAt ((List.range n).map f) (f 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [StartsAt, List.range_succ_eq_map]

omit [DecidableEq V] in
theorem endsAt_map_range' {n : ℕ} {f : ℕ → V} (hn : n ≠ 0) :
    EndsAt ((List.range n).map f) (f (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [EndsAt, List.range_succ, List.getLast?_append]

omit [DecidableEq V] in
/-- Consecutive entries of `f 0, …, f (n-1)` form a traversed arc. -/
theorem mem_listArcs_map_range_of_lt {f : ℕ → V} :
    ∀ {n k : ℕ}, k + 1 < n → (f k, f (k + 1)) ∈ listArcs ((List.range n).map f)
  | 0, _, h => absurd h (by omega)
  | n + 1, k, h => by
    rw [List.range_succ, List.map_append, mem_listArcs_append]
    by_cases hk : k + 1 < n
    · exact Or.inl (mem_listArcs_map_range_of_lt hk)
    · have hkn : k + 1 = n := by omega
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · have := endsAt_map_range' (f := f) (n := n) (by omega)
        rw [EndsAt] at this
        rw [this, show n - 1 = k by omega]
      · simp [hkn]

omit [DecidableEq V] in
theorem listArcs_map' {W : Type} (f : V → W) :
    ∀ L : List V, listArcs (L.map f) = (listArcs L).map (fun e => (f e.1, f e.2))
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    rw [List.map_cons, List.map_cons, listArcs_cons_cons, listArcs_cons_cons, ← List.map_cons,
      listArcs_map' f (b :: L), List.map_cons]

/-! #### L-shaped paths -/

/-- The L-shaped path from the top of the column `x` down to the row `y` and then right to the end of
the row: its `k`-th point. -/
def Lf (x y k : ℕ) : ℕ × ℕ := if k ≤ y then (x, k) else (x + (k - y), y)

/-- The number of points of the L-shaped path. -/
def Ln (m x y : ℕ) : ℕ := y + 1 + (m - x)

/-- The L-shaped path, embedded by `g`. -/
def Lpath (g : ℕ × ℕ → V) (m x y : ℕ) : List V := (List.range (Ln m x y)).map (fun k => g (Lf x y k))

theorem Lf_mem_gV {m x y k : ℕ} (hx : x < m) (hy1 : 1 ≤ y) (hym : y ≤ m) (hk : k < Ln m x y) :
    Lf x y k ∈ gV m := by
  unfold Lf Ln at *
  rw [mem_gV]
  split_ifs <;> dsimp only <;> omega

theorem Lf_arc {m x y k : ℕ} (hx : x < m) (hy1 : 1 ≤ y) (hym : y ≤ m) (hk : k + 1 < Ln m x y) :
    (Lf x y k, Lf x y (k + 1)) ∈ gA m := by
  unfold Ln at hk
  rw [mem_gA]
  by_cases h : k + 1 ≤ y
  · have e1 : Lf x y k = (x, k) := by unfold Lf; rw [ite_eq_left (by omega)]
    have e2 : Lf x y (k + 1) = (x, k + 1) := by unfold Lf; rw [ite_eq_left h]
    rw [e1, e2]
    refine Or.inl ⟨hx, ?_, rfl⟩
    show k < m; omega
  · by_cases h' : k ≤ y
    · have e1 : Lf x y k = (x, y) := by unfold Lf; rw [ite_eq_left h']; congr 1; omega
      have e2 : Lf x y (k + 1) = (x + 1, y) := by
        unfold Lf; rw [ite_eq_right h]; congr 1; omega
      rw [e1, e2]
      exact Or.inr ⟨hx, hy1, hym, rfl⟩
    · have e1 : Lf x y k = (x + (k - y), y) := by unfold Lf; rw [ite_eq_right h']
      have e2 : Lf x y (k + 1) = (x + (k - y) + 1, y) := by
        unfold Lf; rw [ite_eq_right h]; congr 1; omega
      rw [e1, e2]
      refine Or.inr ⟨?_, hy1, hym, rfl⟩
      show x + (k - y) < m; omega

theorem isPath_Lpath {g : ℕ × ℕ → V} {m : ℕ} (hg : Set.InjOn g (gV m)) {x y : ℕ} (hx : x < m)
    (hy1 : 1 ≤ y) (hym : y ≤ m) : IsPath (gridD g m hg) (Lpath g m x y) := by
  refine ⟨isWalk_map_range' (by unfold Ln; omega) (fun k hk => ?_) (fun k hk => ?_),
    nodup_map_range' (fun a ha b hb h => ?_)⟩
  · exact Finset.mem_image_of_mem g (Lf_mem_gV hx hy1 hym hk)
  · exact Finset.mem_image.2 ⟨_, Lf_arc hx hy1 hym hk, rfl⟩
  · have h' := hg (Finset.mem_coe.2 (Lf_mem_gV hx hy1 hym ha)) (Finset.mem_coe.2 (Lf_mem_gV hx hy1 hym hb)) h
    simp only [Lf] at h'
    split_ifs at h' <;> simp only [Prod.mk.injEq] at h' <;> omega

omit [DecidableEq V] in
theorem startsAt_Lpath {g : ℕ × ℕ → V} {m x y : ℕ} : StartsAt (Lpath g m x y) (g (x, 0)) := by
  have := startsAt_map_range' (f := fun k => g (Lf x y k)) (n := Ln m x y) (by unfold Ln; omega)
  rw [show Lf x y 0 = (x, 0) by simp [Lf]] at this
  exact this

omit [DecidableEq V] in
theorem endsAt_Lpath {g : ℕ × ℕ → V} {m x y : ℕ} (hx : x < m) : EndsAt (Lpath g m x y) (g (m, y)) := by
  have := endsAt_map_range' (f := fun k => g (Lf x y k)) (n := Ln m x y) (by unfold Ln; omega)
  have e1 : Ln m x y - 1 = y + (m - x) := by unfold Ln; omega
  have e2 : Lf x y (y + (m - x)) = (m, y) := by
    have : ¬ (y + (m - x) ≤ y) := by omega
    unfold Lf; rw [ite_eq_right this]; congr 1; omega
  rw [e1, e2] at this
  exact this

/-- L-shaped paths from columns `x₁ < x₂` to rows `y₁ > y₂` are disjoint. -/
theorem Lpath_disjoint {g : ℕ × ℕ → V} {m : ℕ} (hg : Set.InjOn g (gV m)) {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ < x₂) (hy : y₂ < y₁) (hx₂ : x₂ < m) (hy₂ : 1 ≤ y₂) (hy₁ : y₁ ≤ m) :
    Disjoint (Lpath g m x₁ y₁).toFinset (Lpath g m x₂ y₂).toFinset := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [Lpath, List.mem_toFinset, List.mem_map, List.mem_range] at hv hv'
  obtain ⟨k, hk, rfl⟩ := hv
  obtain ⟨k', hk', he⟩ := hv'
  have h' := hg (Finset.mem_coe.2 (Lf_mem_gV hx₂ hy₂ (by omega) hk'))
    (Finset.mem_coe.2 (Lf_mem_gV (by omega) (by omega) hy₁ hk)) he
  unfold Ln at hk hk'
  simp only [Lf] at h'
  split_ifs at h' <;> simp only [Prod.mk.injEq] at h' <;> omega

/-- The column tops of the grid are well-linked to its row ends. -/
theorem wellLinkedTo_gridD {g : ℕ × ℕ → V} {m : ℕ} (hg : Set.InjOn g (gV m)) :
    WellLinkedTo (gridD g m hg) ((Finset.range m).image (fun x => g (x, 0)))
      ((Finset.Icc 1 m).image (fun y => g (m, y))) := by
  classical
  intro X' hX' Y' hY' hc
  set CX := (Finset.range m).filter (fun x => g (x, 0) ∈ X') with hCXdef
  set RY := (Finset.Icc 1 m).filter (fun y => g (m, y) ∈ Y') with hRYdef
  have hinjA : Set.InjOn (fun x => g (x, 0)) (Finset.range m : Set ℕ) := by
    intro a ha b hb h
    have := hg (Finset.mem_coe.2 (mem_gV.2 (Or.inl ⟨Finset.mem_range.1 ha, by omega⟩)))
      (Finset.mem_coe.2 (mem_gV.2 (Or.inl ⟨Finset.mem_range.1 hb, by omega⟩))) h
    simpa using this
  have hinjB : Set.InjOn (fun y => g (m, y)) (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_Icc.1 ha
    have hb' := Finset.mem_Icc.1 hb
    have := hg (Finset.mem_coe.2 (mem_gV.2 (Or.inr ⟨rfl, ha'.1, ha'.2⟩)))
      (Finset.mem_coe.2 (mem_gV.2 (Or.inr ⟨rfl, hb'.1, hb'.2⟩))) h
    simpa using this
  have hX'eq : X' = CX.image (fun x => g (x, 0)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hX' hv)
      exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hv⟩, rfl⟩
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hx).2
  have hY'eq : Y' = RY.image (fun y => g (m, y)) := by
    ext v
    constructor
    · intro hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hY' hv)
      exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy, hv⟩, rfl⟩
    · intro hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_filter.1 hy).2
  have hCX : CX.card = X'.card := by
    rw [hX'eq, Finset.card_image_of_injOn (hinjA.mono (by
      intro x hx; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1))]
  have hRY : RY.card = X'.card := by
    rw [hc, hY'eq, Finset.card_image_of_injOn (hinjB.mono (by
      intro y hy; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1))]
  set k := X'.card
  let cx := CX.orderEmbOfFin hCX
  let ry := RY.orderEmbOfFin hRY
  have hcx : ∀ t, cx t < m ∧ g (cx t, 0) ∈ X' := fun t => by
    have := Finset.mem_filter.1 (Finset.orderEmbOfFin_mem CX hCX t)
    exact ⟨Finset.mem_range.1 this.1, this.2⟩
  have hry : ∀ t, (1 ≤ ry t ∧ ry t ≤ m) ∧ g (m, ry t) ∈ Y' := fun t => by
    have := Finset.mem_filter.1 (Finset.orderEmbOfFin_mem RY hRY t)
    exact ⟨Finset.mem_Icc.1 this.1, this.2⟩
  let path : Fin k → List V := fun t => Lpath g m (cx t) (ry (Fin.rev t))
  have hdisj : ∀ s t : Fin k, s < t → Disjoint (path s).toFinset (path t).toFinset := by
    intro s t hst
    have h1 : cx s < cx t := cx.strictMono hst
    have h2 : ry (Fin.rev t) < ry (Fin.rev s) := ry.strictMono (Fin.rev_lt_rev.2 hst)
    exact Lpath_disjoint hg h1 h2 (hcx t).1 (hry _).1.1 (hry _).1.2
  have hpinj : Function.Injective path := by
    intro s t h
    have h1 : StartsAt (path s) (g (cx s, 0)) := startsAt_Lpath
    have h2 : StartsAt (path t) (g (cx t, 0)) := startsAt_Lpath
    rw [h] at h1
    rw [StartsAt] at h1 h2
    rw [h1] at h2
    have h3 := Option.some.inj h2
    have := hinjA (Finset.mem_coe.2 (Finset.mem_range.2 (hcx s).1))
      (Finset.mem_coe.2 (Finset.mem_range.2 (hcx t).1)) h3
    exact cx.injective this
  refine ⟨Finset.univ.image path, ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_Lpath hg (hcx t).1 (hry _).1.1 (hry _).1.2
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hst : s ≠ t := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hst with h | h
    · exact hdisj s t h
    · exact (hdisj t s h).symm
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨_, (hcx t).2, startsAt_Lpath⟩, ⟨_, (hry _).2, endsAt_Lpath (hcx t).1⟩⟩
  · rw [Finset.card_image_of_injective _ hpinj, Finset.card_univ, Fintype.card_fin]

/-! ### Lifted paths in the routing digraph of a complete digraph -/

/-- The path `u⁺, L, v⁻` of the routing digraph. -/
def lift3 (u : V) (L : List V) (v : V) : List (RVert V) :=
  RVert.plus u :: (L.map RVert.orig ++ [RVert.minus v])

omit [DecidableEq V] in
theorem mem_lift3 {u v : V} {L : List V} {w : RVert V} :
    w ∈ lift3 u L v ↔ w = RVert.plus u ∨ (∃ a ∈ L, w = RVert.orig a) ∨ w = RVert.minus v := by
  simp only [lift3, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨a, ha, rfl⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr h)

omit [DecidableEq V] in
theorem startsAt_lift3 {u v : V} {L : List V} : StartsAt (lift3 u L v) (RVert.plus u) := rfl

omit [DecidableEq V] in
theorem endsAt_lift3 {u v : V} {L : List V} : EndsAt (lift3 u L v) (RVert.minus v) := by
  simp [lift3, EndsAt, List.getLast?_cons, List.getLast?_append]

omit [DecidableEq V] in
/-- The arcs of `L` are traversed by its lift. -/
theorem mem_listArcs_lift3 {u v a b : V} {L : List V} (h : (a, b) ∈ listArcs L) :
    (RVert.orig a, RVert.orig b) ∈ listArcs (lift3 u L v) := by
  rw [lift3, ← List.singleton_append, mem_listArcs_append, mem_listArcs_append, listArcs_map']
  exact Or.inr (Or.inl (Or.inl (List.mem_map.2 ⟨(a, b), h, rfl⟩)))

theorem mem_routingDigraph_arcs {D : Digraph V} {X Sp Sm : Finset V} {x y : RVert V} :
    (x, y) ∈ (routingDigraph D X Sp Sm).arcs ↔ x ∈ routingVerts D X Sp Sm ∧
      y ∈ routingVerts D X Sp Sm ∧ (x.base, y.base) ∈ D.arcs ∧ ¬ x.IsMinus ∧ ¬ y.IsPlus := by
  simp only [routingDigraph, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem orig_mem_routingVerts {D : Digraph V} {X Sp Sm : Finset V} {a : V} (ha : a ∈ D.verts)
    (hX : a ∉ X) : RVert.orig a ∈ routingVerts D X Sp Sm := by
  unfold routingVerts
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inl ⟨a, Finset.mem_sdiff.2 ⟨ha, hX⟩, rfl⟩)

theorem plus_mem_routingVerts {D : Digraph V} {X Sp Sm : Finset V} {u : V} (hu : u ∈ Sp) :
    RVert.plus u ∈ routingVerts D X Sp Sm := by
  unfold routingVerts
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inl (Or.inr ⟨u, hu, rfl⟩)

theorem minus_mem_routingVerts {D : Digraph V} {X Sp Sm : Finset V} {v : V} (hv : v ∈ Sm) :
    RVert.minus v ∈ routingVerts D X Sp Sm := by
  unfold routingVerts
  simp only [Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨v, hv, rfl⟩

/-- The lift of a list of distinct vertices outside `X` is a path of the routing digraph of a complete
digraph. -/
theorem isPath_lift3 {s X Sp Sm : Finset V} {u v : V} {L : List V}
    (hu : u ∈ Sp) (hv : v ∈ Sm) (hus : u ∈ s) (hvs : v ∈ s) (huv : u ≠ v)
    (hL : ∀ a ∈ L, a ∈ s ∧ a ∉ X) (hnd : L.Nodup) (huL : u ∉ L) (hvL : v ∉ L) :
    IsPath (routingDigraph (kD s) X Sp Sm) (lift3 u L v) := by
  have horig : ∀ a ∈ L, RVert.orig a ∈ routingVerts (kD s) X Sp Sm :=
    fun a ha => orig_mem_routingVerts (hL a ha).1 (hL a ha).2
  refine ⟨⟨by simp [lift3], ?_, ?_⟩, ?_⟩
  · intro w hw
    rcases mem_lift3.1 hw with rfl | ⟨a, ha, rfl⟩ | rfl
    · exact plus_mem_routingVerts hu
    · exact horig a ha
    · exact minus_mem_routingVerts hv
  · unfold lift3
    rw [List.isChain_cons, List.isChain_append, List.isChain_map]
    refine ⟨?_, ?_, List.isChain_singleton _, ?_⟩
    · intro y hy
      rcases L with _ | ⟨a, L'⟩
      · simp only [List.map_nil, List.nil_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hy
        subst hy
        exact mem_routingDigraph_arcs.2 ⟨plus_mem_routingVerts hu, minus_mem_routingVerts hv,
          mem_kD_arcs.2 ⟨hus, hvs, huv⟩, by simp [RVert.IsMinus], by simp [RVert.IsPlus]⟩
      · simp only [List.map_cons, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hy
        subst hy
        have ha : a ∈ a :: L' := List.mem_cons_self
        exact mem_routingDigraph_arcs.2 ⟨plus_mem_routingVerts hu, horig a ha,
          mem_kD_arcs.2 ⟨hus, (hL a ha).1, fun h => huL (by have h' : u = a := h; exact h' ▸ ha)⟩, by simp [RVert.IsMinus],
          by simp [RVert.IsPlus]⟩
    · refine List.Pairwise.isChain (List.Pairwise.imp_of_mem ?_ hnd)
      intro a b ha hb hab
      exact mem_routingDigraph_arcs.2 ⟨horig a ha, horig b hb,
        mem_kD_arcs.2 ⟨(hL a ha).1, (hL b hb).1, hab⟩, by simp [RVert.IsMinus],
        by simp [RVert.IsPlus]⟩
    · intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [List.getLast?_map] at hx
      obtain ⟨a, ha, rfl⟩ := Option.mem_map.1 hx
      have ha' : a ∈ L := List.mem_of_mem_getLast? ha
      exact mem_routingDigraph_arcs.2 ⟨horig a ha', minus_mem_routingVerts hv,
        mem_kD_arcs.2 ⟨(hL a ha').1, hvs, fun h => hvL (by have h' : a = v := h; exact h' ▸ ha')⟩, by simp [RVert.IsMinus],
        by simp [RVert.IsPlus]⟩
  · unfold lift3
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨by simp, hnd.map (fun _ _ h => RVert.orig.inj h), List.nodup_singleton _, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_singleton] at ha hb
    obtain ⟨c, -, rfl⟩ := ha
    subst hb
    simp

/-! ### Node systems and pair linkages of blocks in a larger complete digraph -/

theorem mem_XX_blockNS {n c v : ℕ} (hv : v ∈ (blockNS n c).XX) : v < c * n := by
  unfold NodeSystem.XX at hv
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hv
  exact Finset.mem_range.1 (blk_subset_range i.2 hi)

theorem isNodeSystem_blockNS_kD {n c L : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hL : c * n ≤ L) :
    IsNodeSystem (kD (Finset.range L)) (blockNS n c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isNodeSystem_blockNS hn hc
  exact ⟨h1, fun i => IsSubgraph.trans (h2 i) (kD_mono (Finset.range_subset_range.2 hL)), h3, h4, h5, h6⟩

theorem isPairLinkages_blockC_kD {n c L : ℕ} (hc : 1 ≤ c) {J : Finset (Fin n × Fin n)}
    (hJ : ∀ p ∈ J, p.1 ≠ p.2) (hL : c * n ≤ L) :
    IsPairLinkages (kD (Finset.range L)) (Finset.range L) (blockNS n c) J c (blockC n c) := by
  refine ⟨hc, hJ, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := blockC_props (c := c) (hJ p hp)
  have hl := IsXYLinkage.mono (kD_mono (Finset.range_subset_range.2 hL)) h1
  refine ⟨kD_isAnchored hl.1, hl, h2, ?_⟩
  intro Q hQ v hv _
  obtain ⟨t, _, rfl⟩ := mem_blockC.1 hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_starts_blockC {n c t : ℕ} {p : Fin n × Fin n} (ht : t < c) :
    c * (p.1 : ℕ) + t ∈ starts (blockC n c p) :=
  mem_starts_of_startsAt (mem_blockC.2 ⟨t, ht, rfl⟩) rfl

theorem mem_ends_blockC {n c t : ℕ} {p : Fin n × Fin n} (ht : t < c) :
    c * (p.2 : ℕ) + t ∈ ends (blockC n c p) :=
  mem_ends_of_endsAt (mem_blockC.2 ⟨t, ht, rfl⟩) rfl

/-! ### The instance -/

/-- The point `(x, y)` of the grid `i`, as the vertex `80 + 32 i + 6 x + y` of `D`. -/
def enc (i x y : ℕ) : ℕ := 80 + 32 * i + 6 * x + y

/-- The grid `i`, embedded as original vertices of the routing digraph. -/
def gi (i : ℕ) (v : ℕ × ℕ) : RVert ℕ := RVert.orig (enc i v.1 v.2)

theorem enc_inj {i x y j x' y' : ℕ} (hx : x ≤ 4) (hy : y ≤ 5) (hx' : x' ≤ 4) (hy' : y' ≤ 5)
    (h : enc i x y = enc j x' y') : i = j ∧ x = x' ∧ y = y' := by
  unfold enc at h
  have e1 : 32 * i ≤ 32 * j + 29 := by omega
  have e2 : 32 * j ≤ 32 * i + 29 := by omega
  have hij : i = j := by omega
  subst hij
  have e3 : 6 * x ≤ 6 * x' + 5 := by omega
  have e4 : 6 * x' ≤ 6 * x + 5 := by omega
  have hxx : x = x' := by omega
  subst hxx
  exact ⟨rfl, rfl, by omega⟩

theorem gi_eq {i j : ℕ} {v w : ℕ × ℕ} (hv : v ∈ gV 4) (hw : w ∈ gV 4) (h : gi i v = gi j w) :
    i = j ∧ v = w := by
  rw [mem_gV] at hv hw
  obtain ⟨a, b⟩ := v
  obtain ⟨c, d⟩ := w
  simp only [gi, RVert.orig.injEq] at h hv hw
  obtain ⟨h1, h2, h3⟩ := enc_inj (by omega) (by omega) (by omega) (by omega) h
  exact ⟨h1, Prod.ext h2 h3⟩

theorem gi_injOn (i : ℕ) : Set.InjOn (gi i) (gV 4) := fun _ hv _ hw h => (gi_eq hv hw h).2

/-- The cluster `S_i`: the grid `i`. -/
def ipS (i : ℕ) : Digraph (RVert ℕ) := gridD (gi i) 4 (gi_injOn i)

/-- `A(S_i)`: the column tops of the grid `i`. -/
def ipA (i : ℕ) : Finset (RVert ℕ) := (Finset.range 4).image (fun x => gi i (x, 0))

/-- `B(S_i)`: the row ends of the grid `i`. -/
def ipB (i : ℕ) : Finset (RVert ℕ) := (Finset.Icc 1 4).image (fun y => gi i (4, y))

/-- `𝓟_i`: the arcs from the row end `(4, x+1)` of the grid `i` to the column top `(x, 0)` of the grid
`i + 1`. -/
def ipP (i : ℕ) : Finset (List (RVert ℕ)) :=
  (Finset.range 4).image (fun x => [gi i (4, x + 1), gi (i + 1) (x, 0)])

/-- The path of well-linked sets of the instance (clusters `1, 2, 3, 4`). -/
def ipq : WLData (RVert ℕ) := ⟨ipS, ipA, ipB, ipP⟩

/-- The inner vertices of the `t`-th path of `𝒯`: the row `t mod 4 + 1` of the grid `⌊t/4⌋ + 1`
(`t < 16`), and nothing for `16 ≤ t < 20`. -/
def innerT (t : ℕ) : List ℕ :=
  if t < 16 then (List.range 5).map (fun x => enc (t / 4 + 1) x (t % 4 + 1)) else []

/-- The inner vertices of the `t`-th path of `𝒱`: the column `t mod 4` of the grid `⌊t/4⌋ + 1`
(`t < 16`; from the grid `2` on, preceded by the row end `(4, t mod 4 + 1)` of the previous grid), and the
row end `(4, t - 15)` of the grid `4` for `16 ≤ t < 20`. -/
def innerV (t : ℕ) : List ℕ :=
  if t < 4 then (List.range 5).map (fun y => enc 1 t y)
  else if t < 16 then
    enc (t / 4) 4 (t % 4 + 1) :: (List.range 5).map (fun y => enc (t / 4 + 1) (t % 4) y)
  else [enc 4 4 (t - 15)]

theorem mem_innerT {t a : ℕ} : a ∈ innerT t ↔ t < 16 ∧ ∃ x < 5, a = enc (t / 4 + 1) x (t % 4 + 1) := by
  unfold innerT
  split_ifs with h
  · simp only [List.mem_map, List.mem_range, h, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · simp [h]

theorem mem_innerV {t a : ℕ} : a ∈ innerV t ↔ (t < 4 ∧ ∃ y < 5, a = enc 1 t y) ∨
    (4 ≤ t ∧ t < 16 ∧ (a = enc (t / 4) 4 (t % 4 + 1) ∨ ∃ y < 5, a = enc (t / 4 + 1) (t % 4) y)) ∨
    (16 ≤ t ∧ a = enc 4 4 (t - 15)) := by
  unfold innerV
  split_ifs with h h'
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact Or.inl ⟨h, y, hy, rfl⟩
    · rintro (⟨-, y, hy, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact ⟨y, hy, rfl⟩
      · omega
      · omega
  · simp only [List.mem_cons, List.mem_map, List.mem_range]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact Or.inr (Or.inl ⟨by omega, h', Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨by omega, h', Or.inr ⟨y, hy, rfl⟩⟩)
    · rintro (⟨h1, -⟩ | ⟨-, -, rfl | ⟨y, hy, rfl⟩⟩ | ⟨h1, -⟩)
      · omega
      · exact Or.inl rfl
      · exact Or.inr ⟨y, hy, rfl⟩
      · omega
  · simp only [List.mem_singleton]
    constructor
    · intro h2; exact Or.inr (Or.inr ⟨by omega, h2⟩)
    · rintro (⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, rfl⟩)
      · omega
      · omega
      · rfl

theorem innerT_bound {t a : ℕ} (h : a ∈ innerT t) : 80 ≤ a ∧ a < 240 := by
  obtain ⟨ht, x, hx, rfl⟩ := mem_innerT.1 h
  unfold enc; omega

theorem innerV_bound {t a : ℕ} (ht : t < 20) (h : a ∈ innerV t) : 80 ≤ a ∧ a < 240 := by
  rcases mem_innerV.1 h with ⟨h1, y, hy, h2⟩ | ⟨h1, h2, h3 | ⟨y, hy, h3⟩⟩ | ⟨h1, h2⟩
  · rw [h2]; unfold enc; omega
  · rw [h3]; unfold enc; omega
  · rw [h3]; unfold enc; omega
  · rw [h2]; unfold enc; omega

theorem innerT_nodup (t : ℕ) : (innerT t).Nodup := by
  unfold innerT
  split_ifs
  · exact nodup_map_range' (fun a _ b _ h => by unfold enc at h; omega)
  · exact List.nodup_nil

theorem innerV_nodup (t : ℕ) : (innerV t).Nodup := by
  unfold innerV
  split_ifs with h h'
  · exact nodup_map_range' (fun a _ b _ h => by unfold enc at h; omega)
  · refine List.nodup_cons.2 ⟨?_, nodup_map_range' (fun a _ b _ h => by unfold enc at h; omega)⟩
    simp only [List.mem_map, List.mem_range, not_exists, not_and]
    intro y _ h
    unfold enc at h; omega
  · exact List.nodup_singleton _

/-- The ambient digraph: the complete digraph on `{0, …, 239}` (blocks `0, …, 79`, grids `80, …, 239`). -/
abbrev ipD : Digraph ℕ := kD (Finset.range 240)

/-- The pair `(0, 1)`. -/
def p01 : Fin 4 × Fin 4 := (0, 1)

/-- The pair `(2, 3)`. -/
def p23 : Fin 4 × Fin 4 := (2, 3)

/-- The pairs `𝒥 = {(0,1), (2,3)}`. -/
def ipJ : Finset (Fin 4 × Fin 4) := {p01, p23}

/-- The routing digraph of the instance. -/
abbrev ipR : Digraph (RVert ℕ) := coreRouting ipD (blockNS 4 20) ipJ (blockC 4 20)

/-- The `t`-th path of `𝒯 = 𝒢'_{01}`. -/
def pT (t : ℕ) : List (RVert ℕ) := lift3 t (innerT t) (20 + t)

/-- The `t`-th path of `𝒱 = 𝒢'_{23}`. -/
def pV (t : ℕ) : List (RVert ℕ) := lift3 (40 + t) (innerV t) (60 + t)

/-- `𝒯 = 𝒢'_{01}`. -/
def ipT : Finset (List (RVert ℕ)) := (Finset.range 20).image pT

/-- `𝒱 = 𝒢'_{23}`. -/
def ipV : Finset (List (RVert ℕ)) := (Finset.range 20).image pV

/-- The linkages `𝒢'_p`, `p ∈ 𝒥`. -/
def ipG (p : Fin 4 × Fin 4) : Finset (List (RVert ℕ)) := if p = p01 then ipT else ipV

theorem starts01 {t : ℕ} (ht : t < 20) : t ∈ starts (blockC 4 20 p01) := by
  have := mem_starts_blockC (n := 4) (c := 20) (p := p01) ht
  have e : 20 * (p01.1 : ℕ) + t = t := by
    show 20 * 0 + t = t; omega
  rwa [e] at this

theorem ends01 {t : ℕ} (ht : t < 20) : 20 + t ∈ ends (blockC 4 20 p01) := by
  have := mem_ends_blockC (n := 4) (c := 20) (p := p01) ht
  have e : 20 * (p01.2 : ℕ) + t = 20 + t := by
    show 20 * 1 + t = 20 + t; omega
  rwa [e] at this

theorem starts23 {t : ℕ} (ht : t < 20) : 40 + t ∈ starts (blockC 4 20 p23) := by
  have := mem_starts_blockC (n := 4) (c := 20) (p := p23) ht
  have e : 20 * (p23.1 : ℕ) + t = 40 + t := by
    show 20 * 2 + t = 40 + t; omega
  rwa [e] at this

theorem ends23 {t : ℕ} (ht : t < 20) : 60 + t ∈ ends (blockC 4 20 p23) := by
  have := mem_ends_blockC (n := 4) (c := 20) (p := p23) ht
  have e : 20 * (p23.2 : ℕ) + t = 60 + t := by
    show 20 * 3 + t = 60 + t; omega
  rwa [e] at this

theorem hJ01 : p01 ∈ ipJ := Finset.mem_insert_self _ _

theorem hJ23 : p23 ∈ ipJ := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem mem_pairStarts {n : ℕ} {u : ℕ} {J : Finset (Fin n × Fin n)}
    {C : Fin n × Fin n → Finset (List ℕ)} {p : Fin n × Fin n} (hp : p ∈ J) (hu : u ∈ starts (C p)) :
    u ∈ pairStarts J C := by
  unfold pairStarts
  rw [Finset.mem_biUnion]
  exact ⟨p, hp, hu⟩

theorem mem_pairEnds {n : ℕ} {u : ℕ} {J : Finset (Fin n × Fin n)}
    {C : Fin n × Fin n → Finset (List ℕ)} {p : Fin n × Fin n} (hp : p ∈ J) (hu : u ∈ ends (C p)) :
    u ∈ pairEnds J C := by
  unfold pairEnds
  rw [Finset.mem_biUnion]
  exact ⟨p, hp, hu⟩

theorem isPath_lift3_ip {u v : ℕ} {L : List ℕ} (hu : u ∈ pairStarts ipJ (blockC 4 20))
    (hv : v ∈ pairEnds ipJ (blockC 4 20)) (hu' : u < 80) (hv' : v < 80) (huv : u ≠ v)
    (hL : ∀ a ∈ L, 80 ≤ a ∧ a < 240) (hnd : L.Nodup) : IsPath ipR (lift3 u L v) :=
  isPath_lift3 hu hv (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) huv
    (fun a ha => ⟨Finset.mem_range.2 (hL a ha).2, fun hX => by
      have := mem_XX_blockNS hX; have := (hL a ha).1; omega⟩) hnd
    (fun h => by have := (hL u h).1; omega) (fun h => by have := (hL v h).1; omega)

theorem lift3_disjoint {u u' v v' : V} {L L' : List V} (hu : u ≠ u') (hv : v ≠ v')
    (hL : ∀ a ∈ L, a ∉ L') : Disjoint (lift3 u L v).toFinset (lift3 u' L' v').toFinset := by
  classical
  rw [Finset.disjoint_left]
  intro w hw hw'
  rw [List.mem_toFinset, mem_lift3] at hw hw'
  rcases hw with rfl | ⟨a, ha, rfl⟩ | rfl <;> rcases hw' with h | ⟨a', ha', h⟩ | h <;>
    simp only [RVert.plus.injEq, RVert.orig.injEq, RVert.minus.injEq, reduceCtorEq] at h
  · exact hu h
  · exact hL a ha (h ▸ ha')
  · exact hv h

theorem pT_injOn : Set.InjOn pT (Finset.range 20 : Set ℕ) := by
  intro s _ t _ h
  have := congrArg List.head? h
  simpa [pT, lift3] using this

theorem pV_injOn : Set.InjOn pV (Finset.range 20 : Set ℕ) := by
  intro s _ t _ h
  have := congrArg List.head? h
  simpa [pV, lift3] using this

theorem ipT_linkage :
    IsXYLinkage ipR (startCopies (blockC 4 20 p01)) (endCopies (blockC 4 20 p01)) ipT ∧
      ipT.card = 20 := by
  refine ⟨⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
    have ht' := Finset.mem_range.1 ht
    exact isPath_lift3_ip (@mem_pairStarts 4 t ipJ (blockC 4 20) p01 hJ01 (starts01 ht'))
      (@mem_pairEnds 4 (20 + t) ipJ (blockC 4 20) p01 hJ01 (ends01 ht')) (by omega) (by omega) (by omega)
      (fun a ha => innerT_bound ha) (innerT_nodup t)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hst : s ≠ t := fun h => hne (by rw [h])
    refine lift3_disjoint hst (by omega) (fun a ha ha' => ?_)
    obtain ⟨-, x, hx, rfl⟩ := mem_innerT.1 ha
    obtain ⟨-, x', hx', h⟩ := mem_innerT.1 ha'
    obtain ⟨h1, -, h3⟩ := enc_inj (by omega) (by omega) (by omega) (by omega) h
    have := Finset.mem_range.1 hs
    have := Finset.mem_range.1 ht
    omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
    have ht' := Finset.mem_range.1 ht
    exact ⟨⟨_, Finset.mem_image_of_mem _ (starts01 ht'), startsAt_lift3⟩,
      ⟨_, Finset.mem_image_of_mem _ (ends01 ht'), endsAt_lift3⟩⟩
  · rw [ipT, Finset.card_image_of_injOn pT_injOn, Finset.card_range]

theorem ipV_linkage :
    IsXYLinkage ipR (startCopies (blockC 4 20 p23)) (endCopies (blockC 4 20 p23)) ipV ∧
      ipV.card = 20 := by
  refine ⟨⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
    have ht' := Finset.mem_range.1 ht
    exact isPath_lift3_ip (@mem_pairStarts 4 (40 + t) ipJ (blockC 4 20) p23 hJ23 (starts23 ht'))
      (@mem_pairEnds 4 (60 + t) ipJ (blockC 4 20) p23 hJ23 (ends23 ht')) (by omega) (by omega) (by omega)
      (fun a ha => innerV_bound ht' ha) (innerV_nodup t)
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hst : s ≠ t := fun h => hne (by rw [h])
    have hs' := Finset.mem_range.1 hs
    have ht' := Finset.mem_range.1 ht
    refine lift3_disjoint (by omega) (by omega) (fun a ha ha' => ?_)
    rcases mem_innerV.1 ha with ⟨h1, y, hy, rfl⟩ | ⟨h1, h2, rfl | ⟨y, hy, rfl⟩⟩ | ⟨h1, rfl⟩ <;>
    rcases mem_innerV.1 ha' with ⟨h1', y', hy', h⟩ | ⟨h1', h2', h | ⟨y', hy', h⟩⟩ | ⟨h1', h⟩ <;>
    (obtain ⟨e1, e2, e3⟩ := enc_inj (by omega) (by omega) (by omega) (by omega) h; omega)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
    have ht' := Finset.mem_range.1 ht
    exact ⟨⟨_, Finset.mem_image_of_mem _ (starts23 ht'), startsAt_lift3⟩,
      ⟨_, Finset.mem_image_of_mem _ (ends23 ht'), endsAt_lift3⟩⟩
  · rw [ipV, Finset.card_image_of_injOn pV_injOn, Finset.card_range]

/-! ### The clusters lie in `D'(𝒯 ∪ 𝒱)` -/

/-- `D'(𝒯 ∪ 𝒱)`. -/
abbrev ipLG : Digraph (RVert ℕ) := linkGraph (ipT ∪ ipV)

theorem orig_mem_ipLG_T {t a : ℕ} (ht : t < 20) (ha : a ∈ innerT t) : RVert.orig a ∈ ipLG.verts := by
  rw [linkGraph_verts, mem_linkVerts]
  exact ⟨pT t, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ht)),
    mem_lift3.2 (Or.inr (Or.inl ⟨a, ha, rfl⟩))⟩

theorem orig_mem_ipLG_V {t a : ℕ} (ht : t < 20) (ha : a ∈ innerV t) : RVert.orig a ∈ ipLG.verts := by
  rw [linkGraph_verts, mem_linkVerts]
  exact ⟨pV t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ht)),
    mem_lift3.2 (Or.inr (Or.inl ⟨a, ha, rfl⟩))⟩

theorem arc_ipLG_T {t a b : ℕ} (ht : t < 20) (h : (a, b) ∈ listArcs (innerT t)) (hab : a ≠ b) :
    (RVert.orig a, RVert.orig b) ∈ ipLG.arcs := by
  rw [mem_linkGraph_arcs]
  exact ⟨pT t, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ht)),
    mem_listGraph_arcs.2 ⟨mem_listArcs_lift3 h, fun h' => hab (RVert.orig.inj h')⟩⟩

theorem arc_ipLG_V {t a b : ℕ} (ht : t < 20) (h : (a, b) ∈ listArcs (innerV t)) (hab : a ≠ b) :
    (RVert.orig a, RVert.orig b) ∈ ipLG.arcs := by
  rw [mem_linkGraph_arcs]
  exact ⟨pV t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 ht)),
    mem_listGraph_arcs.2 ⟨mem_listArcs_lift3 h, fun h' => hab (RVert.orig.inj h')⟩⟩

theorem arcT {t x : ℕ} (ht : t < 16) (hx : x + 1 < 5) :
    (enc (t / 4 + 1) x (t % 4 + 1), enc (t / 4 + 1) (x + 1) (t % 4 + 1)) ∈ listArcs (innerT t) := by
  unfold innerT
  rw [ite_eq_left ht]
  exact mem_listArcs_map_range_of_lt (f := fun x => enc (t / 4 + 1) x (t % 4 + 1)) hx

theorem arcV_col {t y : ℕ} (ht : t < 16) (hy : y + 1 < 5) :
    (enc (t / 4 + 1) (t % 4) y, enc (t / 4 + 1) (t % 4) (y + 1)) ∈ listArcs (innerV t) := by
  unfold innerV
  split_ifs with h
  · rw [show t / 4 + 1 = 1 by omega, show t % 4 = t by omega]
    exact mem_listArcs_map_range_of_lt (f := fun y => enc 1 t y) hy
  · exact listArcs_subset_of_infix (List.suffix_cons _ _).isInfix
      (mem_listArcs_map_range_of_lt (f := fun y => enc (t / 4 + 1) (t % 4) y) hy)

theorem mem_listArcs_cons_map_range {a : ℕ} {f : ℕ → ℕ} {n : ℕ} :
    (a, f 0) ∈ listArcs (a :: (List.range (n + 1)).map f) := by
  rw [List.range_succ_eq_map, List.map_cons, listArcs_cons_cons]
  exact List.mem_cons_self

theorem arcV_joint {t : ℕ} (h1 : 4 ≤ t) (h2 : t < 16) :
    (enc (t / 4) 4 (t % 4 + 1), enc (t / 4 + 1) (t % 4) 0) ∈ listArcs (innerV t) := by
  unfold innerV
  rw [ite_eq_right (by omega), ite_eq_left h2]
  exact mem_listArcs_cons_map_range (f := fun y => enc (t / 4 + 1) (t % 4) y) (n := 4)

theorem ipS_sub {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 4) : (ipS i).IsSubgraph ipLG := by
  refine ⟨fun w hw => ?_, fun e he => ?_⟩
  · obtain ⟨⟨x, y⟩, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [mem_gV] at hv
    simp only at hv
    rcases hv with ⟨hx, hy⟩ | ⟨rfl, hy1, hy2⟩
    · refine orig_mem_ipLG_V (t := 4 * (i - 1) + x) (by omega) (mem_innerV.2 ?_)
      by_cases hi : i = 1
      · subst hi
        exact Or.inl ⟨by omega, y, by omega, by unfold enc; omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨y, by omega, by unfold enc; omega⟩⟩)
    · exact orig_mem_ipLG_T (t := 4 * (i - 1) + (y - 1)) (by omega)
        (mem_innerT.2 ⟨by omega, 4, by omega, by unfold enc; omega⟩)
  · obtain ⟨⟨⟨a, b⟩, v⟩, h, rfl⟩ := Finset.mem_image.1 he
    rw [mem_gA] at h
    simp only at h
    rcases h with ⟨hx, hy, rfl⟩ | ⟨hx, hy1, hy2, rfl⟩
    · have e1 : (4 * (i - 1) + a) / 4 + 1 = i := by omega
      have e2 : (4 * (i - 1) + a) % 4 = a := by omega
      have := arcV_col (t := 4 * (i - 1) + a) (y := b) (by omega) (by omega)
      rw [e1, e2] at this
      exact arc_ipLG_V (by omega) this (show enc i a b ≠ enc i a (b + 1) by unfold enc; omega)
    · have e1 : (4 * (i - 1) + (b - 1)) / 4 + 1 = i := by omega
      have e2 : (4 * (i - 1) + (b - 1)) % 4 + 1 = b := by omega
      have := arcT (t := 4 * (i - 1) + (b - 1)) (x := a) (by omega) (by omega)
      rw [e1, e2] at this
      exact arc_ipLG_T (by omega) this (show enc i a b ≠ enc i (a + 1) b by unfold enc; omega)

/-! ### The path of well-linked sets -/

theorem mem_gV_top {x : ℕ} (hx : x < 4) : (x, 0) ∈ gV 4 := mem_gV.2 (Or.inl ⟨hx, by omega⟩)

theorem mem_gV_end {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 4) : (4, y) ∈ gV 4 := mem_gV.2 (Or.inr ⟨rfl, hy1, hy2⟩)

theorem ipA_sub (i : ℕ) : ipA i ⊆ (ipS i).verts := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
  exact Finset.mem_image_of_mem _ (mem_gV_top (Finset.mem_range.1 hx))

theorem ipB_sub (i : ℕ) : ipB i ⊆ (ipS i).verts := by
  intro w hw
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
  have := Finset.mem_Icc.1 hy
  exact Finset.mem_image_of_mem _ (mem_gV_end this.1 this.2)

theorem ipA_ipB_disjoint (i : ℕ) : Disjoint (ipA i) (ipB i) := by
  rw [Finset.disjoint_left]
  intro w hw hw'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨y, hy, h⟩ := Finset.mem_image.1 hw'
  have hy' := Finset.mem_Icc.1 hy
  have := (gi_eq (mem_gV_end hy'.1 hy'.2) (mem_gV_top (Finset.mem_range.1 hx)) h).2
  simp only [Prod.mk.injEq] at this
  omega

theorem card_ipA (i : ℕ) : (ipA i).card = 4 := by
  rw [ipA, Finset.card_image_of_injOn, Finset.card_range]
  intro x hx x' hx' h
  have := (gi_eq (mem_gV_top (Finset.mem_range.1 hx)) (mem_gV_top (Finset.mem_range.1 hx')) h).2
  simpa using this

theorem card_ipB (i : ℕ) : (ipB i).card = 4 := by
  rw [ipB, Finset.card_image_of_injOn]
  · simp
  intro y hy y' hy' h
  have h1 := Finset.mem_Icc.1 hy
  have h2 := Finset.mem_Icc.1 hy'
  have := (gi_eq (mem_gV_end h1.1 h1.2) (mem_gV_end h2.1 h2.2) h).2
  simpa using this

theorem mem_ipP {i : ℕ} {Q : List (RVert ℕ)} :
    Q ∈ ipP i ↔ ∃ x < 4, Q = [gi i (4, x + 1), gi (i + 1) (x, 0)] := by
  simp [ipP, eq_comm]

theorem mem_of_mem_ipP {i : ℕ} {Q : List (RVert ℕ)} (hQ : Q ∈ ipP i) {w : RVert ℕ} (hw : w ∈ Q) :
    ∃ x < 4, w = gi i (4, x + 1) ∨ w = gi (i + 1) (x, 0) := by
  obtain ⟨x, hx, rfl⟩ := mem_ipP.1 hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  exact ⟨x, hx, hw⟩

theorem ipP_linkage {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 3) :
    IsXYLinkage ipLG (ipB i) (ipA (i + 1)) (ipP i) ∧ (ipP i).card = 4 := by
  have hf : Set.InjOn (fun x => gi i (4, x + 1)) (Finset.range 4 : Set ℕ) := by
    intro x hx x' hx' h
    have := (gi_eq (mem_gV_end (y := x + 1) (by omega) (by have := Finset.mem_range.1 hx; omega))
      (mem_gV_end (y := x' + 1) (by omega) (by have := Finset.mem_range.1 hx'; omega)) h).2
    simp only [Prod.mk.injEq] at this; omega
  have hg : Set.InjOn (fun x => gi (i + 1) (x, 0)) (Finset.range 4 : Set ℕ) := by
    intro x hx x' hx' h
    have := (gi_eq (mem_gV_top (Finset.mem_range.1 hx)) (mem_gV_top (Finset.mem_range.1 hx')) h).2
    simpa using this
  refine ⟨isXYLinkage_pairs (D := ipLG) (Finset.range 4) (fun x => gi i (4, x + 1))
    (fun x => gi (i + 1) (x, 0)) hf hg ?_ ?_ ?_ ?_, ?_⟩
  · intro x hx x' hx' h
    have hx1 := Finset.mem_range.1 hx
    have := (gi_eq (mem_gV_end (y := x + 1) (by omega) (by omega))
      (mem_gV_top (Finset.mem_range.1 hx')) h).2
    simp only [Prod.mk.injEq] at this; omega
  · intro x hx
    have hx1 := Finset.mem_range.1 hx
    have e1 : (4 * i + x) / 4 = i := by omega
    have e2 : (4 * i + x) % 4 = x := by omega
    have := arcV_joint (t := 4 * i + x) (by omega) (by omega)
    rw [e1, e2] at this
    exact arc_ipLG_V (by omega) this (by unfold enc; omega)
  · intro x hx
    have hx1 := Finset.mem_range.1 hx
    exact Finset.mem_image.2 ⟨x + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  · intro x hx
    exact Finset.mem_image.2 ⟨x, hx, rfl⟩
  · rw [ipP, card_pairs _ _ _ hf, Finset.card_range]

theorem ipq_isWLPath : IsWLPath ipLG ipq 4 1 4 := by
  refine ⟨by norm_num, by norm_num, fun i hi1 hi3 => ipS_sub hi1 hi3, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ _ _ hij
    show Disjoint (ipS i).verts (ipS j).verts
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v', hv', h⟩ := Finset.mem_image.1 hw'
    exact hij (gi_eq hv' hv h).1.symm
  · intro i _ _
    exact ⟨ipA_sub i, ipB_sub i, ipA_ipB_disjoint i, card_ipA i, card_ipB i, wellLinkedTo_gridD (gi_injOn i)⟩
  · intro i j hi hi' hj hj' hij
    show Disjoint (linkVerts (ipP i)) (linkVerts (ipP j))
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨Q, hQ, hwQ⟩ := mem_linkVerts.1 hw
    obtain ⟨Q', hQ', hwQ'⟩ := mem_linkVerts.1 hw'
    obtain ⟨x, hx, h1 | h1⟩ := mem_of_mem_ipP hQ hwQ <;>
      obtain ⟨x', hx', h2 | h2⟩ := mem_of_mem_ipP hQ' hwQ' <;> rw [h1] at h2
    · exact hij (gi_eq (mem_gV_end (by omega) (by omega)) (mem_gV_end (by omega) (by omega)) h2).1
    · have := (gi_eq (mem_gV_end (y := x + 1) (by omega) (by omega)) (mem_gV_top hx') h2).2
      simp only [Prod.mk.injEq] at this; omega
    · have := (gi_eq (mem_gV_top hx) (mem_gV_end (y := x' + 1) (by omega) (by omega)) h2).2
      simp only [Prod.mk.injEq] at this; omega
    · have := (gi_eq (mem_gV_top hx) (mem_gV_top hx') h2).1
      omega
  · intro i hi1 hi2
    obtain ⟨hl, hc⟩ := ipP_linkage (i := i) hi1 (by omega)
    refine ⟨hl, hc, fun Q hQ => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨x, -, rfl⟩ := mem_ipP.1 hQ
      simp [InternallyDisjoint, innerVerts]
    · obtain ⟨x, -, rfl⟩ := mem_ipP.1 hQ
      simp [InternallyDisjoint, innerVerts]
    · intro h _ _ hh1 hh2
      show Disjoint Q.toFinset (ipS h).verts
      rw [Finset.disjoint_left]
      intro w hw hw'
      obtain ⟨x, hx, h1 | h1⟩ := mem_of_mem_ipP hQ (List.mem_toFinset.1 hw) <;>
        obtain ⟨v, hv, h2⟩ := Finset.mem_image.1 hw' <;> rw [h1] at h2
      · exact hh1 (gi_eq hv (mem_gV_end (by omega) (by omega)) h2).1
      · exact hh2 (gi_eq hv (mem_gV_top hx) h2).1

/-- (D1) of `def:entered` for `𝒱`: the columns of `S_1` meet `A(S_1)` once each, and the exit paths
meet `B(S_4)` once each. -/
theorem ipq_enteredD1 : EnteredD1 ipq 4 1 4 ipV := by
  refine ⟨⟨(Finset.range 4).image pV, Finset.image_subset_image (Finset.range_subset_range.2
    (by norm_num)), ?_, ?_⟩, ⟨(Finset.range 4).image (fun j => pV (16 + j)), ?_, ?_, ?_⟩⟩
  · rw [Finset.card_image_of_injOn (pV_injOn.mono (by
      intro t ht; exact Finset.mem_coe.2 (Finset.mem_range.2 (by
        have := Finset.mem_range.1 (Finset.mem_coe.1 ht); omega)))), Finset.card_range]
  · intro P hP
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hP
    have ht' := Finset.mem_range.1 ht
    have : (pV t).toFinset ∩ ipA 1 = {gi 1 (t, 0)} := by
      ext w
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hw'⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw'
        rcases mem_lift3.1 hw with h | ⟨a, ha, h⟩ | h
        · exact absurd h (by simp [gi])
        · simp only [gi, RVert.orig.injEq] at h
          rcases mem_innerV.1 ha with ⟨-, y, hy, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
          · obtain ⟨-, h2, -⟩ := enc_inj (by have := Finset.mem_range.1 hx; omega) (by omega)
              (by omega) (by omega) h
            rw [h2]
          · omega
          · omega
        · exact absurd h (by simp [gi])
      · rintro rfl
        refine ⟨mem_lift3.2 (Or.inr (Or.inl ⟨enc 1 t 0, mem_innerV.2 (Or.inl ⟨ht', 0, by omega, rfl⟩),
          rfl⟩)), Finset.mem_image.2 ⟨t, ht, rfl⟩⟩
    show ((pV t).toFinset ∩ ipA 1).card = 1
    rw [this, Finset.card_singleton]
  · intro P hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hP
    exact Finset.mem_image.2 ⟨16 + j, Finset.mem_range.2 (by have := Finset.mem_range.1 hj; omega), rfl⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' h
    have := pV_injOn (Finset.mem_coe.2 (Finset.mem_range.2 (by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hj); omega)))
      (Finset.mem_coe.2 (Finset.mem_range.2 (by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hj'); omega))) h
    omega
  · intro P hP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hP
    have hj' := Finset.mem_range.1 hj
    have : (pV (16 + j)).toFinset ∩ ipB 4 = {gi 4 (4, j + 1)} := by
      ext w
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hw, hw'⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw'
        have hy' := Finset.mem_Icc.1 hy
        rcases mem_lift3.1 hw with h | ⟨a, ha, h⟩ | h
        · exact absurd h (by simp [gi])
        · simp only [gi, RVert.orig.injEq] at h
          rcases mem_innerV.1 ha with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, rfl⟩
          · omega
          · omega
          · obtain ⟨-, -, h3⟩ := enc_inj (by omega) (by omega) (by omega) (by omega) h
            have : y = j + 1 := by omega
            rw [this]
        · exact absurd h (by simp [gi])
      · rintro rfl
        refine ⟨mem_lift3.2 (Or.inr (Or.inl ⟨enc 4 4 (j + 1), mem_innerV.2 (Or.inr (Or.inr
          ⟨by omega, by congr 1; omega⟩)), rfl⟩)), Finset.mem_image.2 ⟨j + 1,
          Finset.mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩⟩
    show ((pV (16 + j)).toFinset ∩ ipB 4).card = 1
    rw [this, Finset.card_singleton]

theorem ipG_p01 : ipG p01 = ipT := ite_eq_left rfl

theorem ipG_p23 : ipG p23 = ipV := ite_eq_right (by decide)

theorem ipJ_distinct : ∀ p ∈ ipJ, p.1 ≠ p.2 := by decide

end ES1

/-- Hypotheses of `thm_core.part_core_4.image_path`: four nodes with blocks of size `20` in the complete
digraph `D` on `{0, …, 239}`, `A = V(D)` (a linked set), `𝒥 = {(0,1), (2,3)}` with the block pair
linkages of order `20`; `d' = 20` and the linkages `𝒢'_{01} = 𝒯`, `𝒢'_{23} = 𝒱` of `D'` (lifts of the
rows, resp. of the columns and exit paths, of four `5 × 5` grids); `p = (0,1)`, `p' = (2,3)`; `w = 1`,
`ℓ = 1` (in the range `w, ℓ ≥ 1` of `thm:core`); the path of well-linked sets of width `4` with the four
grids as clusters `S_1, …, S_4 = S_{ℓ+3}` in `D'(𝒯 ∪ 𝒱)`; and `𝒴' = 𝒱`, along which it is entered
((D1)). -/
theorem thm_core_part_core_4_image_path_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (n g : ℕ) (N : NodeSystem ℕ n) (J : Finset (Fin n × Fin n))
      (C : Fin n × Fin n → Finset (List ℕ)),
      A ⊆ D.verts ∧ IsLinkedSet D A ∧ IsNodeSystem D N ∧ IsPairLinkages D A N J g C ∧
    ∃ (d' : ℕ) (G' : Fin n × Fin n → Finset (List (RVert ℕ))),
      (∀ p ∈ J, IsXYLinkage (coreRouting D N J C) (startCopies (C p)) (endCopies (C p)) (G' p) ∧
        (G' p).card = d') ∧
    ∃ p p' : Fin n × Fin n, p ∈ J ∧ p' ∈ J ∧ [p.1, p.2, p'.1, p'.2].Nodup ∧
    ∃ (w ℓ : ℕ) (q : WLData (RVert ℕ)) (𝒴 : Finset (List (RVert ℕ))), (𝒴 = G' p ∨ 𝒴 = G' p') ∧
      IsWLPath (linkGraph (G' p ∪ G' p')) q (4 * w) 1 (ℓ + 3) ∧
      EnteredD1 q (4 * w) 1 (ℓ + 3) 𝒴 := by
  refine ⟨ipD, Finset.range 240, 4, 20, blockNS 4 20, ipJ, blockC 4 20, subset_rfl,
    kD_isLinkedSet subset_rfl, isNodeSystem_blockNS_kD (by norm_num) (by norm_num) (by norm_num),
    isPairLinkages_blockC_kD (by norm_num) ipJ_distinct (by norm_num), 20, ipG, ?_, p01, p23, hJ01,
    hJ23, by decide, 1, 1, ipq, ipV, Or.inr ipG_p23.symm, ?_, ipq_enteredD1⟩
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · rw [ipG_p01]; exact ipT_linkage
    · rw [Finset.mem_singleton] at hp'
      subst hp'
      rw [ipG_p23]; exact ipV_linkage
  · rw [ipG_p01, ipG_p23]
    exact ipq_isWLPath

end Paper.Checks
