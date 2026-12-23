import Paper.Lib.WebSplit

/-!
# A split web with an arc-cut certificate in the cylindrical grid

Helpers for the claims about Question 6.4 of [HKMM26b] (lines 328-330). None of these statements is
a claim of the paper.

Use in the proofs. The lists, the arcs of `G_k`, the horizontal paths (`H1`, `H2`, with `v' = k` they
are the paths of [HKMM26b, Observation 6.1]) and the sets `above` are used by `Paper.Lib.WebGrid61`,
which builds the web of [HKMM26b, Observation 6.1] for the proofs of line 330 and of
`Paper.Statements.sec_intro.webs_questions.q64_remark`. The split web below with its arc-cut certificate
(`cylGrid_hasSplitWebCert`) belongs to the certificate route described in `Paper.Lib.WebSplit`, which no
proof uses.

For `h', v' ≥ 1` and `k ≥ max (2v') (h' + v')`, the cylindrical grid `G_k = cylGrid k` (vertices
`(i, j)`, `i ∈ [k]` the level, `j ∈ [2k]` the position on the cycle `C_i`) has a split web
(`Paper.Lib.WebSplit.IsSplitWeb`) with `h'` horizontal and `v'` vertical paths, and an arc-cut
certificate (`Paper.Lib.WebSplit.HasCutCert`) of size `h'` (`cylGrid_hasSplitWebCert`). The web is
the following (`t ∈ [h']`, `p ∈ [v']`, `j_p := 2h' + 2v' + 1 - 2p`, an odd position with
`2h' + 1 ≤ j_p ≤ 2h' + 2v' - 1 ≤ 2k - 1`):

* the `t`-th horizontal path goes down the even column `2t` from level `2v'` to level `1`; its first
  piece is the part at levels `2v', …, v' + 1`, its second piece the part at levels `v', …, 1`;
* the `p`-th vertical path runs along the cycle `C_p` from position `1` to position `j_p`, then up
  the odd column `j_p` to level `v' + p`; its first piece ends at level `v' + p - 1`; its second
  piece runs along the cycle `C_{v'+p}` from position `j_p` to position `2k`, through the arc
  `v_{v'+p, 2k} v_{v'+p, 1}`, and on to position `2h'`.

The certificate: if the `t`-th horizontal path is split at the arc from level `l + 1` to level `l`,
the set `S` of the vertices of level `> l` contains the first part and misses the second. No arc of
a vertical path decreases the level (the cycle arcs keep it, the arcs of odd columns increase it),
so the only arcs of the union of the paths that leave `S` are the `h'` arcs from level `l + 1` to
level `l` of the horizontal paths.

Membership in every list is described by linear conditions on the coordinates, so that all the
disjointness and intersection conditions reduce to `omega`.
-/

namespace Paper.Lib.WebGrid

open Paper.Defs Paper.Lib Paper.Lib.WebSplit

/-! ### Lists `g s, g (s+1), …, g (s+n-1)` -/

section MapRange

variable {α : Type}

/-- The pairs of consecutive entries of `g s, g (s+1), …, g (s+n-1)`. -/
theorem mem_listArcs_map_range' (g : ℕ → α) (s n : ℕ) (e : α × α) :
    e ∈ listArcs ((List.range' s n).map g) ↔ ∃ b, s ≤ b ∧ b + 1 < s + n ∧ e = (g b, g (b + 1)) := by
  induction n generalizing s with
  | zero => simp only [List.range'_zero, List.map_nil, listArcs_nil, List.not_mem_nil, false_iff,
      not_exists, not_and]; intro x h1 h2; omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil,
        listArcs_singleton, List.not_mem_nil, false_iff, not_exists, not_and]
      intro b h1 h2; omega
    | succ m =>
      rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, listArcs_cons_cons,
        List.mem_cons, ← List.map_cons, ← List.range'_succ, ih]
      constructor
      · rintro (rfl | ⟨b, h1, h2, rfl⟩)
        · exact ⟨s, le_rfl, by omega, rfl⟩
        · exact ⟨b, by omega, by omega, rfl⟩
      · rintro ⟨b, h1, h2, rfl⟩
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · left; subst h; rfl
        · right; exact ⟨b, by omega, by omega, rfl⟩

/-- A chain condition on `g s, …, g (s+n-1)` is a condition on the pairs `g b, g (b+1)`. -/
theorem isChain_map_range' {R : α → α → Prop} (g : ℕ → α) (s n : ℕ)
    (h : ∀ b, s ≤ b → b + 1 < s + n → R (g b) (g (b + 1))) :
    ((List.range' s n).map g).IsChain R := by
  rw [isChain_iff_listArcs]
  intro e he
  obtain ⟨b, h1, h2, rfl⟩ := (mem_listArcs_map_range' g s n e).1 he
  exact h b h1 h2

/-- The first entry of `g s, …, g (s+n-1)` for `n > 0`. -/
theorem head?_map_range' (g : ℕ → α) {s n : ℕ} (hn : 0 < n) :
    ((List.range' s n).map g).head? = some (g s) := by
  have hn' : n ≠ 0 := by omega
  simp [List.head?_range', hn']

/-- The last entry of `g s, …, g (s+n-1)` for `n > 0`. -/
theorem getLast?_map_range' (g : ℕ → α) {s n : ℕ} (hn : 0 < n) :
    ((List.range' s n).map g).getLast? = some (g (s + n - 1)) := by
  have hn' : n ≠ 0 := by omega
  simp [List.getLast?_range', hn']

/-- `g s, …, g (s+n-1)` is non-empty for `n > 0`. -/
theorem map_range'_ne_nil (g : ℕ → α) {s n : ℕ} (hn : 0 < n) : (List.range' s n).map g ≠ [] := by
  intro h
  have h' := head?_map_range' g (s := s) hn
  rw [h] at h'
  simp at h'

/-- The last entry of `l₁ ++ l₂` is that of `l₂` when `l₂` has one. -/
theorem getLast?_append_of_some {l₁ l₂ : List α} {x : α} (h : l₂.getLast? = some x) :
    (l₁ ++ l₂).getLast? = some x := by
  rw [List.getLast?_append, h]
  rfl

/-- The first entry of `l₁ ++ l₂` is that of `l₁` when `l₁` has one. -/
theorem head?_append_of_some {l₁ l₂ : List α} {x : α} (h : l₁.head? = some x) :
    (l₁ ++ l₂).head? = some x := by
  rw [List.head?_append, h]
  rfl

/-- The junction condition of `List.isChain_append` from the last entry of the first list and the
first entry of the second. -/
theorem junction {R : α → α → Prop} {l₁ l₂ : List α} {x y : α} (hx : l₁.getLast? = some x)
    (hy : l₂.head? = some y) (h : R x y) : ∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, R a b := by
  intro a ha b hb
  rw [hx, Option.mem_def, Option.some.injEq] at ha
  rw [hy, Option.mem_def, Option.some.injEq] at hb
  subst ha hb
  exact h

end MapRange

/-- Entries of `(c, s), (c, s+1), …, (c, s+n-1)`. -/
theorem mem_map_range'_left {c s n : ℕ} {z : ℕ × ℕ} :
    z ∈ (List.range' s n).map (fun j => (c, j)) ↔ z.1 = c ∧ s ≤ z.2 ∧ z.2 < s + n := by
  obtain ⟨z1, z2⟩ := z
  simp only [List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨z2, hj, rfl, rfl⟩

/-- Entries of `(s, c), (s+1, c), …, (s+n-1, c)`. -/
theorem mem_map_range'_right {c s n : ℕ} {z : ℕ × ℕ} :
    z ∈ (List.range' s n).map (fun l => (l, c)) ↔ z.2 = c ∧ s ≤ z.1 ∧ z.1 < s + n := by
  obtain ⟨z1, z2⟩ := z
  simp only [List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨z1, hj, rfl, rfl⟩

/-- `(c, s), …, (c, s+n-1)` has no repeated entry. -/
theorem nodup_map_range'_left (c s n : ℕ) : ((List.range' s n).map (fun j => (c, j))).Nodup :=
  List.Nodup.map_on (fun x _ y _ h => by simpa using h) List.nodup_range'

/-- `(s, c), …, (s+n-1, c)` has no repeated entry. -/
theorem nodup_map_range'_right (c s n : ℕ) : ((List.range' s n).map (fun l => (l, c))).Nodup :=
  List.Nodup.map_on (fun x _ y _ h => by simpa using h) List.nodup_range'

/-! ### Vertices and arcs of `G_k` -/

/-- The vertices of `G_k`: levels in `[k]`, positions in `[2k]`. -/
theorem mem_cylGrid_verts {k : ℕ} {z : ℕ × ℕ} :
    z ∈ (cylGrid k).verts ↔ 1 ≤ z.1 ∧ z.1 ≤ k ∧ 1 ≤ z.2 ∧ z.2 ≤ 2 * k := by
  simp only [cylGrid, Finset.mem_product, Finset.mem_Icc]
  tauto

/-- The cycle arcs `v_{i,j} v_{i,j+1}` of `G_k`. -/
theorem grid_cyc_arc {k i i' j j' : ℕ} (hi : i' = i) (hj : j' = j + 1) (h1 : 1 ≤ i) (h2 : i ≤ k)
    (h3 : 1 ≤ j) (h4 : j + 1 ≤ 2 * k) : ((i, j), (i', j')) ∈ (cylGrid k).arcs := by
  subst i' j'
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  exact Or.inl (Or.inl (Or.inl ⟨(i, j), ⟨⟨h1, h2⟩, h3, by omega⟩, rfl⟩))

/-- The arcs `v_{i,2k} v_{i,1}` of `G_k`. -/
theorem grid_wrap_arc {k i i' j j' : ℕ} (hi : i' = i) (hj : j = 2 * k) (hj' : j' = 1) (h1 : 1 ≤ i)
    (h2 : i ≤ k) : ((i, j), (i', j')) ∈ (cylGrid k).arcs := by
  subst i' j j'
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  exact Or.inl (Or.inl (Or.inr ⟨i, ⟨h1, h2⟩, rfl⟩))

/-- The arcs `v_{i,j} v_{i+1,j}` of the odd columns of `G_k`. -/
theorem grid_up_arc {k i i' j j' : ℕ} (hi : i' = i + 1) (hj : j' = j) (h1 : 1 ≤ i) (h2 : i + 1 ≤ k)
    (h3 : 1 ≤ j) (h4 : j ≤ 2 * k) (h5 : j % 2 = 1) : ((i, j), (i', j')) ∈ (cylGrid k).arcs := by
  subst i' j'
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  exact Or.inl (Or.inr ⟨(i, j), ⟨⟨⟨h1, by omega⟩, h3, h4⟩, h5⟩, rfl⟩)

/-- The arcs `v_{i+1,j} v_{i,j}` of the even columns of `G_k`. -/
theorem grid_down_arc {k i i' j j' : ℕ} (hi : i = i' + 1) (hj : j' = j) (h1 : 1 ≤ i') (h2 : i ≤ k)
    (h3 : 1 ≤ j) (h4 : j ≤ 2 * k) (h5 : j % 2 = 0) : ((i, j), (i', j')) ∈ (cylGrid k).arcs := by
  subst i j'
  simp only [cylGrid, cylGridArcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc]
  exact Or.inr ⟨(i', j), ⟨⟨⟨h1, by omega⟩, h3, h4⟩, h5⟩, rfl⟩

/-! ### The web -/

/-- The odd position `j_p = 2h' + 2v' + 1 - 2p` of the column used by the `p`-th vertical path. -/
def jcol (h' v' p : ℕ) : ℕ := 2 * h' + 2 * v' + 1 - 2 * p

/-- `hpt v' t s = (2v' - s, 2t)`: the vertex number `s` (from `0`) of the `t`-th horizontal path. -/
def hpt (v' t s : ℕ) : ℕ × ℕ := (2 * v' - s, 2 * t)

/-- First piece of the `t`-th horizontal path: `(2v', 2t), (2v'-1, 2t), …, (v'+1, 2t)`. -/
def H1 (v' t : ℕ) : List (ℕ × ℕ) := (List.range' 0 v').map (hpt v' t)

/-- Second piece of the `t`-th horizontal path: `(v', 2t), (v'-1, 2t), …, (1, 2t)`. -/
def H2 (v' t : ℕ) : List (ℕ × ℕ) := (List.range' v' v').map (hpt v' t)

/-- First piece of the `p`-th vertical path: `(p, 1), …, (p, j_p - 1)` along the cycle `C_p`, then
`(p, j_p), (p+1, j_p), …, (v'+p-1, j_p)` up the odd column `j_p`. -/
def V1 (h' v' p : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (jcol h' v' p - 1)).map (fun j => (p, j)) ++
    (List.range' p v').map (fun l => (l, jcol h' v' p))

/-- Second piece of the `p`-th vertical path: `(v'+p, j_p), …, (v'+p, 2k)`, then `(v'+p, 1), …,
(v'+p, 2h')`, along the cycle `C_{v'+p}`. -/
def V2 (h' v' k p : ℕ) : List (ℕ × ℕ) :=
  (List.range' (jcol h' v' p) (2 * k + 1 - jcol h' v' p)).map (fun j => (v' + p, j)) ++
    (List.range' 1 (2 * h')).map (fun j => (v' + p, j))

/-- The `t`-th horizontal path is `hpt v' t 0, …, hpt v' t (2v' - 1)`. -/
theorem H_eq (v' t : ℕ) : H1 v' t ++ H2 v' t = (List.range' 0 (2 * v')).map (hpt v' t) := by
  rw [H1, H2, ← List.map_append, two_mul]
  congr 1
  simpa using (List.range'_append_1 (s := 0) (m := v') (n := v'))

/-- The vertices of `H1 v' t`: column `2t`, levels `v' + 1, …, 2v'`. -/
theorem mem_H1 {v' t : ℕ} {z : ℕ × ℕ} :
    z ∈ H1 v' t ↔ z.2 = 2 * t ∧ v' + 1 ≤ z.1 ∧ z.1 ≤ 2 * v' := by
  obtain ⟨z1, z2⟩ := z
  simp only [H1, hpt, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    omega
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨2 * v' - z1, by omega, by omega, rfl⟩

/-- The vertices of `H2 v' t`: column `2t`, levels `1, …, v'`. -/
theorem mem_H2 {v' t : ℕ} {z : ℕ × ℕ} :
    z ∈ H2 v' t ↔ z.2 = 2 * t ∧ 1 ≤ z.1 ∧ z.1 ≤ v' := by
  obtain ⟨z1, z2⟩ := z
  simp only [H2, hpt, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    omega
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨2 * v' - z1, by omega, by omega, rfl⟩

/-- The vertices of the `t`-th horizontal path: column `2t`, levels `1, …, 2v'`. -/
theorem mem_H {v' t : ℕ} {z : ℕ × ℕ} :
    z ∈ H1 v' t ++ H2 v' t ↔ z.2 = 2 * t ∧ 1 ≤ z.1 ∧ z.1 ≤ 2 * v' := by
  rw [List.mem_append, mem_H1, mem_H2]
  omega

/-- The vertices of `V1 h' v' p`, as linear conditions on the coordinates. -/
theorem mem_V1 {h' v' p : ℕ} {z : ℕ × ℕ} :
    z ∈ V1 h' v' p ↔
      (z.1 = p ∧ 1 ≤ z.2 ∧ z.2 < 1 + (2 * h' + 2 * v' + 1 - 2 * p - 1)) ∨
        (z.2 = 2 * h' + 2 * v' + 1 - 2 * p ∧ p ≤ z.1 ∧ z.1 < p + v') := by
  simp only [V1, jcol, List.mem_append, mem_map_range'_left, mem_map_range'_right]

/-- The vertices of `V2 h' v' k p`, as linear conditions on the coordinates. -/
theorem mem_V2 {h' v' k p : ℕ} {z : ℕ × ℕ} :
    z ∈ V2 h' v' k p ↔
      (z.1 = v' + p ∧ 2 * h' + 2 * v' + 1 - 2 * p ≤ z.2 ∧
          z.2 < 2 * h' + 2 * v' + 1 - 2 * p + (2 * k + 1 - (2 * h' + 2 * v' + 1 - 2 * p))) ∨
        (z.1 = v' + p ∧ 1 ≤ z.2 ∧ z.2 < 1 + 2 * h') := by
  simp only [V2, jcol, List.mem_append, mem_map_range'_left]

section Params

variable {h' v' k : ℕ}

/-- The horizontal paths are paths of `G_k`. -/
theorem isPath_H (hv : 1 ≤ v') (h3 : 2 * v' ≤ k) {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ k) :
    IsPath (cylGrid k) (H1 v' t ++ H2 v' t) := by
  rw [H_eq]
  refine ⟨⟨map_range'_ne_nil _ (by omega), ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
    rw [List.mem_range'_1] at hs
    rw [mem_cylGrid_verts]
    simp only [hpt]
    omega
  · apply isChain_map_range'
    intro b hb1 hb2
    simp only [hpt]
    exact grid_down_arc (by omega) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine List.Nodup.map_on ?_ List.nodup_range'
    intro x hx y hy hxy
    simp only [hpt, Prod.mk.injEq] at hxy
    rw [List.mem_range'_1] at hx hy
    omega

/-- Consecutive vertices of a vertical path form arcs of `G_k` and the level does not decrease. -/
theorem isChain_V (h1 : 1 ≤ h') (h2 : 1 ≤ v') (h3 : 2 * v' ≤ k) (h4 : h' + v' ≤ k) {p : ℕ}
    (hp1 : 1 ≤ p) (hp : p ≤ v') :
    (V1 h' v' p ++ V2 h' v' k p).IsChain (fun u w => (u, w) ∈ (cylGrid k).arcs ∧ u.1 ≤ w.1) := by
  have hj1 : 3 ≤ jcol h' v' p := by unfold jcol; omega
  have hj2 : jcol h' v' p + 1 ≤ 2 * k := by unfold jcol; omega
  have hj3 : jcol h' v' p % 2 = 1 := by unfold jcol; omega
  have hA := isChain_map_range' (R := fun u w => (u, w) ∈ (cylGrid k).arcs ∧ u.1 ≤ w.1)
    (fun j => (p, j)) 1 (jcol h' v' p - 1) (fun b hb1 hb2 =>
      ⟨grid_cyc_arc rfl rfl (by omega) (by omega) (by omega) (by omega), le_rfl⟩)
  have hB := isChain_map_range' (R := fun u w => (u, w) ∈ (cylGrid k).arcs ∧ u.1 ≤ w.1)
    (fun l => (l, jcol h' v' p)) p v' (fun b hb1 hb2 =>
      ⟨grid_up_arc rfl rfl (by omega) (by omega) (by omega) (by omega) hj3, by simp⟩)
  have hC := isChain_map_range' (R := fun u w => (u, w) ∈ (cylGrid k).arcs ∧ u.1 ≤ w.1)
    (fun j => (v' + p, j)) (jcol h' v' p) (2 * k + 1 - jcol h' v' p) (fun b hb1 hb2 =>
      ⟨grid_cyc_arc rfl rfl (by omega) (by omega) (by omega) (by omega), le_rfl⟩)
  have hE := isChain_map_range' (R := fun u w => (u, w) ∈ (cylGrid k).arcs ∧ u.1 ≤ w.1)
    (fun j => (v' + p, j)) 1 (2 * h') (fun b hb1 hb2 =>
      ⟨grid_cyc_arc rfl rfl (by omega) (by omega) (by omega) (by omega), le_rfl⟩)
  have hAl := getLast?_map_range' (fun j => (p, j)) (s := 1) (n := jcol h' v' p - 1) (by omega)
  have hBh := head?_map_range' (fun l => (l, jcol h' v' p)) (s := p) (n := v') (by omega)
  have hBl := getLast?_map_range' (fun l => (l, jcol h' v' p)) (s := p) (n := v') (by omega)
  have hCh := head?_map_range' (fun j => (v' + p, j)) (s := jcol h' v' p)
    (n := 2 * k + 1 - jcol h' v' p) (by omega)
  have hCl := getLast?_map_range' (fun j => (v' + p, j)) (s := jcol h' v' p)
    (n := 2 * k + 1 - jcol h' v' p) (by omega)
  have hEh := head?_map_range' (fun j => (v' + p, j)) (s := 1) (n := 2 * h') (by omega)
  unfold V1 V2
  refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hA, hB, junction hAl hBh ?_⟩,
    List.isChain_append.2 ⟨hC, hE, junction hCl hEh ?_⟩,
    junction (getLast?_append_of_some hBl) (head?_append_of_some hCh) ?_⟩
  · exact ⟨grid_cyc_arc rfl (by omega) (by omega) (by omega) (by omega) (by omega), le_rfl⟩
  · exact ⟨grid_wrap_arc rfl (by omega) rfl (by omega) (by omega), le_rfl⟩
  · refine ⟨grid_up_arc (by omega) rfl (by omega) (by omega) (by omega) (by omega) hj3, ?_⟩
    simp only
    omega

/-- The vertical paths are paths of `G_k`. -/
theorem isPath_V (h1 : 1 ≤ h') (h2 : 1 ≤ v') (h3 : 2 * v' ≤ k) (h4 : h' + v' ≤ k) {p : ℕ}
    (hp1 : 1 ≤ p) (hp : p ≤ v') : IsPath (cylGrid k) (V1 h' v' p ++ V2 h' v' k p) := by
  have hj1 : 3 ≤ jcol h' v' p := by unfold jcol; omega
  have hj2 : jcol h' v' p + 1 ≤ 2 * k := by unfold jcol; omega
  refine ⟨⟨?_, ?_, (isChain_V h1 h2 h3 h4 hp1 hp).imp fun _ _ h => h.1⟩, ?_⟩
  · unfold V1
    rw [List.append_assoc]
    exact List.append_ne_nil_of_left_ne_nil (map_range'_ne_nil _ (by omega)) _
  · intro z hz
    rw [mem_cylGrid_verts]
    rw [List.mem_append, mem_V1, mem_V2] at hz
    omega
  · unfold V1 V2
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_map_range'_left _ _ _, nodup_map_range'_right _ _ _, ?_⟩,
      ⟨nodup_map_range'_left _ _ _, nodup_map_range'_left _ _ _, ?_⟩, ?_⟩
    · rintro a ha b hb rfl
      rw [mem_map_range'_left] at ha
      rw [mem_map_range'_right] at hb
      omega
    · rintro a ha b hb rfl
      rw [mem_map_range'_left] at ha hb
      unfold jcol at ha
      omega
    · rintro a ha b hb rfl
      rw [List.mem_append, mem_map_range'_left, mem_map_range'_right] at ha
      rw [List.mem_append, mem_map_range'_left, mem_map_range'_left] at hb
      unfold jcol at ha hb
      omega

/-- Distinct vertical paths are disjoint. -/
theorem disjoint_V {p q : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ v') (hq1 : 1 ≤ q) (hq : q ≤ v') (hpq : p ≠ q) :
    Disjoint (V1 h' v' p ++ V2 h' v' k p).toFinset (V1 h' v' q ++ V2 h' v' k q).toFinset := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [List.mem_toFinset, List.mem_append, mem_V1, mem_V2] at hz hz'
  omega

/-- Distinct horizontal paths are disjoint. -/
theorem disjoint_H {t t' : ℕ} (htt : t ≠ t') :
    Disjoint (H1 v' t ++ H2 v' t).toFinset (H1 v' t' ++ H2 v' t').toFinset := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [List.mem_toFinset, mem_H] at hz hz'
  omega

/-- The certificate set: the vertices of `G_k` at a level above `l`. -/
def above (k l : ℕ) : Finset (ℕ × ℕ) := (cylGrid k).verts.filter fun z => l < z.1

/-- Membership in `above k l`. -/
theorem mem_above {k l : ℕ} {z : ℕ × ℕ} :
    z ∈ above k l ↔ (1 ≤ z.1 ∧ z.1 ≤ k ∧ 1 ≤ z.2 ∧ z.2 ≤ 2 * k) ∧ l < z.1 := by
  rw [above, Finset.mem_filter, mem_cylGrid_verts]

end Params

/-- **Lemma B.** The cylindrical grid of order `k ≥ max (2v') (h' + v')` has a split web with `h'`
horizontal and `v'` vertical paths and an arc-cut certificate of size `h'`. -/
theorem cylGrid_hasSplitWebCert (h' v' k : ℕ) (h1 : 1 ≤ h') (h2 : 1 ≤ v')
    (h3 : 2 * v' ≤ k) (h4 : h' + v' ≤ k) :
    HasSplitWebCert (cylGrid k) h' v' h' := by
  refine ⟨fun i => H1 v' (i.val + 1), fun i => H2 v' (i.val + 1), fun j => V1 h' v' (j.val + 1),
    fun j => V2 h' v' k (j.val + 1), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- horizontal paths
    intro i
    have hi := i.isLt
    exact ⟨isPath_H h2 h3 (by omega) (by omega), map_range'_ne_nil _ (by omega),
      map_range'_ne_nil _ (by omega)⟩
  · -- vertical paths
    intro j
    have hj := j.isLt
    have hj1 : 3 ≤ jcol h' v' (j.val + 1) := by unfold jcol; omega
    have hj2 : jcol h' v' (j.val + 1) + 1 ≤ 2 * k := by unfold jcol; omega
    refine ⟨isPath_V h1 h2 h3 h4 (by omega) (by omega), ?_, ?_⟩
    · unfold V1
      exact List.append_ne_nil_of_left_ne_nil (map_range'_ne_nil _ (by omega)) _
    · unfold V2
      exact List.append_ne_nil_of_left_ne_nil (map_range'_ne_nil _ (by omega)) _
  · -- distinct horizontal paths are disjoint
    intro i i' hii
    exact disjoint_H (fun h => hii (Fin.ext (by omega)))
  · -- distinct vertical paths are disjoint
    intro j j' hjj
    have hj := j.isLt
    have hj' := j'.isLt
    exact disjoint_V (by omega) (by omega) (by omega) (by omega) (fun h => hjj (Fin.ext (by omega)))
  · -- the three intersection conditions
    intro i j
    have hi := i.isLt
    have hj := j.isLt
    refine ⟨⟨(j.val + 1, 2 * (i.val + 1)), ?_, ?_⟩, ?_,
      ⟨(v' + (j.val + 1), 2 * (i.val + 1)), ?_, ?_⟩⟩
    · rw [mem_V1]; dsimp only; omega
    · rw [mem_H2]; dsimp only; omega
    · intro x hx hxH
      rw [mem_V2] at hx
      rw [mem_H] at hxH
      rw [mem_H1]
      omega
    · rw [mem_V2]; dsimp only; omega
    · rw [mem_H1]; dsimp only; omega
  · -- the arc-cut certificate
    show HasCutCert (fun i : Fin h' => H1 v' (i.val + 1) ++ H2 v' (i.val + 1))
      (fun j : Fin v' => V1 h' v' (j.val + 1) ++ V2 h' v' k (j.val + 1)) h'
    intro i L₁ L₂ hL x y hx hy _
    have hi := i.isLt
    beta_reduce at hL
    rw [H_eq, List.map_eq_append_iff] at hL
    obtain ⟨l₁, l₂, hl, rfl, rfl⟩ := hL
    obtain ⟨m, hm, rfl, rfl⟩ := List.range'_eq_append_iff.1 hl
    have hm2 : m < 2 * v' := by
      by_contra hcon
      have : 2 * v' - m = 0 := by omega
      rw [this] at hy
      simp at hy
    rw [head?_map_range' _ (by omega), Option.some.injEq] at hy
    subst hy
    refine ⟨above k (2 * v' - m), ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      rw [List.mem_range'_1] at hs
      rw [mem_above]
      simp only [hpt]
      omega
    · intro z hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
      rw [List.mem_range'_1] at hs
      rw [mem_above]
      simp only [hpt]
      omega
    · obtain ⟨l, hl'⟩ : ∃ l, l = 2 * v' - m := ⟨_, rfl⟩
      rw [← hl']
      calc (outArcs (unionArcs (fun i => H1 v' (i.val + 1) ++ H2 v' (i.val + 1))
              (fun j => V1 h' v' (j.val + 1) ++ V2 h' v' k (j.val + 1))) (above k l)).card
          ≤ (Finset.univ.image fun i' : Fin h' =>
              ((l + 1, 2 * (i'.val + 1)), (l, 2 * (i'.val + 1)))).card := by
            apply Finset.card_le_card
            intro e he
            rw [mem_outArcs] at he
            obtain ⟨heU, he1, he2⟩ := he
            rw [unionArcs, Finset.mem_union] at heU
            rcases heU with hH | hW
            · obtain ⟨i', hi'⟩ := mem_famArcs.1 hH
              have hi'lt := i'.isLt
              rw [H_eq, mem_listArcs_map_range'] at hi'
              obtain ⟨b, hb1, hb2, rfl⟩ := hi'
              rw [mem_above] at he1 he2
              simp only [hpt] at he1 he2
              refine Finset.mem_image.2 ⟨i', Finset.mem_univ _, ?_⟩
              simp only [hpt, Prod.mk.injEq, and_true]
              omega
            · obtain ⟨j', hj'⟩ := mem_famArcs.1 hW
              have hj'lt := j'.isLt
              have hc := (isChain_iff_listArcs.1
                (isChain_V h1 h2 h3 h4 (p := j'.val + 1) (by omega) (by omega))) e hj'
              have hv := Digraph.snd_mem_verts hc.1
              rw [mem_cylGrid_verts] at hv
              rw [mem_above] at he1 he2
              exact absurd ⟨hv, lt_of_lt_of_le he1.2 hc.2⟩ he2
        _ ≤ (Finset.univ : Finset (Fin h')).card := Finset.card_image_le
        _ = h' := by simp

end Paper.Lib.WebGrid
