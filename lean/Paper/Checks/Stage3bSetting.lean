import Paper.Checks.Stage3bInst

/-!
# An explicit setting of `def:s3-oneshift-refs`

The setting `hSetting N m σ`: the clusters `S_1, …, S_m` of the complete bipartite path of
`Paper.Checks.Stage3bInst` (width `N`), the identity linkages `𝓛_i = {a_{i,c} b_{i,c}}`, the reference
`R^x` through `a_{1,x}, b_{1,x}, a_{2,x}, …, b_{m,x}` with label `x`, and in each cluster `S_i` the orders
`a_{i,σ_i(1)} < ⋯ < a_{i,σ_i(N)}` and `b_{i,σ_i(1)} < ⋯ < b_{i,σ_i(N)}`, for involutions `σ_i` of `[N]`.
Hence `a_i(x) = a_{i,x}`, `b_i(x) = b_{i,x}` and `pos_i(x) = σ_i(x)` (`hSetting_pos`), and, since the
clusters are complete bipartite, every bijection between label sets is realized in every interval
(`hSetting_isRealized`).
-/

namespace Paper.Checks

open Paper.Defs

namespace S3bAux

/-- The reference with label `x` through the clusters `S_1, …, S_m`. -/
def hRef (m x : ℕ) : List SV := (List.range (2 * m)).map (fun k => (k / 2 + 1, k % 2, x))

/-- The setting: width `N`, clusters `S_1, …, S_m` (inside the cycle of length `m + 1`), orders given by
`σ`. -/
def hSetting (N m : ℕ) (σ : ℕ → ℕ → ℕ) : S3Refs SV where
  D := hD N (m + 1)
  P := hData N (m + 1)
  N := N
  m := m
  ordA i := (List.range' 1 N).map (fun c => (i, 0, σ i c))
  ordB i := (List.range' 1 N).map (fun c => (i, 1, σ i c))
  L i := (Finset.Icc 1 N).image (fun c => [(i, 0, c), (i, 1, c)])
  ref x := hRef m x

/-- The orders: every `σ_i` is an involution that maps `[N]` into itself. -/
structure IsInvol (N : ℕ) (σ : ℕ → ℕ → ℕ) : Prop where
  invol : ∀ i c, σ i (σ i c) = c
  maps : ∀ i c, 1 ≤ c → c ≤ N → 1 ≤ σ i c ∧ σ i c ≤ N

theorem isInvol_id (N : ℕ) : IsInvol N (fun _ c => c) := ⟨fun _ _ => rfl, fun _ _ h1 h2 => ⟨h1, h2⟩⟩

/-- Transpositions `(u_i v_i)` with `u_i, v_i ∈ [N]` (the identity if `u_i = v_i`). -/
theorem isInvol_swap (N : ℕ) (u v : ℕ → ℕ) (hu : ∀ i, 1 ≤ u i ∧ u i ≤ N) (hv : ∀ i, 1 ≤ v i ∧ v i ≤ N) :
    IsInvol N (fun i c => Equiv.swap (u i) (v i) c) := by
  refine ⟨fun i c => Equiv.swap_apply_self _ _ _, fun i c h1 h2 => ?_⟩
  rw [Equiv.swap_apply_def]
  have := hu i
  have := hv i
  split_ifs <;> omega

/-! ### References -/

theorem hRef_succ (m x : ℕ) : hRef (m + 1) x = hRef m x ++ [(m + 1, 0, x), (m + 1, 1, x)] := by
  have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  have e1 : 2 * m / 2 + 1 = m + 1 := by omega
  have e2 : 2 * m % 2 = 0 := by omega
  have e3 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
  have e4 : (2 * m + 1) % 2 = 1 := by omega
  simp only [hRef, h1, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc, List.cons_append, List.nil_append, e1, e2, e3, e4]

theorem hRef_one (x : ℕ) : hRef 1 x = [(1, 0, x), (1, 1, x)] := by
  simp [hRef, List.range_succ]

theorem refPathFrom_eq {V : Type} [DecidableEq V] {R : Finset (List V)} {x : V} {Q : List V}
    (hQ : Q ∈ R) (hx : StartsAt Q x) (huniq : ∀ Q' ∈ R, StartsAt Q' x → Q' = Q) :
    refPathFrom R x = Q := by
  unfold refPathFrom
  have h : ∃ Q ∈ R, StartsAt Q x := ⟨Q, hQ, hx⟩
  rw [dite_eq_left h]
  exact huniq _ (Classical.choose_spec h).1 (Classical.choose_spec h).2

theorem refUpTo_hSetting {N m : ℕ} {σ : ℕ → ℕ → ℕ} {x : ℕ} (hx : 1 ≤ x ∧ x ≤ N) :
    ∀ k, k + 1 ≤ m →
      refUpTo (hData N (m + 1)) (hSetting N m σ).L 1 [(1, 0, x), (1, 1, x)] k = hRef (k + 1) x := by
  intro k
  induction k with
  | zero => intro _; rw [hRef_one]; rfl
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    show refStep (hData N (m + 1)) (hSetting N m σ).L (1 + k)
      (refUpTo (hData N (m + 1)) (hSetting N m σ).L 1 [(1, 0, x), (1, 1, x)] k) = _
    rw [hprev, refStep, hRef_succ]
    have hlast : (hRef k x ++ [(k + 1, 0, x), (k + 1, 1, x)]).getLast? = some (k + 1, 1, x) := by
      simp [List.getLast?_append]
    rw [hlast]
    simp only
    have hnext : hNext (m + 1) (1 + k) = k + 2 := by
      rw [hNext_of_lt (n := m + 1) (i := 1 + k) (by omega)]; ring
    have hP1 : refPathFrom ((hData N (m + 1)).P (1 + k)) (k + 1, 1, x) = [(k + 1, 1, x), (k + 2, 0, x)] := by
      apply refPathFrom_eq
      · show _ ∈ hP N (m + 1) (1 + k)
        refine Finset.mem_image.2 ⟨x, Finset.mem_Icc.2 hx, ?_⟩
        rw [hnext, show 1 + k = k + 1 by ring]
      · rfl
      · intro Q' hQ' hst
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hQ'
        simp only [StartsAt, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hst
        rw [hnext, hst.2.2, show 1 + k = k + 1 by ring]
    rw [hP1]
    have hL : refPathFrom ((hSetting N m σ).L (1 + k + 1)) (k + 2, 0, x) = [(k + 2, 0, x), (k + 2, 1, x)] := by
      apply refPathFrom_eq
      · show _ ∈ (Finset.Icc 1 N).image (fun c => [(1 + k + 1, 0, c), (1 + k + 1, 1, c)])
        rw [show 1 + k + 1 = k + 2 by ring]
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hx)
      · rfl
      · intro Q' hQ' hst
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hQ'
        simp only [StartsAt, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hst
        rw [hst.2.2, show 1 + k + 1 = k + 2 by ring]
    simp only [List.getLast?_cons_cons, List.getLast?_singleton]
    rw [hL, hRef_succ (k + 1), hRef_succ k]
    simp [concat]

/-- The segment of the reference `R^x` in `S_i`. -/
theorem hRef_filter {N : ℕ} {x : ℕ} (hx : 1 ≤ x ∧ x ≤ N) (i : ℕ) :
    ∀ m, (hRef m x).filter (fun v => decide (v ∈ (hS N i).verts)) =
      if 1 ≤ i ∧ i ≤ m then [(i, 0, x), (i, 1, x)] else [] := by
  intro m
  induction m with
  | zero => simp [hRef]; omega
  | succ m ih =>
    rw [hRef_succ, List.filter_append, ih]
    by_cases hi : i = m + 1
    · subst hi
      have h1 : ¬ (1 ≤ m + 1 ∧ m + 1 ≤ m) := by omega
      have h1' : 1 ≤ m + 1 ∧ m + 1 ≤ m + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h1']
      simp [mem_hS_verts, hx.1, hx.2]
    · have h2 : ¬ ((m + 1, 0, x) ∈ (hS N i).verts) := by
        rw [mem_hS_verts]; omega
      have h3 : ¬ ((m + 1, 1, x) ∈ (hS N i).verts) := by
        rw [mem_hS_verts]; omega
      simp only [List.filter_cons, h2, h3, decide_false, Bool.false_eq_true, ite_false,
        List.filter_nil, List.append_nil]
      by_cases hm : 1 ≤ i ∧ i ≤ m
      · have hm' : 1 ≤ i ∧ i ≤ m + 1 := by omega
        rw [ite_eq_left hm, ite_eq_left hm']
      · have hm' : ¬ (1 ≤ i ∧ i ≤ m + 1) := by omega
        rw [ite_eq_right hm, ite_eq_right hm']

/-! ### The setting -/

variable {N m : ℕ} {σ : ℕ → ℕ → ℕ}

theorem hSetting_seg {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (hx : 1 ≤ x ∧ x ≤ N) :
    (hSetting N m σ).seg x i = [(i, 0, x), (i, 1, x)] := by
  show (hRef m x).filter (fun v => decide (v ∈ (hS N i).verts)) = _
  rw [hRef_filter hx i m, ite_eq_left hi]

theorem hSetting_a {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (hx : 1 ≤ x ∧ x ≤ N) :
    (hSetting N m σ).a i x = (i, 0, x) := by
  simp [S3Refs.a, hSetting_seg hi hx]

theorem hSetting_b {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (hx : 1 ≤ x ∧ x ≤ N) :
    (hSetting N m σ).b i x = (i, 1, x) := by
  simp [S3Refs.b, hSetting_seg hi hx]

theorem getElem?_ordList {i t : ℕ} (k : ℕ) :
    ((List.range' 1 N).map (fun c => (i, t, σ i c)))[k]? =
      if k < N then some (i, t, σ i (1 + k)) else none := by
  split_ifs with hk
  · rw [List.getElem?_map, List.getElem?_range' hk]; simp
  · exact List.getElem?_eq_none (by simp; omega)

theorem precedes_ordList (hσ : IsInvol N σ) {i t x y : ℕ} (hx : 1 ≤ x ∧ x ≤ N) (hy : 1 ≤ y ∧ y ≤ N) :
    Precedes ((List.range' 1 N).map (fun c => (i, t, σ i c))) (i, t, y) (i, t, x) ↔ σ i y < σ i x := by
  have key : ∀ (k z : ℕ), 1 ≤ z → z ≤ N →
      (((List.range' 1 N).map (fun c => (i, t, σ i c)))[k]? = some (i, t, z) ↔ k < N ∧ 1 + k = σ i z) := by
    intro k z _ _
    rw [getElem?_ordList]
    split_ifs with hk
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and, hk]
      constructor
      · intro h; rw [← h, hσ.invol]
      · intro h; rw [h, hσ.invol]
    · simp [hk]
  have hmx := hσ.maps i x hx.1 hx.2
  have hmy := hσ.maps i y hy.1 hy.2
  constructor
  · rintro ⟨-, k1, k2, hk, h1, h2⟩
    rw [key k1 y hy.1 hy.2] at h1
    rw [key k2 x hx.1 hx.2] at h2
    omega
  · intro h
    refine ⟨?_, σ i y - 1, σ i x - 1, by omega, (key _ y hy.1 hy.2).2 ⟨by omega, by omega⟩,
      (key _ x hx.1 hx.2).2 ⟨by omega, by omega⟩⟩
    intro heq
    simp only [Prod.mk.injEq, true_and] at heq
    rw [heq] at h
    exact lt_irrefl _ h

theorem hSetting_lt (hσ : IsInvol N σ) {i x y : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (hx : 1 ≤ x ∧ x ≤ N)
    (hy : 1 ≤ y ∧ y ≤ N) : (hSetting N m σ).lt i y x ↔ σ i y < σ i x := by
  show Precedes ((List.range' 1 N).map (fun c => (i, 0, σ i c))) ((hSetting N m σ).a i y)
    ((hSetting N m σ).a i x) ↔ _
  rw [hSetting_a hi hx, hSetting_a hi hy]
  exact precedes_ordList hσ hx hy

/-- `pos_i(x) = σ_i(x)`. -/
theorem hSetting_pos (hσ : IsInvol N σ) {i x : ℕ} (hi : 1 ≤ i ∧ i ≤ m) (hx : 1 ≤ x ∧ x ≤ N) :
    (hSetting N m σ).pos i x = σ i x := by
  classical
  unfold S3Refs.pos
  have hfilter : (Finset.Icc 1 (hSetting N m σ).N).filter (fun y => (hSetting N m σ).lt i y x) =
      (Finset.Ico 1 (σ i x)).image (σ i) := by
    show (Finset.Icc 1 N).filter _ = _
    have hmx := hσ.maps i x hx.1 hx.2
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hy, hlt⟩
      rw [hSetting_lt hσ hi hx hy] at hlt
      have := hσ.maps i y hy.1 hy.2
      exact ⟨σ i y, ⟨by omega, hlt⟩, hσ.invol i y⟩
    · rintro ⟨c, hc, rfl⟩
      have hcN : 1 ≤ c ∧ c ≤ N := ⟨hc.1, by omega⟩
      have := hσ.maps i c hcN.1 hcN.2
      refine ⟨this, ?_⟩
      rw [hSetting_lt hσ hi hx this, hσ.invol]
      exact hc.2
  rw [hfilter, Finset.card_image_of_injOn]
  · simp only [Nat.card_Ico]
    have := hσ.maps i x hx.1 hx.2
    omega
  · intro a _ b _ h
    have := congrArg (σ i) h
    simpa [hσ.invol] using this

/-- The conditions of `IsSetting` on one cluster `S_i`. -/
theorem hSetting_cluster (hσ : IsInvol N σ) (i : ℕ) :
    IsOrderOf ((List.range' 1 N).map (fun c => ((i, 0, σ i c) : SV))) (hA N i) ∧
    IsOrderOf ((List.range' 1 N).map (fun c => ((i, 1, σ i c) : SV))) (hB N i) ∧
    HasOneShiftRouting (hS N i) ((List.range' 1 N).map (fun c => ((i, 0, σ i c) : SV)))
      ((List.range' 1 N).map (fun c => ((i, 1, σ i c) : SV))) ∧
    IsLinkage (hS N i) ((Finset.Icc 1 N).image (fun c => [((i, 0, c) : SV), (i, 1, c)])) ∧
    ((Finset.Icc 1 N).image (fun c => [((i, 0, c) : SV), (i, 1, c)])).card = N ∧
    ∀ e ∈ (((List.range' 1 N).map (fun c => ((i, 0, σ i c) : SV))).zip
        ((List.range' 1 N).map (fun c => ((i, 1, σ i c) : SV)))).toFinset,
      ∃ Q ∈ (Finset.Icc 1 N).image (fun c => [((i, 0, c) : SV), (i, 1, c)]),
        StartsAt Q e.1 ∧ EndsAt Q e.2 := by
  have hinj : ∀ t : ℕ, ∀ a ∈ List.range' 1 N, ∀ b ∈ List.range' 1 N,
      ((i, t, σ i a) : SV) = (i, t, σ i b) → a = b := by
    intro t a _ b _ h
    have := congrArg (σ i) (Prod.mk.inj (Prod.mk.inj h).2).2
    simpa [hσ.invol] using this
  have hnodup : ∀ t : ℕ, ((List.range' 1 N).map (fun c => ((i, t, σ i c) : SV))).Nodup :=
    fun t => List.Nodup.map_on (hinj t) List.nodup_range'
  have hto : ∀ t : ℕ, ((List.range' 1 N).map (fun c => ((i, t, σ i c) : SV))).toFinset =
      (Finset.Icc 1 N).image (fun c => ((i, t, c) : SV)) := by
    intro t
    ext ⟨a, t', c⟩
    simp only [List.mem_toFinset, List.mem_map, List.mem_range'_1, Prod.mk.injEq, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨d, hd, h1, h2, h3⟩
      have := hσ.maps i d hd.1 (by omega)
      exact ⟨σ i d, this, h1, h2, h3⟩
    · rintro ⟨d, hd, h1, h2, h3⟩
      have := hσ.maps i d hd.1 hd.2
      exact ⟨σ i d, ⟨this.1, by omega⟩, h1, h2, by rw [hσ.invol]; exact h3⟩
  have htoA : ((List.range' 1 N).map (fun c => ((i, 0, σ i c) : SV))).toFinset = hA N i := hto 0
  have htoB : ((List.range' 1 N).map (fun c => ((i, 1, σ i c) : SV))).toFinset = hB N i := hto 1
  refine ⟨⟨hnodup 0, htoA⟩, ⟨hnodup 1, htoB⟩, ?_, ?_, ?_, ?_⟩
  · -- one-shift routing (every partial matching is realized)
    refine ⟨⟨hnodup 0, hnodup 1, ?_, ?_, ?_⟩, by simp, ?_⟩
    · rw [htoA, htoB, Finset.disjoint_left]
      rintro ⟨a, t, c⟩ h h'
      rw [mem_hA] at h
      rw [mem_hB] at h'
      omega
    · rw [htoA]
      rintro ⟨a, t, c⟩ h
      rw [mem_hA] at h
      rw [mem_hS_verts]; omega
    · rw [htoB]
      rintro ⟨a, t, c⟩ h
      rw [mem_hB] at h
      rw [mem_hS_verts]; omega
    · intro M hM _ _ _
      have hM' : ∀ e ∈ M, e.1 ∈ hA N i ∧ e.2 ∈ hB N i := by
        intro e he
        rw [← htoA, ← htoB, List.mem_toFinset, List.mem_toFinset]
        exact hM.1 e he
      obtain ⟨hpath, hdisj⟩ := hS_realize hM' hM.2.1 hM.2.2
      exact ⟨fun e => [e.1, e.2], fun e he => ⟨hpath e he, rfl, rfl⟩, hdisj⟩
  · -- `𝓛_i` is a linkage of `S_i`
    refine ⟨?_, ?_⟩
    · intro Q hQ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      apply isPath_pair
      rw [mem_hS_arcs]
      have := Finset.mem_Icc.1 hc
      omega
    · intro Q hQ Q' hQ' hne
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp at h <;> omega
  · rw [Finset.card_image_of_injective _ (fun c d h => by simpa using h)]
    simp
  · intro e he
    rw [List.mem_toFinset, List.zip_map'] at he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range'_1] at hc
    have := hσ.maps i c hc.1 (by omega)
    exact ⟨[(i, 0, σ i c), (i, 1, σ i c)],
      Finset.mem_image_of_mem _ (Finset.mem_Icc.2 this), rfl, rfl⟩

theorem hSetting_isSetting (hσ : IsInvol N σ) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (hSetting N m σ).IsSetting := by
  refine ⟨hN, hData_isWLPath (N := N) (n := m + 1) (a := 1) (b := m) hN hm (by omega),
    fun i _ => hSetting_cluster hσ i, ?_⟩
  · -- the labelling is a bijection onto the references
    have href : ∀ x, 1 ≤ x → x ≤ N →
        refUpTo (hData N (m + 1)) (hSetting N m σ).L 1 [(1, 0, x), (1, 1, x)] (m - 1) = hRef m x := by
      intro x h1 h2
      rw [refUpTo_hSetting ⟨h1, h2⟩ (m - 1) (by omega)]
      congr 1; omega
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' := Finset.mem_Icc.1 (Finset.mem_coe.1 hx)
      apply Finset.mem_coe.2
      refine Finset.mem_image.2 ⟨[(1, 0, x), (1, 1, x)], ?_, href x hx'.1 hx'.2⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hx')
    · intro x _ y _ h
      have h' : (hRef m x).head? = (hRef m y).head? := congrArg List.head? h
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [hRef, show 2 * (m' + 1) = 2 * m' + 1 + 1 by ring, List.range_succ_eq_map] at h'
      exact h'
    · intro R hR
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hR)
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      have hc' := Finset.mem_Icc.1 hc
      exact ⟨c, Finset.mem_coe.2 hc, (href c hc'.1 hc'.2).symm⟩

/-! ### Every bijection is realized -/

theorem part_verts_of_cluster {n g h i : ℕ} (hi : g ≤ i ∧ i ≤ h) {v : SV} (hv : v ∈ (hS N i).verts) :
    v ∈ ((hData N n).part g h).verts :=
  Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 hi, hv⟩)

theorem part_arcs_of_cluster {n g h i : ℕ} (hi : g ≤ i ∧ i ≤ h) {e : SV × SV} (he : e ∈ (hS N i).arcs) :
    e ∈ ((hData N n).part g h).arcs :=
  Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_Icc.2 hi, he⟩)

theorem part_arcs_of_join {n g h i c : ℕ} (hi : g ≤ i ∧ i < h) (hc : 1 ≤ c ∧ c ≤ N) :
    ((i, 1, c), (hNext n i, 0, c)) ∈ ((hData N n).part g h).arcs := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨[(i, 1, c), (hNext n i, 0, c)],
    Finset.mem_biUnion.2 ⟨i, Finset.mem_Ico.2 hi, hP_path_mem (Finset.mem_Icc.2 hc)⟩, ?_⟩)
  rw [listGraph_pair_arcs (by simp)]
  exact Finset.mem_singleton_self _

/-- The path from `a_{g,x}` along the reference `R^x` to `a_{h,x}`, and then to `b_{h,y}`. -/
def hRoute (g h x y : ℕ) : List SV :=
  (List.range (2 * (h - g) + 2)).map
    (fun k => if k = 2 * (h - g) + 1 then (h, 1, y) else (g + k / 2, k % 2, x))

theorem hRoute_isPath {n g h x y : ℕ} (hgh : g ≤ h) (hhn : h < n) (hx : 1 ≤ x ∧ x ≤ N)
    (hy : 1 ≤ y ∧ y ≤ N) : IsPath ((hData N n).part g h) (hRoute g h x y) := by
  refine ⟨isWalk_map_range (by omega) ?_ ?_, nodup_map_range ?_⟩
  · intro k hk
    by_cases hk' : k = 2 * (h - g) + 1
    · rw [ite_eq_left hk']
      exact part_verts_of_cluster ⟨hgh, le_refl _⟩ (mem_hS_verts.2 ⟨rfl, by omega, hy⟩)
    · rw [ite_eq_right hk']
      exact part_verts_of_cluster (i := g + k / 2) ⟨by omega, by omega⟩
        (mem_hS_verts.2 ⟨rfl, by omega, hx⟩)
  · intro k hk
    obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · have e1 : 2 * j / 2 = j := by omega
      have e2 : 2 * j % 2 = 0 := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      rw [ite_eq_right (show ¬ (2 * j = 2 * (h - g) + 1) by omega), e1, e2]
      by_cases hj : 2 * j + 1 = 2 * (h - g) + 1
      · rw [ite_eq_left hj]
        exact part_arcs_of_cluster ⟨hgh, le_refl _⟩ (mem_hS_arcs.2 (by omega))
      · rw [ite_eq_right hj, e3, e4]
        exact part_arcs_of_cluster (i := g + j) ⟨by omega, by omega⟩ (mem_hS_arcs.2 (by omega))
    · have e1 : (2 * j + 1) / 2 = j := by omega
      have e2 : (2 * j + 1) % 2 = 1 := by omega
      have e3 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e4 : (2 * j + 1 + 1) % 2 = 0 := by omega
      rw [ite_eq_right (show ¬ (2 * j + 1 = 2 * (h - g) + 1) by omega),
        ite_eq_right (show ¬ (2 * j + 1 + 1 = 2 * (h - g) + 1) by omega), e1, e2, e3, e4]
      have := part_arcs_of_join (N := N) (n := n) (g := g) (h := h) (i := g + j) ⟨by omega, by omega⟩ hx
      rwa [hNext_of_lt (by omega), show g + j + 1 = g + (j + 1) by ring] at this
  · intro a ha b hb hab
    by_cases ha' : a = 2 * (h - g) + 1 <;> by_cases hb' : b = 2 * (h - g) + 1
    · omega
    · rw [ite_eq_left ha', ite_eq_right hb'] at hab
      simp only [Prod.mk.injEq] at hab
      omega
    · rw [ite_eq_right ha', ite_eq_left hb'] at hab
      simp only [Prod.mk.injEq] at hab
      omega
    · rw [ite_eq_right ha', ite_eq_right hb'] at hab
      simp only [Prod.mk.injEq] at hab
      omega

theorem mem_hRoute {g h x y : ℕ} {v : SV} :
    v ∈ hRoute g h x y ↔ ∃ k < 2 * (h - g) + 2,
      (if k = 2 * (h - g) + 1 then (h, 1, y) else (g + k / 2, k % 2, x)) = v := by
  simp [hRoute]

theorem hRoute_startsAt {g h x y : ℕ} : StartsAt (hRoute g h x y) (g, 0, x) := by
  unfold hRoute
  rw [show 2 * (h - g) + 2 = (2 * (h - g) + 1) + 1 by ring, List.range_succ_eq_map]
  simp [StartsAt]

theorem hRoute_endsAt {g h x y : ℕ} : EndsAt (hRoute g h x y) (h, 1, y) := by
  unfold hRoute
  rw [show 2 * (h - g) + 2 = (2 * (h - g) + 1) + 1 by ring, List.range_succ]
  simp [EndsAt, List.getLast?_append]

/-- In the setting, every bijection between label sets is realized in every interval. -/
theorem hSetting_isRealized (hσ : IsInvol N σ) {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h ≤ m)
    {X Y : Finset ℕ} (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ Finset.Icc 1 N) (φ : ↥X ≃ ↥Y) :
    (hSetting N m σ).IsRealized g h φ := by
  have _ := hσ
  have hxN : ∀ x : ↥X, 1 ≤ (x : ℕ) ∧ (x : ℕ) ≤ N := fun x => Finset.mem_Icc.1 (hX x.2)
  have hyN : ∀ y : ↥Y, 1 ≤ (y : ℕ) ∧ (y : ℕ) ≤ N := fun y => Finset.mem_Icc.1 (hY y.2)
  refine ⟨fun x => hRoute g h x (φ x), fun x => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hRoute_isPath (n := m + 1) hgh (by omega) (hxN x) (hyN (φ x))
  · rw [hSetting_a (N := N) (m := m) (σ := σ) ⟨hg, by omega⟩ (hxN x)]
    exact hRoute_startsAt
  · rw [hSetting_b (N := N) (m := m) (σ := σ) ⟨by omega, hhm⟩ (hyN (φ x))]
    exact hRoute_endsAt
  · intro x x' hne
    have hne' : (x : ℕ) ≠ x' := fun h => hne (Subtype.ext h)
    have hφ : (φ x : ℕ) ≠ φ x' := fun h => hne (φ.injective (Subtype.ext h))
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, mem_hRoute] at hv hv'
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, hab⟩ := hv'
    by_cases ha' : a = 2 * (h - g) + 1 <;> by_cases hb' : b = 2 * (h - g) + 1
    · rw [ite_eq_left ha', ite_eq_left hb'] at hab
      simp only [Prod.mk.injEq] at hab
      exact hφ hab.2.2.symm
    · rw [ite_eq_left ha', ite_eq_right hb'] at hab
      simp only [Prod.mk.injEq] at hab
      omega
    · rw [ite_eq_right ha', ite_eq_left hb'] at hab
      simp only [Prod.mk.injEq] at hab
      omega
    · rw [ite_eq_right ha', ite_eq_right hb'] at hab
      simp only [Prod.mk.injEq] at hab
      exact hne' hab.2.2.symm

/-- In the setting, every fiber of an interval is the set of all bijections. -/
theorem hSetting_fiber (hσ : IsInvol N σ) {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h ≤ m)
    {X Y : Finset ℕ} (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ Finset.Icc 1 N) :
    (hSetting N m σ).fiber g h X Y = Finset.univ := by
  classical
  unfold S3Refs.fiber
  exact Finset.filter_true_of_mem (fun φ _ => hSetting_isRealized hσ hg hgh hhm hX hY φ)

theorem hSetting_fiber_card (hσ : IsInvol N σ) {g h : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h ≤ m)
    {X Y : Finset ℕ} (hX : X ⊆ Finset.Icc 1 N) (hY : Y ⊆ Finset.Icc 1 N) (hXY : X.card = Y.card) :
    ((hSetting N m σ).fiber g h X Y).card = X.card.factorial := by
  rw [hSetting_fiber hσ hg hgh hhm hX hY, Finset.card_univ,
    Fintype.card_equiv (Finset.equivOfCardEq hXY)]
  simp

/-- In the setting, the maximum size of a rank-`p` fiber is `p!` (for `p ≤ N`). -/
theorem hSetting_maxFiber (hσ : IsInvol N σ) {g h p : ℕ} (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h ≤ m)
    (hp : p ≤ N) : (hSetting N m σ).maxFiber g h p = p.factorial := by
  unfold S3Refs.maxFiber
  have hne : (((Finset.Icc 1 N).powersetCard p) ×ˢ ((Finset.Icc 1 N).powersetCard p)).Nonempty := by
    obtain ⟨X, hX⟩ := Finset.powersetCard_nonempty.2 (by simpa using hp : p ≤ (Finset.Icc 1 N).card)
    exact ⟨(X, X), Finset.mem_product.2 ⟨hX, hX⟩⟩
  show (((Finset.Icc 1 N).powersetCard p) ×ˢ ((Finset.Icc 1 N).powersetCard p)).sup _ = _
  rw [Finset.sup_congr rfl (g := fun _ => p.factorial), Finset.sup_const hne]
  intro XY hXY
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hXY
  obtain ⟨hX, hXc⟩ := Finset.mem_powersetCard.1 h1
  obtain ⟨hY, hYc⟩ := Finset.mem_powersetCard.1 h2
  show ((hSetting N m σ).fiber g h XY.1 XY.2).card = _
  rw [hSetting_fiber_card hσ hg hgh hhm hX hY (by rw [hXc, hYc]), hXc]

end S3bAux

end Paper.Checks
