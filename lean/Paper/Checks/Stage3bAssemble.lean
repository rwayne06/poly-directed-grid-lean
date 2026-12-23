import Paper.Checks.Stage3bRefs
import Paper.Checks.Stage3bGrid
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Non-vacuity check for `lem_anchored_grid.step_join_and_assemble`

In the complete bipartite path `hData N n` of `Paper.Checks.Stage3bInst`, every interval of clusters
`S_g, …, S_h` provides:

* buffer sets (`part_hasBufferSets`): the first `w` vertices of `A(S_g)` and of `B(S_h)`, in their natural
  orders, have increasing linkage through every rank in `D_{g,h}` and are well-linked there (every
  partial matching is realized by routes along the references, `part_realize`);
* active-block data (`part_active`): the `w` references `a_{g,c} ⋯ b_{h,c}` (`c ∈ [w]`) and a diagonal
  clean column for them, when the block has more than `w` clusters.

For `K = 2` (`w_K = 10`, `q_K = 4`, `ℓ_A = 9⁴`), the blocks `B_0, A_1, …, A_4, B_4` of the proof of
`lem:anchored-grid` in the path `S_0, …, S_{C(2)}` of width `W(2)` satisfy all the hypotheses of
`lem_anchored_grid.step_join_and_assemble`.
-/

namespace Paper.Checks

open Paper.Defs S3bAux S3bGrid

namespace S3bAsm

variable {N n : ℕ}

theorem hRoute_disjoint {g h c c' d d' : ℕ} (hcc : c ≠ c') (hdd : d ≠ d') :
    Disjoint (hRoute g h c d).toFinset (hRoute g h c' d').toFinset := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [List.mem_toFinset, mem_hRoute] at hv hv'
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨b, hb, hab⟩ := hv'
  by_cases ha' : a = 2 * (h - g) + 1 <;> by_cases hb' : b = 2 * (h - g) + 1
  · rw [ite_eq_left ha', ite_eq_left hb'] at hab
    simp only [Prod.mk.injEq] at hab
    exact hdd hab.2.2.symm
  · rw [ite_eq_left ha', ite_eq_right hb'] at hab
    simp only [Prod.mk.injEq] at hab
    omega
  · rw [ite_eq_right ha', ite_eq_left hb'] at hab
    simp only [Prod.mk.injEq] at hab
    omega
  · rw [ite_eq_right ha', ite_eq_right hb'] at hab
    simp only [Prod.mk.injEq] at hab
    exact hcc hab.2.2.symm

theorem eq_of_mem_hA {w g : ℕ} {x : SV} (hx : x ∈ hA w g) : x = (g, 0, x.2.2) ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ w := by
  obtain ⟨a, t, c⟩ := x
  rw [mem_hA] at hx
  obtain ⟨rfl, rfl, hc⟩ := hx
  exact ⟨rfl, hc⟩

theorem eq_of_mem_hB {w h : ℕ} {x : SV} (hx : x ∈ hB w h) : x = (h, 1, x.2.2) ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ w := by
  obtain ⟨a, t, c⟩ := x
  rw [mem_hB] at hx
  obtain ⟨rfl, rfl, hc⟩ := hx
  exact ⟨rfl, hc⟩

/-- Every set of pairs `(a_{g,c}, b_{h,d})` (`c, d ≤ w ≤ N`) with distinct first entries and distinct second
entries is realized in `D_{g,h}` by the routes `hRoute g h c d`. -/
theorem part_realize {w g h : ℕ} (hwN : w ≤ N) (hgh : g ≤ h) (hhn : h < n) {M : Finset (SV × SV)}
    (hM : ∀ e ∈ M, e.1 ∈ hA w g ∧ e.2 ∈ hB w h)
    (h1 : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') (h2 : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') :
    (∀ e ∈ M, IsPath ((hData N n).part g h) (hRoute g h e.1.2.2 e.2.2.2) ∧
      StartsAt (hRoute g h e.1.2.2 e.2.2.2) e.1 ∧ EndsAt (hRoute g h e.1.2.2 e.2.2.2) e.2) ∧
    ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' →
      Disjoint (hRoute g h e.1.2.2 e.2.2.2).toFinset (hRoute g h e'.1.2.2 e'.2.2.2).toFinset := by
  refine ⟨fun e he => ?_, fun e he e' he' hne => ?_⟩
  · obtain ⟨hA', hB'⟩ := hM e he
    obtain ⟨e1, c1, c2⟩ := eq_of_mem_hA hA'
    obtain ⟨e2, d1, d2⟩ := eq_of_mem_hB hB'
    refine ⟨hRoute_isPath hgh hhn ⟨c1, by omega⟩ ⟨d1, by omega⟩, ?_, ?_⟩
    · rw [e1]; exact hRoute_startsAt
    · rw [e2]; exact hRoute_endsAt
  · apply hRoute_disjoint
    · intro hc
      apply hne (h1 e he e' he' _)
      rw [(eq_of_mem_hA (hM e he).1).1, (eq_of_mem_hA (hM e' he').1).1, hc]
    · intro hd
      apply hne (h2 e he e' he' _)
      rw [(eq_of_mem_hB (hM e he).2).1, (eq_of_mem_hB (hM e' he').2).1, hd]

/-- `A(S_g)` restricted to the first `w` labels is well-linked to `B(S_h)` restricted to them in
`D_{g,h}`. -/
theorem part_wellLinked {w g h : ℕ} (hwN : w ≤ N) (hgh : g ≤ h) (hhn : h < n) :
    WellLinkedTo ((hData N n).part g h) (hA w g) (hB w h) := by
  intro X hX Y hY hXY
  let e := Finset.equivOfCardEq hXY
  let M : Finset (SV × SV) := X.attach.image (fun x => (x.1, (e x).1))
  have hM : ∀ p ∈ M, p.1 ∈ X ∧ p.2 ∈ Y ∧ ∃ x : ↥X, p = (x.1, (e x).1) := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨x.2, (e x).2, x, rfl⟩
  have hinj1 : ∀ p ∈ M, ∀ p' ∈ M, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    obtain ⟨-, -, x, rfl⟩ := hM p hp
    obtain ⟨-, -, x', rfl⟩ := hM p' hp'
    have : x = x' := Subtype.ext h
    subst this; rfl
  have hinj2 : ∀ p ∈ M, ∀ p' ∈ M, p.2 = p'.2 → p = p' := by
    intro p hp p' hp' h
    obtain ⟨-, -, x, rfl⟩ := hM p hp
    obtain ⟨-, -, x', rfl⟩ := hM p' hp'
    have : x = x' := e.injective (Subtype.ext h)
    subst this; rfl
  obtain ⟨hpath, hdisj⟩ := part_realize (n := n) hwN hgh hhn (M := M)
    (fun p hp => ⟨hX (hM p hp).1, hY (hM p hp).2.1⟩) hinj1 hinj2
  let P : SV × SV → List SV := fun p => hRoute g h p.1.2.2 p.2.2.2
  have hPinj : Set.InjOn P (M : Set (SV × SV)) := by
    intro p hp p' hp' hpp
    by_contra hne
    have hd := hdisj p hp p' hp' hne
    change Disjoint (P p).toFinset (P p').toFinset at hd
    rw [hpp, Finset.disjoint_self_iff_empty] at hd
    have hne' : P p' ≠ [] := (hpath p' hp').1.1.1
    exact hne' (List.toFinset_eq_empty_iff _ |>.1 hd)
  refine ⟨M.image P, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hQ
    exact (hpath p hp).1
  · intro Q hQ Q' hQ' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact hdisj p hp p' hp' (fun h => hne (by rw [h]))
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨p.1, (hM p hp).1, (hpath p hp).2.1⟩, ⟨p.2, (hM p hp).2.1, (hpath p hp).2.2⟩⟩
  · rw [Finset.card_image_of_injOn hPinj, Finset.card_image_of_injective]
    · simp
    · intro x x' h
      exact Subtype.ext (Prod.mk.inj h).1

theorem hA_subset {w N i : ℕ} (hwN : w ≤ N) : hA w i ⊆ hA N i := by
  rintro ⟨a, t, c⟩ h
  rw [mem_hA] at h ⊢; omega

theorem hB_subset {w N i : ℕ} (hwN : w ≤ N) : hB w i ⊆ hB N i := by
  rintro ⟨a, t, c⟩ h
  rw [mem_hB] at h ⊢; omega

theorem hA_sub_part {w g h : ℕ} (hwN : w ≤ N) (hgh : g ≤ h) : hA w g ⊆ ((hData N n).part g h).verts := by
  rintro ⟨a, t, c⟩ hv
  rw [mem_hA] at hv
  exact part_verts_of_cluster (i := g) ⟨le_refl _, hgh⟩ (mem_hS_verts.2 (by omega))

theorem hB_sub_part {w g h : ℕ} (hwN : w ≤ N) (hgh : g ≤ h) : hB w h ⊆ ((hData N n).part g h).verts := by
  rintro ⟨a, t, c⟩ hv
  rw [mem_hB] at hv
  exact part_verts_of_cluster (i := h) ⟨hgh, le_refl _⟩ (mem_hS_verts.2 (by omega))

/-- Buffer sets in every interval of clusters. -/
theorem part_hasBufferSets {w g h p : ℕ} (hwN : w ≤ N) (hgh : g ≤ h) (hhn : h < n) :
    HasBufferSets (hData N n) g h w p := by
  have hoA := (hSetting_cluster (N := w) (isInvol_sId w) g).1
  have hoB := (hSetting_cluster (N := w) (isInvol_sId w) h).2.1
  refine ⟨hA w g, hB w h, hA_subset hwN, hB_subset hwN, card_hA w g, card_hB w h,
    ⟨_, _, hoA, hoB, ⟨⟨hoA.1, hoB.1, ?_, ?_, ?_⟩, ?_⟩⟩, part_wellLinked hwN hgh hhn⟩
  · rw [hoA.2, hoB.2, Finset.disjoint_left]
    rintro ⟨a, t, c⟩ h1 h2
    rw [mem_hA] at h1
    rw [mem_hB] at h2
    omega
  · rw [hoA.2]; exact hA_sub_part hwN hgh
  · rw [hoB.2]; exact hB_sub_part hwN hgh
  · intro M hM _ _
    have hM' : ∀ e ∈ M, e.1 ∈ hA w g ∧ e.2 ∈ hB w h := by
      intro e he
      rw [← hoA.2, ← hoB.2, List.mem_toFinset, List.mem_toFinset]
      exact hM.1 e he
    obtain ⟨hpath, hdisj⟩ := part_realize (n := n) hwN hgh hhn hM' hM.2.1 hM.2.2
    exact ⟨fun e => hRoute g h e.1.2.2 e.2.2.2, hpath, hdisj⟩

/-! ### Active blocks: references and a diagonal clean column -/

/-- The reference with label `x` from `a_{g,x}` to `b_{h,x}`. -/
def rU (g h x : ℕ) : List SV := (List.range (2 * (h - g) + 2)).map (fun k => (g + k / 2, k % 2, x))

theorem hRoute_self {g h x : ℕ} (hgh : g ≤ h) : hRoute g h x x = rU g h x := by
  unfold hRoute rU
  congr 1
  funext k
  split_ifs with hk
  · simp only [Prod.mk.injEq, and_true]; omega
  · rfl

/-- The diagonal column `b_{o,1} a_{o+1,1} b_{o+1,2} ⋯ b_{o+K-1,K} a_{o+K,K}`. -/
def dcol (K o : ℕ) : List SV :=
  (List.range (2 * K)).map (fun k => (o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1))

theorem mem_rU {g h x a t c : ℕ} (hgh : g ≤ h) :
    (a, t, c) ∈ rU g h x ↔ c = x ∧ g ≤ a ∧ a ≤ h ∧ t ≤ 1 := by
  simp only [rU, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨2 * (a - g) + t, by omega, by omega, by omega, h1.symm⟩

theorem mem_dcol {K o a t c : ℕ} :
    (a, t, c) ∈ dcol K o ↔ 1 ≤ c ∧ c ≤ K ∧ ((t = 1 ∧ a + 1 = o + c) ∨ (t = 0 ∧ a = o + c)) := by
  simp only [dcol, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, h1, h2, h3⟩; omega
  · rintro ⟨h1, h2, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
    · exact ⟨2 * (c - 1), by omega, by omega, by omega, by omega⟩
    · exact ⟨2 * c - 1, by omega, by omega, by omega, by omega⟩

theorem rU_arcs {g h x : ℕ} {e : SV × SV} :
    e ∈ (listGraph (rU g h x)).arcs ↔
      ∃ k, k + 1 < 2 * (h - g) + 2 ∧ e = ((g + k / 2, k % 2, x), (g + (k + 1) / 2, (k + 1) % 2, x)) :=
  mem_listGraph_map_range_arcs (f := fun k => (g + k / 2, k % 2, x))
    (fun k => by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ _; omega)

theorem dcol_arcs {K o : ℕ} {e : SV × SV} :
    e ∈ (listGraph (dcol K o)).arcs ↔
      ∃ k, k + 1 < 2 * K ∧ e = ((o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1),
        (o + (k + 1 + 1) / 2, (k + 1 + 1) % 2, (k + 1) / 2 + 1)) :=
  mem_listGraph_map_range_arcs (f := fun k => (o + (k + 1) / 2, (k + 1) % 2, k / 2 + 1))
    (fun k => by simp only [ne_eq, Prod.mk.injEq, not_and]; intro _ _; omega)

theorem dcol_nodup (K o : ℕ) : (dcol K o).Nodup :=
  nodup_map_range (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; omega)

theorem a_inter {g h K x : ℕ} (hgK : g + K ≤ h) (hx : 1 ≤ x ∧ x ≤ K) :
    (listGraph (rU g h x)).inter (listGraph (dcol K g)) =
      listGraph [(g + x - 1, 1, x), (g + x, 0, x)] := by
  apply Paper.Lib.Digraph.ext'
  · ext ⟨a, t, c⟩
    show (a, t, c) ∈ (rU g h x).toFinset ∩ (dcol K g).toFinset ↔
      (a, t, c) ∈ [(g + x - 1, 1, x), (g + x, 0, x)].toFinset
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset, mem_rU (by omega),
      mem_dcol]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  · rw [listGraph_pair_arcs (by simp)]
    ext e
    rw [Finset.mem_singleton]
    refine Finset.mem_inter.trans ?_
    rw [rU_arcs, dcol_arcs]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, ⟨m, hm, h⟩⟩
      simp only [Prod.mk.injEq, and_true] at h ⊢
      omega
    · rintro rfl
      refine ⟨⟨2 * (x - 1) + 1, by omega, ?_⟩, ⟨2 * (x - 1), by omega, ?_⟩⟩ <;>
        simp only [Prod.mk.injEq, and_true] <;> omega

theorem dcol_isPath {K g h : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) (hgK : g + K ≤ h) (hhn : h < n) :
    IsPath ((hData N n).part g h) (dcol K g) := by
  refine ⟨isWalk_map_range (by omega) (fun k hk => ?_) (fun k hk => ?_), dcol_nodup K g⟩
  · exact part_verts_of_cluster (i := g + (k + 1) / 2) ⟨by omega, by omega⟩
      (mem_hS_verts.2 ⟨rfl, by omega, by omega, by omega⟩)
  · obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · have e1 : (2 * j + 1) / 2 = j := by omega
      have e2 : (2 * j + 1) % 2 = 1 := by omega
      have e3 : 2 * j / 2 = j := by omega
      have e4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e5 : (2 * j + 1 + 1) % 2 = 0 := by omega
      simp only [e1, e2, e3, e4, e5]
      have := part_arcs_of_join (N := N) (n := n) (g := g) (h := h) (i := g + j) (c := j + 1)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      rwa [hNext_of_lt (by omega), show g + j + 1 = g + (j + 1) by ring] at this
    · have e1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have e2 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have e3 : (2 * j + 1) / 2 = j := by omega
      have e4 : (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
      have e5 : (2 * j + 1 + 1 + 1) % 2 = 1 := by omega
      simp only [e1, e2, e3, e4, e5]
      exact part_arcs_of_cluster (i := g + (j + 1)) ⟨by omega, by omega⟩ (mem_hS_arcs.2 (by omega))

/-- Active-block data in every interval of more than `w` clusters. -/
theorem part_active {w g h : ℕ} (hw : 1 ≤ w) (hwN : w ≤ N) (hgw : g + w ≤ h) (hhn : h < n) :
    ∃ (As Bs : Finset SV) (Lk : Finset (List SV)) (T : List SV),
      As ⊆ (hData N n).A g ∧ Bs ⊆ (hData N n).B h ∧ As.card = w ∧ Bs.card = w ∧
      IsXYLinkage ((hData N n).part g h) As Bs Lk ∧ Lk.card = w ∧
      IsCleanColumn ((hData N n).part g h) Lk T ∧ WellLinkedTo ((hData N n).part g h) As Bs := by
  have hgh : g ≤ h := by omega
  have hLk : IsLinkage ((hData N n).part g h) ((Finset.Icc 1 w).image (fun c => rU g h c)) := by
    refine ⟨?_, ?_⟩
    · intro Q hQ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      have hc' := Finset.mem_Icc.1 hc
      rw [← hRoute_self hgh]
      exact hRoute_isPath hgh hhn ⟨hc'.1, by omega⟩ ⟨hc'.1, by omega⟩
    · intro Q hQ Q' hQ' hne
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      rw [← hRoute_self hgh, ← hRoute_self hgh]
      exact hRoute_disjoint hcc hcc
  refine ⟨hA w g, hB w h, (Finset.Icc 1 w).image (fun c => rU g h c), dcol w g, hA_subset hwN,
    hB_subset hwN, card_hA w g, card_hB w h, ⟨hLk, ?_⟩, ?_, ⟨hLk, ?_, dcol_isPath hw hwN hgw hhn, ?_⟩,
    part_wellLinked hwN hgh hhn⟩
  · intro Q hQ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    have hc' := Finset.mem_Icc.1 hc
    rw [← hRoute_self hgh]
    refine ⟨⟨(g, 0, c), mem_hA.2 ⟨rfl, rfl, hc'⟩, hRoute_startsAt⟩,
      ⟨(h, 1, c), mem_hB.2 ⟨rfl, rfl, hc'⟩, hRoute_endsAt⟩⟩
  · rw [Finset.card_image_of_injective _ (fun c c' hcc => by
      have := congrArg List.head? hcc
      simp only [rU] at this
      rw [show 2 * (h - g) + 2 = (2 * (h - g) + 1) + 1 by ring, List.range_succ_eq_map] at this
      simpa using this)]
    simp
  · exact ⟨rU g h 1, Finset.mem_image_of_mem _ (Finset.mem_Icc.2 ⟨le_refl _, hw⟩)⟩
  · intro U hU
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hU
    rw [a_inter hgw (Finset.mem_Icc.1 hc)]
    exact isPathDigraph_listGraph (by simp) (by simp)

/-! ### The blocks of `lem:anchored-grid` for `K = 2` -/

theorem assemblyW_two : assemblyW 2 = 10 := by norm_num [assemblyW]
theorem assemblyQ_two : assemblyQ 2 = 4 := by norm_num [assemblyQ]
theorem anchorLA_two : anchorLA 2 = 6561 := by norm_num [anchorLA, assemblyW]
theorem anchorW_two_ge : 10 ≤ anchorW 2 := by norm_num [anchorW, anchorN, bufferN, assemblyW]
theorem anchorLB_two_pos : 1 ≤ anchorLB 2 := by
  have h1 : 1 ≤ anchorQ 2 := by
    unfold anchorQ bufferQ; omega
  have h2 : 1 ≤ (anchorN 2 - 1) ^ 4 + 1 := by omega
  have h3 : 2 * 1 * 1 ≤ 2 * anchorQ 2 * ((anchorN 2 - 1) ^ 4 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
  unfold anchorLB
  omega

theorem anchorC_two : anchorC 2 = 5 * anchorLB 2 + 4 * anchorLA 2 + 8 := by
  unfold anchorC; rw [assemblyQ_two]

theorem agStart_vals (a b : ℕ) :
    agStart a b 1 = 0 ∧ agStart a b 2 = b + 1 ∧ agStart a b 3 = b + a + 2 ∧
    agStart a b 4 = 2 * b + a + 3 ∧ agStart a b 5 = 2 * b + 2 * a + 4 ∧
    agStart a b 6 = 3 * b + 2 * a + 5 ∧ agStart a b 7 = 3 * b + 3 * a + 6 ∧
    agStart a b 8 = 4 * b + 3 * a + 7 ∧ agStart a b 9 = 4 * b + 4 * a + 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [agStart, agSize, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ] <;> ring

end S3bAsm

open S3bAsm

/-- `lem_anchored_grid.step_join_and_assemble`: `K = 2`, the complete bipartite path `S_0, …, S_{C(2)}` of
width `W(2)`; every buffer block has buffer sets and every active block has `w_2 = 10` references with a
clean column. -/
theorem lem_anchored_grid_step_join_and_assemble_hyps :
    ∃ K : ℕ, 2 ≤ K ∧ ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (P : WLData V) (ℓ : ℕ),
      IsWLPath D P (anchorW K) 0 ℓ ∧ anchorC K ≤ ℓ + 1 ∧
      (∀ ν ∈ Finset.Icc 1 (2 * assemblyQ K + 1), ν % 2 = 1 →
        HasBufferSets P (agStart (anchorLA K) (anchorLB K) ν)
          (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν) (assemblyW K) K) ∧
      (∀ ν ∈ Finset.Icc 1 (2 * assemblyQ K + 1), ν % 2 = 0 →
        ∃ (As Bs : Finset V) (Lk : Finset (List V)) (T : List V),
          As ⊆ P.A (agStart (anchorLA K) (anchorLB K) ν) ∧
          Bs ⊆ P.B (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν) ∧
          As.card = assemblyW K ∧ Bs.card = assemblyW K ∧
          IsXYLinkage (P.part (agStart (anchorLA K) (anchorLB K) ν)
            (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν)) As Bs Lk ∧
          Lk.card = assemblyW K ∧
          IsCleanColumn (P.part (agStart (anchorLA K) (anchorLB K) ν)
            (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν)) Lk T ∧
          WellLinkedTo (P.part (agStart (anchorLA K) (anchorLB K) ν)
            (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν)) As Bs) := by
  have hLA := anchorLA_two
  have hLB := anchorLB_two_pos
  have hC := anchorC_two
  have hS := agStart_vals (anchorLA 2) (anchorLB 2)
  refine ⟨2, le_refl _, SV, inferInstance, hD (anchorW 2) (anchorC 2 + 1), hData (anchorW 2) (anchorC 2 + 1),
    anchorC 2, hData_isWLPath (one_le_anchorW 2) (Nat.zero_le _) (by omega), by omega, ?_, ?_⟩
  · intro ν hν hodd
    rw [assemblyQ_two] at hν ⊢
    rw [assemblyW_two]
    have hν' : ν = 1 ∨ ν = 3 ∨ ν = 5 ∨ ν = 7 ∨ ν = 9 := by
      have := Finset.mem_Icc.1 hν; omega
    apply part_hasBufferSets (by have := anchorW_two_ge; omega)
    · rcases hν' with rfl | rfl | rfl | rfl | rfl <;> simp only [agEnd, agSize] <;> norm_num <;> omega
    · rcases hν' with rfl | rfl | rfl | rfl | rfl <;> simp only [agEnd, agSize] <;> norm_num <;> omega
  · intro ν hν heven
    rw [assemblyQ_two] at hν ⊢
    rw [assemblyW_two]
    have hν' : ν = 2 ∨ ν = 4 ∨ ν = 6 ∨ ν = 8 := by
      have := Finset.mem_Icc.1 hν; omega
    apply part_active (by norm_num) (by have := anchorW_two_ge; omega)
    · rcases hν' with rfl | rfl | rfl | rfl <;> simp only [agEnd, agSize] <;> norm_num <;> omega
    · rcases hν' with rfl | rfl | rfl | rfl <;> simp only [agEnd, agSize] <;> norm_num <;> omega

end Paper.Checks
