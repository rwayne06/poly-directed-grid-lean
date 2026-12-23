import Paper.Checks.Stage2bSetting

/-!
# A dense instance of the setting of Section 12 (the dense case of `clm:stage2-step1`)

The instance of `Paper.Checks.Stage2bSetting` (`w = 1`, `ℓ = 2`) has rows that meet no forward path, so
the hypotheses of the dense case of the proof of `clm:stage2-step1` (lines 7931-7938:
`clm_stage2_step1.step_dense_choose`, `.step_dense_hyp`, `.step_dense_apply`) fail there. This file builds
a second instance with the same base path, forward paths, layout, cuts and slices, in which every row is
dense: each row wanders, inside one cluster of its own in the middle stretch `T₁`, through the vertices of
the slots `0, …, d-1` of the forward paths, `d = δ|𝓥| = w₂'/442368`. Wandering inside a cluster uses arcs
of `D₀` (the clusters are complete digraphs), so the rows are still `D₀`-minimal; they are `𝓕`-minimal by
a cut argument for the arcs inside the cluster and by the index argument for the other arcs. All windows
and all rows are good, every forward path is retained, and every good row meets at least `δ|𝓥|` paths of
`𝓥` in the slab. The witnesses of the three dense steps are at the end of the file.
-/

namespace Paper.Checks.S2bD

open Paper.Defs Paper.Lib Paper.Checks.S2b

/-! ## Parameters -/

/-- `d = δ|𝓥| = w₂'/442368` (with `δ = 1/442368` and `|𝓥| = w₂'`). -/
irreducible_def dN : ℕ := 2 ^ 197 * 3 ^ 38

theorem hN_eq_dN : hN = 442368 * dN := by rw [hN_def, dN_def]; norm_num

theorem dN_pos : 1 ≤ dN := by rw [dN_def]; norm_num

theorem dN_lt_hN : dN < hN := by have := dN_pos; rw [hN_eq_dN]; omega

theorem rN_le_perN : rN ≤ perN := by
  have h1 := perN_eq; have h2 : bN = 4 * rN + 4 * 9437184 := bN_def; omegaN

/-- `omega` after replacing the large constants (including `dN`) by variables. -/
macro "omegaD" : tactic => `(tactic| (
  generalize dN = _D at *
  generalize perN = _P at *
  generalize bN = _B at *
  generalize sN = _S at *
  generalize LpN = _L at *
  generalize rN = _R at *
  generalize hN = _H at *
  generalize WN = _W at *
  omega))

/-- The cluster in which the row of slot `j` wanders: `perN + 2 + (j - w₂')`, in the first window of
`T₁` (for the slots `j ∈ [w₂', w₂' + r₂)`). -/
def cw (j : ℕ) : ℕ := perN + 2 + (j - hN)

theorem cw_bounds {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) :
    perN + 1 < cw j ∧ cw j < 769 * perN + 1 ∧ cw j ≤ 2 * perN + 2 := by
  have hW : WN = hN + rN := WN_def
  have := rN_le_perN; have := perN_ge
  unfold cw
  exact ⟨by omega, by omegaD, by omegaD⟩

theorem cw_inj {j j' : ℕ} (h1 : hN ≤ j) (h1' : hN ≤ j') (h : cw j = cw j') : j = j' := by
  unfold cw at h; omega

/-! ## The dense rows -/

/-- The indices of the first six bands of `W^∘` (visited first by every row). -/
def idxHi : List ℕ :=
  [769 * perN + 16, 769 * perN + 13, 769 * perN + 10, 769 * perN + 7, 769 * perN + 4, 769 * perN + 1]

/-- The indices visited after the wandering: one cluster of `T₁`, the first six bands of `W₀`, and `0`. -/
def idxLo : List ℕ := [perN + 1, 16, 13, 10, 7, 4, 1, 0]

theorem idxHi_pairwise : idxHi.Pairwise (· > ·) := by
  rw [← List.isChain_iff_pairwise]
  simp only [idxHi, List.isChain_cons_cons, List.isChain_singleton, and_true, gt_iff_lt]
  omega

theorem idxLo_pairwise : idxLo.Pairwise (· > ·) := by
  have := perN_ge
  rw [← List.isChain_iff_pairwise]
  simp only [idxLo, List.isChain_cons_cons, List.isChain_singleton, and_true, gt_iff_lt]
  omega

/-- The wandering of the row of slot `j`: the vertices `(cw j, s, A)` for `s < d`. -/
def wander (j : ℕ) : List V3 := (List.range dN).map (fun s => (cw j, s, false))

/-- The dense row of slot `j`. -/
def rowD (j : ℕ) : List V3 :=
  (LpN, j, true) :: (idxHi.map (fun c => (c, j, false)) ++ (wander j ++ idxLo.map (fun c => (c, j, false))))

theorem mem_idxHi {c : ℕ} (h : c ∈ idxHi) : 769 * perN + 1 ≤ c ∧ c ≤ 769 * perN + 16 := by
  simp only [idxHi, List.mem_cons, List.not_mem_nil, or_false] at h; omega

theorem mem_idxLo {c : ℕ} (h : c ∈ idxLo) : c ≤ perN + 1 := by
  simp only [idxLo, List.mem_cons, List.not_mem_nil, or_false] at h; have := perN_ge; omega

theorem mem_wander {j : ℕ} {v : V3} : v ∈ wander j ↔ v.1 = cw j ∧ v.2.1 < dN ∧ v.2.2 = false := by
  obtain ⟨a, b, c⟩ := v
  simp only [wander, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨s, hs, rfl, rfl, rfl⟩; exact ⟨rfl, hs, rfl⟩
  · rintro ⟨rfl, hb, rfl⟩; exact ⟨b, hb, rfl, rfl, rfl⟩

theorem mem_rowD {j : ℕ} {v : V3} :
    v ∈ rowD j ↔ v = (LpN, j, true) ∨ (∃ c ∈ idxHi, v = (c, j, false)) ∨ v ∈ wander j ∨
      ∃ c ∈ idxLo, v = (c, j, false) := by
  simp only [rowD, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩ | h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))
  · rintro (h | ⟨c, hc, rfl⟩ | h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨c, hc, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))

theorem LpN_big : 769 * perN + 16 < LpN := LpN_gt

/-- Bounds on the vertices of a dense row. -/
theorem rowD_bounds {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) {v : V3} (hv : v ∈ rowD j) :
    v.1 ≤ LpN ∧ v.2.1 < WN ∧ (v.2.1 = j ∨ (v.1 = cw j ∧ v.2.1 < dN)) := by
  have hc := cw_bounds h1 h2; have hL := LpN_big; have hd := dN_lt_hN
  have hW : WN = hN + rN := WN_def
  rcases mem_rowD.1 hv with rfl | ⟨c, hc', rfl⟩ | hw | ⟨c, hc', rfl⟩
  · exact ⟨le_rfl, h2, Or.inl rfl⟩
  · have := mem_idxHi hc'; exact ⟨by simp only; omega, h2, Or.inl rfl⟩
  · obtain ⟨e1, e2, -⟩ := mem_wander.1 hw
    refine ⟨by omega, by omegaD, Or.inr ⟨e1, e2⟩⟩
  · have := mem_idxLo hc'; exact ⟨by simp only; omegaD, h2, Or.inl rfl⟩

/-- The index does not increase along a dense row. -/
theorem rowD_noninc {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) :
    (rowD j).Pairwise (fun u v => v.1 ≤ u.1) := by
  have hc := cw_bounds h1 h2; have hL := LpN_big
  unfold rowD
  rw [List.pairwise_cons, List.pairwise_append, List.pairwise_append]
  refine ⟨fun x hx => (rowD_bounds h1 h2 (List.mem_cons_of_mem _ hx)).1, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact idxHi_pairwise.imp (fun h => le_of_lt h)
  · refine ⟨?_, ?_, ?_⟩
    · rw [wander, List.pairwise_map]
      exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_lt_range)
    · rw [List.pairwise_map]
      exact idxLo_pairwise.imp (fun h => le_of_lt h)
    · intro a ha b hb
      rw [mem_wander] at ha
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hb
      have := mem_idxLo hc'; rw [ha.1]; simp only; omega
  · intro a ha b hb
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha
    have := mem_idxHi hc'
    rcases List.mem_append.1 hb with hb | hb
    · rw [mem_wander] at hb; rw [hb.1]; simp only; omega
    · obtain ⟨c', hc'', rfl⟩ := List.mem_map.1 hb
      have := mem_idxLo hc''; simp only; omega

/-- A dense row has no repeated vertex. -/
theorem rowD_nodup {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) : (rowD j).Nodup := by
  have hc := cw_bounds h1 h2; have hL := LpN_big
  unfold rowD
  rw [List.nodup_cons, List.nodup_append, List.nodup_append]
  refine ⟨fun h => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have := (rowD_bounds h1 h2 (List.mem_cons_of_mem (LpN, j, true) h))
    simp only [List.mem_append, List.mem_map] at h
    rcases h with ⟨c, hc', he⟩ | h | ⟨c, hc', he⟩
    · simp only [Prod.mk.injEq] at he; simp at he
    · rw [mem_wander] at h; simp at h
    · simp only [Prod.mk.injEq] at he; simp at he
  · exact List.Nodup.map (fun a b h => by simpa using h) (idxHi_pairwise.imp (fun h => ne_of_gt h))
  · exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range
  · exact List.Nodup.map (fun a b h => by simpa using h) (idxLo_pairwise.imp (fun h => ne_of_gt h))
  · intro a ha b hb hab
    subst hab
    rw [mem_wander] at ha
    obtain ⟨c, hc', he⟩ := List.mem_map.1 hb
    have := mem_idxLo hc'; rw [← he] at ha; simp only at ha; omega
  · intro a ha b hb hab
    subst hab
    obtain ⟨c, hc', he⟩ := List.mem_map.1 ha
    have := mem_idxHi hc'
    rcases List.mem_append.1 hb with hb | hb
    · rw [mem_wander, ← he] at hb; simp only at hb; omega
    · obtain ⟨c', hc'', he'⟩ := List.mem_map.1 hb
      have := mem_idxLo hc''; rw [← he] at he'; simp only [Prod.mk.injEq] at he'; omega

theorem rowD_head (j : ℕ) : StartsAt (rowD j) (LpN, j, true) := rfl

theorem rowD_last (j : ℕ) : EndsAt (rowD j) (0, j, false) := by
  unfold rowD EndsAt
  rw [List.getLast?_cons, List.getLast?_append, List.getLast?_append]
  simp [idxLo]

theorem rowD_injective : Function.Injective rowD := by
  intro j j' h; simp only [rowD, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2.1

/-- The dense rows: one for each slot `j ∈ [w₂', w₂' + r₂)`. -/
def R0D : Finset (List V3) := (Finset.Ico hN WN).image rowD

theorem card_R0D : R0D.card = rN := by
  rw [R0D, Finset.card_image_of_injective _ rowD_injective, Nat.card_Ico, WN_def]; omega

theorem mem_R0D {Q : List V3} : Q ∈ R0D ↔ ∃ j, hN ≤ j ∧ j < WN ∧ rowD j = Q := by
  simp [R0D, and_assoc]

theorem rowD_mem_D0N {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) {v : V3} (hv : v ∈ rowD j) :
    v ∈ D0N.verts := by
  rw [mem_D0N_verts]; have := rowD_bounds h1 h2 hv; exact ⟨this.1, this.2.1⟩

theorem R0D_disjoint : (R0D : Set (List V3)).Pairwise
    (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) := by
  intro Q hQ Q' hQ' hne
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_R0D.1 hQ
  obtain ⟨j', hj1', hj2', rfl⟩ := mem_R0D.1 hQ'
  have hjj : j ≠ j' := fun h => hne (h ▸ rfl)
  rw [Finset.disjoint_left]; intro v hv hv'
  rw [List.mem_toFinset] at hv hv'
  have hd := dN_lt_hN
  rcases (rowD_bounds hj1 hj2 hv).2.2 with h | ⟨h, h'⟩ <;>
    rcases (rowD_bounds hj1' hj2' hv').2.2 with g | ⟨g, g'⟩
  · exact hjj (h.symm.trans g)
  · omega
  · omega
  · exact hjj (cw_inj hj1 hj1' (h.symm.trans g))

theorem isLinkage_R0D : IsLinkage (linkGraph R0D) R0D := by
  refine ⟨fun Q hQ => ?_, R0D_disjoint⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_R0D.1 hQ
  exact isPath_linkGraph_self hQ (by simp [rowD]) (rowD_nodup hj1 hj2)

theorem starts_R0D {x : V3} (hx : x ∈ starts R0D) : x.1 = LpN := by
  obtain ⟨Q, hQ, hx⟩ := mem_starts.1 hx
  obtain ⟨j, -, -, rfl⟩ := mem_R0D.1 hQ
  rw [StartsAt.unique hx (rowD_head j)]

theorem ends_R0D {y : V3} (hy : y ∈ ends R0D) : y.1 = 0 := by
  obtain ⟨Q, hQ, hy⟩ := mem_ends.1 hy
  obtain ⟨j, -, -, rfl⟩ := mem_R0D.1 hQ
  rw [EndsAt.unique hy (rowD_last j)]

/-! ## The order along a dense row, and the minimality of the rows -/

/-- Along a dense row, the index decreases, or stays equal while the slot increases. -/
def Ord2 (u v : V3) : Prop := v.1 < u.1 ∨ (v.1 = u.1 ∧ u.2.1 < v.2.1)

theorem rowD_ord2 {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) : (rowD j).Pairwise Ord2 := by
  have hc := cw_bounds h1 h2; have hL := LpN_big
  unfold rowD
  rw [List.pairwise_cons, List.pairwise_append, List.pairwise_append]
  refine ⟨fun x hx => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · left
    have hx' := rowD_bounds h1 h2 (List.mem_cons_of_mem (LpN, j, true) hx)
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨c, hc', rfl⟩ | hx | ⟨c, hc', rfl⟩
    · have := mem_idxHi hc'; simp only; omega
    · rw [mem_wander] at hx; rw [hx.1]; omega
    · have := mem_idxLo hc'; simp only; omega
  · rw [List.pairwise_map]; exact idxHi_pairwise.imp (fun h => Or.inl h)
  · rw [wander, List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => Or.inr ⟨rfl, h⟩)
  · rw [List.pairwise_map]; exact idxLo_pairwise.imp (fun h => Or.inl h)
  · intro a ha b hb
    rw [mem_wander] at ha
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hb
    have := mem_idxLo hc'; left; rw [ha.1]; simp only; omega
  · intro a ha b hb
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 ha
    have := mem_idxHi hc'
    left
    rcases List.mem_append.1 hb with hb | hb
    · rw [mem_wander] at hb; rw [hb.1]; simp only; omega
    · obtain ⟨c', hc'', rfl⟩ := List.mem_map.1 hb
      have := mem_idxLo hc''; simp only; omega

theorem Ord2.of_arc {l : List V3} (h : l.Pairwise Ord2) {e : V3 × V3} (he : e ∈ listArcs l) :
    Ord2 e.1 e.2 := by
  have h' : List.Pairwise Ord2 [e.1, e.2] := List.Pairwise.sublist (mem_listArcs.1 he).sublist h
  exact (List.pairwise_pair (R := Ord2)).1 h'

/-- A list that starts in `P` and ends outside it has an arc leaving `P`. -/
theorem exists_leave (P : V3 → Prop) : ∀ (l : List V3) (x y : V3), l.head? = some x →
    l.getLast? = some y → P x → ¬ P y → ∃ e ∈ listArcs l, P e.1 ∧ ¬ P e.2
  | [], _, _, h, _, _, _ => by simp at h
  | [a], x, y, hx, hy, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    subst hx; subst hy; exact absurd h1 h2
  | a :: b :: t, x, y, hx, hy, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    by_cases hb : P b
    · obtain ⟨e, he, he1, he2⟩ := exists_leave P (b :: t) b y rfl
        (by rw [List.getLast?_cons_cons] at hy; exact hy) hb h2
      exact ⟨e, by rw [S2b.listArcs_cons_cons]; exact List.mem_cons_of_mem _ he, he1, he2⟩
    · exact ⟨(a, b), by rw [S2b.listArcs_cons_cons]; exact List.mem_cons_self, h1, hb⟩

/-- Along a list on which `P` is closed under going back, at most one arc leaves `P`. -/
theorem leave_unique (P : V3 → Prop) : ∀ (l : List V3), l.Pairwise (fun u v => P v → P u) →
    ∀ e ∈ listArcs l, ∀ e' ∈ listArcs l, P e.1 → ¬ P e.2 → P e'.1 → ¬ P e'.2 → e = e'
  | [], _, e, he, _, _, _, _, _, _ => by simp [listArcs] at he
  | [a], _, e, he, _, _, _, _, _, _ => by simp [listArcs] at he
  | a :: b :: t, hl, e, he, e', he', h1, h2, h3, h4 => by
    rw [S2b.listArcs_cons_cons] at he he'
    have hbt : (b :: t).Pairwise (fun u v => P v → P u) := (List.pairwise_cons.1 hl).2
    have back : ∀ x ∈ b :: t, P x → P b := by
      intro x hx hPx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hPx
      · exact List.rel_of_pairwise_cons hbt hx hPx
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · rfl
    · exact absurd (back _ (fst_mem_of_mem_listArcs he') h3) h2
    · exact absurd (back _ (fst_mem_of_mem_listArcs he) h1) h4
    · exact leave_unique P (b :: t) hbt e he e' he' h1 h2 h3 h4

/-- The number of paths of a linkage from `st(𝓡)` to `en(𝓡)` is less than `|𝓡|` if every arc that
leaves a set `P` containing the starts and no end is the only arc leaving `P` on a path of `𝓡 ∖ {Q₀}`. -/
theorem card_lt_of_cut {H : Digraph V3} {R L : Finset (List V3)} (P : V3 → Prop) (Q0 : List V3)
    (hQ0 : Q0 ∈ R) (hL : IsXYLinkage H (starts R) (ends R) L)
    (hst : ∀ x ∈ starts R, P x) (hen : ∀ y ∈ ends R, ¬ P y)
    (hleave : ∀ f ∈ H.arcs, P f.1 → ¬ P f.2 → ∃ Q ∈ R, Q ≠ Q0 ∧ f ∈ listArcs Q ∧
      ∀ f' ∈ listArcs Q, P f'.1 → ¬ P f'.2 → f' = f) :
    L.card < R.card := by
  have hcross : ∀ Q' ∈ L, ∃ Q ∈ R, Q ≠ Q0 ∧ ∃ f ∈ listArcs Q, f ∈ listArcs Q' ∧ P f.1 ∧ ¬ P f.2 ∧
      ∀ f' ∈ listArcs Q, P f'.1 → ¬ P f'.2 → f' = f := by
    intro Q' hQ'
    obtain ⟨⟨x, hx, hsx⟩, ⟨y, hy, hey⟩⟩ := hL.2 Q' hQ'
    obtain ⟨f, hf, hf1, hf2⟩ := exists_leave P Q' x y hsx hey (hst x hx) (hen y hy)
    obtain ⟨Q, hQ, hne, hfQ, huniq⟩ := hleave f (IsPath.mem_arcs (hL.1.1 Q' hQ') hf) hf1 hf2
    exact ⟨Q, hQ, hne, f, hfQ, hf, hf1, hf2, huniq⟩
  choose! φ hφR hφne f hfQ hfQ' hf1 hf2 huniq using hcross
  have hmaps : Set.MapsTo φ (L : Set (List V3)) (R.erase Q0 : Set (List V3)) :=
    fun Q' hQ' => Finset.mem_erase.2 ⟨hφne Q' hQ', hφR Q' hQ'⟩
  have hinj : Set.InjOn φ (L : Set (List V3)) := by
    intro Q₁ h₁ Q₂ h₂ h
    have hf12 : f Q₁ = f Q₂ := huniq Q₂ h₂ (f Q₁) (h ▸ hfQ Q₁ h₁) (hf1 Q₁ h₁) (hf2 Q₁ h₁)
    exact IsLinkage.eq_of_mem hL.1 h₁ h₂ (fst_mem_of_mem_listArcs (hfQ' Q₁ h₁))
      (hf12 ▸ fst_mem_of_mem_listArcs (hfQ' Q₂ h₂))
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_erase_of_mem hQ0] at hle
  have : 0 < R.card := Finset.card_pos.2 ⟨Q0, hQ0⟩
  omega

/-- On a dense row, two vertices with the same index outside the wandering cluster are equal. -/
theorem rowD_index_inj {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) {u v : V3} (hu : u ∈ rowD j)
    (hv : v ∈ rowD j) (huv : u.1 = v.1) (hc : u.1 ≠ cw j) : u = v := by
  have hcw := cw_bounds h1 h2; have hL := LpN_big
  rcases mem_rowD.1 hu with rfl | ⟨c, hc', rfl⟩ | hw | ⟨c, hc', rfl⟩ <;>
    rcases mem_rowD.1 hv with rfl | ⟨c', hc'', rfl⟩ | hw' | ⟨c', hc'', rfl⟩
  all_goals first
    | rfl
    | (exfalso; exact hc ((mem_wander.1 ‹_ ∈ wander j›).1))
    | (exfalso; have := (mem_wander.1 ‹_ ∈ wander j›).1; simp only at huv this; omega)
    | (simp only at huv; subst huv; rfl)
    | (exfalso; have := mem_idxHi ‹_ ∈ idxHi›; simp only at huv; omega)
    | (exfalso; have := mem_idxLo ‹_ ∈ idxLo›; simp only at huv; omega)

/-- An arc of a dense row with both ends at the same index joins two vertices of the wandering. -/
theorem rowD_flat_arc {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) {e : V3 × V3} (he : e ∈ listArcs (rowD j))
    (heq : e.1.1 = e.2.1) : e.1 ∈ wander j ∧ e.2 ∈ wander j ∧ e.1.2.1 < e.2.2.1 := by
  have ho := Ord2.of_arc (rowD_ord2 h1 h2) he
  have hslot : e.1.2.1 < e.2.2.1 := by
    rcases ho with h | ⟨-, h⟩
    · omega
    · exact h
  have hne : e.1 ≠ e.2 := fun h => by rw [h] at hslot; exact lt_irrefl _ hslot
  have hu := fst_mem_of_mem_listArcs he
  have hv := snd_mem_of_mem_listArcs he
  have hc : e.1.1 = cw j := by
    by_contra hc; exact hne (rowD_index_inj h1 h2 hu hv heq hc)
  have hw : ∀ x ∈ rowD j, x.1 = cw j → x ∈ wander j := by
    intro x hx hx1
    have hcw := cw_bounds h1 h2; have hL := LpN_big
    rcases mem_rowD.1 hx with rfl | ⟨c, hc', rfl⟩ | hw | ⟨c, hc', rfl⟩
    · simp only at hx1; omega
    · have := mem_idxHi hc'; simp only at hx1; omega
    · exact hw
    · have := mem_idxLo hc'; simp only at hx1; omega
  exact ⟨hw _ hu hc, hw _ hv (heq ▸ hc), hslot⟩

/-- The arcs of the dense rows: each decreases the index, or is an arc of `D₀` inside the wandering
cluster. -/
theorem R0D_arc {e : V3 × V3} (he : e ∈ (linkGraph R0D).arcs) :
    ∃ j, hN ≤ j ∧ j < WN ∧ e ∈ listArcs (rowD j) ∧ e.2.1 ≤ e.1.1 ∧ e.1.1 ≤ LpN ∧
      (e.2.1 < e.1.1 ∨ e ∈ D0N.arcs) := by
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  obtain ⟨j, h1, h2, rfl⟩ := mem_R0D.1 hQ
  have he' := (mem_listGraph_arcs.1 heQ).1
  have ho := Ord2.of_arc (rowD_ord2 h1 h2) he'
  refine ⟨j, h1, h2, he', by rcases ho with h | ⟨h, -⟩ <;> omega,
    (rowD_bounds h1 h2 (fst_mem_of_mem_listArcs he')).1, ?_⟩
  rcases ho with h | ⟨h, -⟩
  · exact Or.inl h
  · right
    obtain ⟨hw1, hw2, hs⟩ := rowD_flat_arc h1 h2 he' h.symm
    rw [mem_wander] at hw1 hw2
    have hd := dN_lt_hN; have hW : WN = hN + rN := WN_def
    have hcw := cw_bounds h1 h2; have hL := LpN_big
    rw [D0N, mem_part_arcs]
    refine Or.inl ⟨cw j, Nat.zero_le _, by omega, ?_, ?_, ?_⟩
    · rw [mem_clV]; exact ⟨by rw [hw1.1]; simp, by omegaD⟩
    · rw [mem_clV]; exact ⟨by rw [hw2.1]; simp, by omegaD⟩
    · intro h; rw [h] at hs; exact lt_irrefl _ hs

/-- Minimality of the dense rows: against a digraph `G` whose arcs do not decrease the index and, if
some arc of the rows outside `G` stays at its index, keep the slot when they stay at their index. -/
theorem isMinimalWrt_R0D {G : Digraph V3} (hG : ∀ f ∈ G.arcs, f.1.1 ≤ f.2.1)
    (hG2 : ∀ e ∈ (linkGraph R0D).arcs, e ∉ G.arcs → e.1.1 = e.2.1 →
      ∀ f ∈ G.arcs, f.1.1 = f.2.1 → f.1.2.1 = f.2.2.1) : IsMinimalWrt G R0D := by
  rintro e he heG ⟨L, hL, hcard⟩
  obtain ⟨j0, hj1, hj2, he0, hle, heL, -⟩ := R0D_arc he
  have hQ0 : rowD j0 ∈ R0D := mem_R0D.2 ⟨j0, hj1, hj2, rfl⟩
  -- the arcs of `D(𝓡 ∪ G) - e`
  have harc : ∀ f ∈ ((linkUnion R0D G).deleteArc e).arcs, f ≠ e ∧
      (f ∈ G.arcs ∨ ∃ j, hN ≤ j ∧ j < WN ∧ f ∈ listArcs (rowD j)) := by
    intro f hf
    simp only [Digraph.deleteArc, Finset.mem_erase, linkUnion, Digraph.union,
      Finset.mem_union] at hf
    obtain ⟨hfe, hfR | hfG⟩ := hf
    · obtain ⟨j, h1, h2, hfj, -⟩ := R0D_arc hfR
      exact ⟨hfe, Or.inr ⟨j, h1, h2, hfj⟩⟩
    · exact ⟨hfe, Or.inl hfG⟩
  -- the cut property for a set `P` closed under going back along every row
  have key : ∀ P : V3 → Prop, (∀ j, hN ≤ j → j < WN → (rowD j).Pairwise (fun u v => P v → P u)) →
      (∀ x ∈ starts R0D, P x) → (∀ y ∈ ends R0D, ¬ P y) → P e.1 → ¬ P e.2 →
      (∀ f ∈ G.arcs, P f.1 → P f.2) → L.card < R0D.card := by
    intro P hP hst hen he1 he2 hGP
    refine card_lt_of_cut P (rowD j0) hQ0 hL hst hen (fun f hf hf1 hf2 => ?_)
    obtain ⟨hfe, hfG | ⟨j, h1, h2, hfj⟩⟩ := harc f hf
    · exact absurd (hGP f hfG hf1) hf2
    · refine ⟨rowD j, mem_R0D.2 ⟨j, h1, h2, rfl⟩, fun h => hfe ?_, hfj,
        fun f' hf' h1' h2' => leave_unique P _ (hP j h1 h2) f' hf' f hfj h1' h2' hf1 hf2⟩
      have hjj := rowD_injective h
      subst hjj
      exact leave_unique P _ (hP j h1 h2) f hfj e he0 hf1 hf2 he1 he2
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- an arc that decreases the index: the threshold `e.2.1`
    refine absurd hcard (ne_of_lt (key (fun x => e.2.1 < x.1) (fun j h1 h2 => ?_) (fun x hx => ?_)
      (fun y hy => ?_) hlt (lt_irrefl _) (fun f hf h => lt_of_lt_of_le h (hG f hf))))
    · exact (rowD_ord2 h1 h2).imp (fun {u v} huv hv => by rcases huv with h | ⟨h, -⟩ <;> omega)
    · rw [starts_R0D hx]; omega
    · rw [ends_R0D hy]; omega
  · -- an arc inside the wandering cluster: the cut of the vertices above `e.1` along the row
    obtain ⟨hw1, hw2, hs⟩ := rowD_flat_arc hj1 hj2 he0 heq.symm
    have hc1 := (mem_wander.1 hw1).1
    have hcw := cw_bounds hj1 hj2; have hL := LpN_big
    have hsl := hG2 e he heG heq.symm
    refine absurd hcard (ne_of_lt (key (fun x => e.1.1 < x.1 ∨ (x.1 = e.1.1 ∧ x.2.1 ≤ e.1.2.1))
      (fun j h1 h2 => ?_) (fun x hx => ?_) (fun y hy => ?_) (Or.inr ⟨rfl, le_rfl⟩) ?_ ?_))
    · refine (rowD_ord2 h1 h2).imp (fun {u v} huv hv => ?_)
      rcases huv with h | ⟨h, h'⟩ <;> rcases hv with g | ⟨g, g'⟩
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
    · rw [starts_R0D hx]; left; rw [hc1]; omega
    · rw [ends_R0D hy]; rintro (h | ⟨h, -⟩) <;> (rw [hc1] at h; omega)
    · rintro (h | ⟨-, h⟩) <;> omega
    · intro f hf hf1
      have hle' := hG f hf
      rcases hf1 with h | ⟨h, h'⟩
      · exact Or.inl (by omega)
      · rcases lt_or_eq_of_le hle' with g | g
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by rw [← hsl f hf g]; exact h'⟩

/-- An arc of a forward path joins two vertices of its slot. -/
theorem FN_arc_slot {f : V3 × V3} (hf : f ∈ (linkGraph FN).arcs) : f.1.2.1 = f.2.2.1 := by
  obtain ⟨Q, hQ, hfQ⟩ := mem_linkGraph_arcs.1 hf
  obtain ⟨j, -, rfl⟩ := mem_FN.1 hQ
  have hf' := (mem_listGraph_arcs.1 hfQ).1
  rw [(mem_fwdL.1 (fst_mem_of_mem_listArcs hf')).2, (mem_fwdL.1 (snd_mem_of_mem_listArcs hf')).2]

theorem isMinimalWrt_R0D_D0N : IsMinimalWrt D0N R0D := by
  refine isMinimalWrt_R0D (fun _ he => D0N_arc_mono he) (fun e he heG heq => ?_)
  obtain ⟨-, -, -, -, -, -, h | h⟩ := R0D_arc he
  · omega
  · exact absurd h heG

theorem isMinimalWrt_R0D_FN : IsMinimalWrt (linkGraph FN) R0D :=
  isMinimalWrt_R0D (fun _ he => FN_arc_mono he) (fun _ _ _ _ _ hf _ => FN_arc_slot hf)

/-! ## The digraphs and the setting -/

/-- The digraph `D`: the base path and the dense rows. -/
def DD : Digraph V3 := D0N.union (linkGraph R0D)

theorem isXYLinkage_R0D : IsXYLinkage DD (clB WN LpN) (clA WN 0) R0D := by
  refine ⟨IsLinkage.mono (isSubgraph_union_right _ _) isLinkage_R0D, fun Q hQ => ?_⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_R0D.1 hQ
  refine ⟨⟨_, ?_, rowD_head j⟩, ⟨_, ?_, rowD_last j⟩⟩
  · rw [mem_clB]; exact ⟨rfl, hj2, rfl⟩
  · rw [mem_clA]; exact ⟨rfl, hj2, rfl⟩

/-- The setting for `w = 1`, `ℓ = 2` with the dense rows (`𝓚 = 𝓡₀` the `r₂` dense rows). -/
def σD : Stage2Setting V3 where
  D := DD
  w := 1
  ℓ := 2
  hw := le_rfl
  hℓ := le_rfl
  base := baseD WN 0
  w' := WN
  ℓ' := LpN
  hbase := isWLPath_baseD WN_pos (Nat.zero_le _) (isSubgraph_union_left _ _)
  hw' := by rw [closingW2_one_two]; exact_mod_cast (show hN ≤ WN by rw [WN_def]; omega)
  hℓ' := by rw [closingEll2_one_two]
  K := R0D
  hK := isXYLinkage_R0D
  hKcard := by rw [closingR2_one_two, card_R0D]
  R0 := R0D
  hR0 := subset_rfl
  hR0card := by rw [card_R0D, closingR2_one_two]

/-- The normalized setting: the base path is already in normal form. -/
def τD : Stage2Normal V3 where
  toStage2Setting := σD
  nf := baseD WN 0
  hnf := σD.hbase
  hnf_normal := isNormalForm_baseD _ _ _ _
  hnf_A := rfl
  hnf_B := rfl
  hnf_sub := isSubgraph_refl _

/-- The forward paths (the same as in `Paper.Checks.Stage2bSetting`). -/
def ρD : Stage2Forward V3 where
  toStage2Normal := τD
  F := FN
  hF := isXYLinkage_FN
  hFcard := by rw [card_FN]; exact closingW2_one_two.symm

/-- The rows: `𝓡 = 𝓡₀`, the dense rows, which are `D₀`-minimal and `𝓕`-minimal. -/
def rowsD : Stage2Rows V3 where
  toStage2Forward := ρD
  R := R0D
  hR := ⟨IsLinkage.mono (isSubgraph_union_left _ _) isLinkage_R0D, ⟨rfl, rfl, rfl⟩,
    isMinimalWrt_R0D_D0N⟩
  hRF := isMinimalWrt_R0D_FN

theorem σD_r : σD.r = rN := card_R0D

theorem σD_b : σD.b = bN := by
  show 4 * σD.r + 4 * closingM1 1 2 = bN
  rw [σD_r, bN_def]; norm_num [closingM1, closingL]

theorem σD_s : σD.s = sN := by
  show (2 * σD.r + 1) * 2 + 4 = sN
  rw [σD_r, sN_def]

theorem σD_layout : σD.layout = layN := by
  show (⟨2, closingH0 1 2, σD.b, σD.s, closingP 1 2⟩ : LayoutParams) = layN
  rw [σD_b, σD_s]
  have h1 : closingH0 1 2 = 9216 := by norm_num [closingH0, closingL]
  have h2 : closingP 1 2 = 768 := by norm_num [closingP, closingK2, closingL]
  rw [h1, h2]; rfl

theorem σD_cP : σD.cP = 768 := by
  show closingP 1 2 = 768; norm_num [closingP, closingK2, closingL]

/-! ## Cuts and slices (threshold sets, as in `Paper.Checks.Stage2bSetting`) -/

abbrev ΓD : Digraph V3 := linkUnion R0D D0N

theorem mem_ΓD_verts {v : V3} : v ∈ ΓD.verts ↔ v.1 ≤ LpN ∧ v.2.1 < WN := by
  rw [← mem_D0N_verts]
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨Q, hQ, hv⟩ := mem_linkVerts.1 h
      obtain ⟨j, hj1, hj, rfl⟩ := mem_R0D.1 hQ
      exact rowD_mem_D0N hj1 hj hv
    · exact h
  · exact fun h => Finset.mem_union_right _ h

/-- Threshold sets are cuts when the arcs of `G` do not decrease the index and the arcs of the rows
do not increase it. -/
theorem isCut_cutGe' {R : Finset (List V3)} {G : Digraph V3} (hG : ∀ e ∈ G.arcs, e.1.1 ≤ e.2.1)
    (hR : ∀ e ∈ (linkGraph R).arcs, e.2.1 ≤ e.1.1) (c : ℕ) : IsCut R G (cutGe R G c) := by
  refine ⟨cutGe_subset c, fun a ha hl => ?_⟩
  obtain ⟨h1, h2⟩ := hl
  simp only [Paper.Defs.residual, resN1, resN2, resN3, resN4, Finset.mem_union,
    Finset.mem_image] at ha
  rcases ha with ((⟨v, _, rfl⟩ | ⟨e, he, rfl⟩) | ⟨v, _, rfl⟩) | ⟨e, he, rfl⟩
  · rw [mem_cutGe] at h1 h2; exact h2 h1
  · rw [mem_cutGe] at h1 h2
    have := hR e he
    have hu : e.1 ∈ (linkUnion R G).verts :=
      Finset.mem_union_left _ ((linkGraph R).arcs_sub e he).1
    exact h2 ⟨hu, by omega⟩
  · rw [mem_cutGe] at h1 h2; exact h2 h1
  · rw [mem_cutGe] at h1 h2
    have := hG e he
    have hv : e.2 ∈ (linkUnion R G).verts := Finset.mem_union_right _ (G.arcs_sub e he).2
    exact h2 ⟨hv, by omega⟩

theorem isCut_cutGeD (c : ℕ) : IsCut R0D D0N (cutGe R0D D0N c) :=
  isCut_cutGe' (fun _ he => D0N_arc_mono he) (fun _ he => (R0D_arc he).choose_spec.2.2.2.1) c

/-- The chain of cuts: `Ω_i = {v^± : f(v) ≥ ℓ' + 1 - i}`, `0 ≤ i ≤ ℓ' + 1`. -/
def cutsD : Stage2Cuts V3 where
  toStage2Rows := rowsD
  M := LpN + 1
  Ω := fun i => cutGe R0D D0N (LpN + 1 - i)
  hchain := by
    refine ⟨?_, ?_, fun i _ => cutGe_anti (by omega), fun i _ => isCut_cutGeD _⟩
    · ext ⟨v, b⟩
      simp only [Nat.sub_zero, mem_cutGe, Finset.notMem_empty, iff_false, not_and, not_le]
      intro hv; rw [mem_ΓD_verts] at hv; omega
    · ext ⟨v, b⟩
      simp only [Nat.sub_self, mem_cutGe, Nat.zero_le, and_true]
      simp only [Paper.Defs.residual, Finset.mem_product, Finset.mem_univ, and_true]
      exact Iff.rfl
  hsep := by
    intro e he heG
    obtain ⟨-, -, -, -, -, hle, h⟩ := R0D_arc he
    have hlt : e.2.1 < e.1.1 := h.resolve_right heG
    refine ⟨LpN + 1 - e.1.1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [mem_cutGe]
      refine ⟨Finset.mem_union_left _ ((linkGraph R0D).arcs_sub e he).1, by omega⟩
    · rw [mem_cutGe]; omega

theorem befD (c : ℕ) :
    rowsD.Bef (cutGe R0D D0N c) = ΓD.verts.filter (fun v => c ≤ v.1) := befSet_cutGe c

theorem mem_befD {c : ℕ} {v : V3} :
    v ∈ rowsD.Bef (cutGe R0D D0N c) ↔ v.1 ≤ LpN ∧ v.2.1 < WN ∧ c ≤ v.1 := by
  rw [befD, Finset.mem_filter, mem_ΓD_verts, and_assoc]

theorem isSlice_cutGeD (m : ℕ) : rowsD.IsSlice (cutGe R0D D0N (m + 1)) m := by
  refine ⟨⟨cutGe_subset _, fun a ha => (isCut_cutGeD _).2 a ?_⟩, ?_, ?_, ?_⟩
  · simp only [Paper.Defs.residual, Finset.mem_union]; exact Or.inr ha
  · show (xSet R0D D0N _).card ≤ _; rw [xSet_cutGe]; simp
  · refine le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le _)
    rw [Finset.filter_eq_empty_iff]
    rintro i - ⟨hi, v, hv, hvb⟩
    have hv' := mem_clV.1 hv; rw [mem_befD] at hvb; omega
  · refine le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le _)
    rw [Finset.filter_eq_empty_iff]
    rintro i hi ⟨hmi, v, hv, hvb⟩
    have hv' := mem_clV.1 hv; rw [Finset.mem_range] at hi
    change i < LpN + 1 at hi
    exact hvb (mem_befD.2 ⟨by simp at hv'; omega, hv'.2, by simp at hv'; omega⟩)

/-- A dense row is simple at every threshold set (the index does not increase along it). -/
theorem rowD_simple {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) (c : ℕ) :
    IsSimpleAt (rowD j) (cutGe R0D D0N c) := by
  refine isSimpleAt_of (P := fun v => v ∈ (linkUnion R0D D0N).verts ∧ c ≤ v.1)
    (fun v b => mem_cutGe) (rowD j) ?_
  exact List.Pairwise.imp_of_mem (fun {x y} hx _ hxy hy => ⟨Finset.mem_union_right _
    (rowD_mem_D0N h1 h2 hx), by have := hy.2; omega⟩) (rowD_noninc h1 h2)

theorem nonSimple_cutGeD (c : ℕ) : rowsD.nonSimple (cutGe R0D D0N c) = ∅ := by
  ext Q
  simp only [Stage2Rows.nonSimple, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hQ hns
  obtain ⟨j, hj1, hj, rfl⟩ := mem_R0D.1 hQ
  exact hns (rowD_simple hj1 hj c)

/-- The slices of `eq:stage2-nested`. -/
def slicesD : Stage2Slices V3 where
  toStage2Cuts := cutsD
  sl := fun t => cutGe R0D D0N (mN t + 1)
  m := mN
  hsl := by
    have hlay : cutsD.layout = layN := σD_layout
    refine ⟨fun t _ => isSlice_cutGeD _, fun t _ => cutGe_anti ?_, fun t _ => ?_, fun t _ => ?_⟩
    · have : (t + 1) * perN = t * perN + perN := by ring
      unfold mN; omega
    · rw [hlay, layN_spacer, ivSet, Finset.mem_Icc]
      have := sN_ge; have : (t + 1) * perN = t * perN + perN := by ring
      have := perN_eq; unfold mN; omega
    · show (rowsD.nonSimple (cutGe R0D D0N (mN t + 1))).card < 3
      rw [nonSimple_cutGeD]; simp

theorem mem_partD {I : ℕ × ℕ} {v : V3} :
    v ∈ slicesD.partV I ↔ I.1 ≤ v.1 ∧ v.1 ≤ I.2 ∧ v.2.1 < WN := by
  show v ∈ ((baseD WN 0).part I.1 I.2).verts ↔ _
  rw [mem_part_verts]; simp

theorem slicesD_Bef (t : ℕ) :
    slicesD.Bef (slicesD.sl t) = rowsD.Bef (cutGe R0D D0N (mN t + 1)) := rfl

theorem slicesD_layout : slicesD.layout = layN := σD_layout

theorem slicesD_cP : slicesD.cP = 768 := σD_cP

theorem slicesD_b : slicesD.b = bN := σD_b

/-- Every window of the layout is good. -/
theorem goodD {j k : ℕ} (hj : j ≤ 769) (hk : k < bN) : slicesD.IsGoodWindow j k := by
  have h1 := mul_perN_le hj
  have hper := perN_eq; have hs := sN_ge; have hL := LpN_eq
  refine ⟨by rw [slicesD_cP]; omega, by rw [slicesD_b]; exact hk, fun hj1 => ?_, fun _ => ?_⟩
  · have h2 := pred_mul_perN hj1
    intro v hv
    rw [slicesD_layout, layN_window, mem_partD] at hv
    rw [slicesD_Bef, mem_befD]
    unfold mN
    simp only at hv ⊢
    have : (k + 1) * 27648 ≤ bN * 27648 := Nat.mul_le_mul_right _ hk
    refine ⟨?_, hv.2.2, ?_⟩
    · generalize j * perN = B at *; generalize (j - 1) * perN = A at *; omegaN
    · generalize j * perN = B at *; generalize (j - 1) * perN = A at *; omegaN
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [slicesD_layout, layN_window, mem_partD] at hv
    rw [slicesD_Bef, mem_befD] at hv'
    have : (k + 1) * 27648 ≤ bN * 27648 := Nat.mul_le_mul_right _ hk
    unfold mN at hv'; simp only at hv hv'
    generalize j * perN = B at *; omegaN

/-- The full setting of the slab with the dense rows. -/
def slabD : Stage2Slab V3 where
  toStage2Slices := slicesD
  k0 := 0
  kc := 0
  hk0 := goodD (by omega) bN_pos
  hkc := by
    show slicesD.IsGoodWindow (closingP 1 2 + 1) 0
    rw [show closingP 1 2 = 768 by norm_num [closingP, closingK2, closingL]]
    exact goodD le_rfl bN_pos

/-! ## The slab, the good rows and the density of the rows -/

theorem slabD_cP : slabD.cP = 768 := σD_cP

theorem slabD_layout : slabD.layout = layN := σD_layout

theorem slabD_sl (t : ℕ) : slabD.sl t = cutGe R0D D0N (mN t + 1) := rfl

theorem slabD_Bef (c : ℕ) : slabD.Bef (cutGe R0D D0N c) = rowsD.Bef (cutGe R0D D0N c) := rfl

theorem mem_slabD {v : V3} :
    v ∈ slabD.slab ↔ v.1 ≤ LpN ∧ v.2.1 < WN ∧ mN 0 + 1 ≤ v.1 ∧ v.1 < mN 768 + 1 := by
  show v ∈ slabD.Bef (slabD.sl 0) \ slabD.Bef (slabD.sl slabD.cP) ↔ _
  rw [slabD_cP, slabD_sl, slabD_sl, Finset.mem_sdiff, slabD_Bef, slabD_Bef, mem_befD, mem_befD]
  omega

theorem slabD_liesIn {v : V3} {I : ℕ × ℕ} :
    slabD.LiesIn v I ↔ (v.1 ≤ LpN ∧ v.2.1 < WN) ∧ I.1 ≤ v.1 ∧ v.1 ≤ I.2 := liesInN

theorem slabD_band0 (p : ℕ) : slabD.B0 p = ((p - 1) * 3 + 1, (p - 1) * 3 + 2) := by
  rw [Stage2Slab.B0, slabD_layout]
  show layN.band 0 0 p = _
  rw [layN_band]; simp

theorem slabD_bandc (p : ℕ) :
    slabD.Bc p = (769 * perN + (p - 1) * 3 + 1, 769 * perN + (p - 1) * 3 + 2) := by
  rw [Stage2Slab.Bc, slabD_layout, slabD_cP]
  show layN.band (768 + 1) 0 p = _
  rw [layN_band]; simp

/-- The wandering vertices of a dense row lie in the slab. -/
theorem wander_slab {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) {v : V3} (hv : v ∈ wander j) :
    v ∈ slabD.slab := by
  obtain ⟨e1, e2, -⟩ := mem_wander.1 hv
  have hcw := cw_bounds h1 h2; have hL := LpN_big; have hd := dN_lt_hN
  have hW : WN = hN + rN := WN_def
  rw [mem_slabD, e1]
  have := perN_eq; have := sN_ge; unfold mN
  refine ⟨by omega, by omegaD, ?_, ?_⟩ <;> omegaD

/-- Every dense row is good. -/
theorem rowD_isGood {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) : slabD.IsGoodRow (rowD j) := by
  have hper := perN_ge; have hL := LpN_gt
  refine ⟨fun t _ => rowD_simple h1 h2 _, fun p hp => ⟨?_, ?_⟩, ?_⟩
  · have hp' : p ∈ Finset.Icc 1 6 := hp
    refine ⟨((p - 1) * 3 + 1, j, false), ?_, ?_⟩
    · rw [mem_rowD]; right; right; right; refine ⟨_, ?_, rfl⟩
      rw [Finset.mem_Icc] at hp'
      rcases hp' with ⟨h1, h2⟩
      interval_cases p <;> simp [idxLo]
    · rw [slabD_liesIn, slabD_band0]; rw [Finset.mem_Icc] at hp'
      refine ⟨⟨?_, h2⟩, le_rfl, by omega⟩; simp only; omega
  · have hp' : p ∈ Finset.Icc 1 6 := hp
    refine ⟨(769 * perN + (p - 1) * 3 + 1, j, false), ?_, ?_⟩
    · rw [mem_rowD]; right; left; refine ⟨_, ?_, rfl⟩
      rw [Finset.mem_Icc] at hp'
      rcases hp' with ⟨h1, h2⟩
      interval_cases p <;> simp [idxHi]
    · rw [slabD_liesIn, slabD_bandc]; rw [Finset.mem_Icc] at hp'
      refine ⟨⟨?_, h2⟩, le_rfl, by omega⟩; simp only; omega
  · have hw : (cw j, 0, false) ∈ wander j := mem_wander.2 ⟨rfl, dN_pos, rfl⟩
    exact ⟨_, mem_rowD.2 (Or.inr (Or.inr (Or.inl hw))), wander_slab h1 h2 hw⟩

theorem goodRowsD : slabD.goodRows = R0D := by
  ext Q
  simp only [Stage2Slab.goodRows, Finset.mem_filter]
  constructor
  · exact fun h => h.1
  · intro hQ
    refine ⟨hQ, ?_⟩
    obtain ⟨j, h1, hj, rfl⟩ := mem_R0D.1 hQ
    exact rowD_isGood h1 hj

theorem FretD : slabD.Fret = FN := by
  ext F
  simp only [Stage2Slab.Fret, Finset.mem_filter]
  refine ⟨fun h => h.1, fun hF => ⟨hF, ?_⟩⟩
  show Disjoint _ (slabD.Xs (slabD.sl 0) ∪ slabD.Xs (slabD.sl slabD.cP))
  rw [show slabD.Xs (slabD.sl 0) = ∅ from xSet_cutGe _,
    show slabD.Xs (slabD.sl slabD.cP) = ∅ from xSet_cutGe _]
  simp

theorem mem_slabSubD {Q : List V3} {v : V3} : v ∈ slabD.slabSub Q ↔ v ∈ Q ∧ v ∈ slabD.slab := by
  simp [Stage2Slab.slabSub]

theorem fwd_slab_vertexD (j : ℕ) (hj : j < WN) :
    (perN + 1, j, false) ∈ slabD.slabSub (fwdL (LpN + 1) j) := by
  rw [mem_slabSubD, mem_fwdL, mem_slabD]
  have := perN_ge; have := LpN_gt; have := perN_eq; have := sN_ge
  unfold mN
  refine ⟨⟨?_, rfl⟩, ?_, hj, ?_, ?_⟩ <;> simp only <;> omegaN

theorem slabSub_fwd_injectiveD {j j' : ℕ} (hj : j < WN)
    (h : slabD.slabSub (fwdL (LpN + 1) j) = slabD.slabSub (fwdL (LpN + 1) j')) : j = j' := by
  have := fwd_slab_vertexD j hj; rw [h] at this
  have h' := (mem_fwdL.1 (mem_slabSubD.1 this).1).2
  simpa using h'

theorem VcalD : slabD.Vcal = FN.image (fun F => slabD.slabSub F) := by
  rw [Stage2Slab.Vcal, FretD]

theorem card_VcalD : slabD.Vcal.card = hN := by
  rw [VcalD, FN, Finset.image_image, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' _ h
  have hjW : j < WN := by rw [WN_def]; have := Finset.mem_range.1 hj; omega
  exact slabSub_fwd_injectiveD hjW h

/-- Every dense row meets, in the slab, at least `d` retained forward paths (in the slab). -/
theorem numMet_rowD {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) :
    dN ≤ numMet slabD.Vcal (slabD.slabSub (rowD j)) := by
  have hd := dN_lt_hN
  have hsub : (Finset.range dN).image (fun s => slabD.slabSub (fwdL (LpN + 1) s)) ⊆
      slabD.Vcal.filter (fun x => ∃ v ∈ slabD.slabSub (rowD j), v ∈ x) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    have hs' := Finset.mem_range.1 hs
    have hw : (cw j, s, false) ∈ wander j := mem_wander.2 ⟨rfl, hs', rfl⟩
    have hsl := wander_slab h1 h2 hw
    refine Finset.mem_filter.2 ⟨?_, (cw j, s, false), ?_, ?_⟩
    · rw [VcalD]; exact Finset.mem_image.2 ⟨_, mem_FN.2 ⟨s, by omega, rfl⟩, rfl⟩
    · exact mem_slabSubD.2 ⟨mem_rowD.2 (Or.inr (Or.inr (Or.inl hw))), hsl⟩
    · refine mem_slabSubD.2 ⟨mem_fwdL.2 ⟨?_, rfl⟩, hsl⟩
      have hcw := cw_bounds h1 h2; have hL := LpN_big; simp only; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn, Finset.card_range] at this
  · exact this
  · intro s hs s' _ h
    have hsW : s < WN := by
      have := Finset.mem_range.1 hs; have hW : WN = hN + rN := WN_def; omega
    exact slabSub_fwd_injectiveD hsW h

theorem closingDelta_Vcal : closingDelta slabD.w slabD.ℓ * slabD.Vcal.card = (dN : ℝ) := by
  show closingDelta 1 2 * _ = _
  rw [closingDelta_one_two, card_VcalD, hN_eq_dN]
  push_cast; ring

theorem dense_rowD {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) :
    closingDelta slabD.w slabD.ℓ * slabD.Vcal.card ≤ (numMet slabD.Vcal (slabD.slabSub (rowD j)) : ℝ) := by
  rw [closingDelta_Vcal]; exact_mod_cast numMet_rowD h1 h2

/-! ## The counts -/

/-- `n_* = r₂/2` for `w = 1`, `ℓ = 2`. -/
irreducible_def nsN : ℕ := 2 ^ 138 * 3 ^ 28

theorem closingNStar_one_two : closingNStar 1 2 = nsN := by
  rw [nsN_def]
  norm_num [closingNStar, closingDelta_one_two, closingW0, closingL, densNStar, densH1,
    densNu, densEps, densK, densA_one_two]

theorem rN_eq_nsN : rN = 2 * nsN := by rw [rN_def, nsN_def]; ring

theorem nsN_ge : 2346 + 110592 ≤ nsN := by rw [nsN_def]; norm_num

theorem slabD_r : slabD.r = rN := card_R0D

theorem slabD_cN1 : slabD.cN1 = 110592 := by
  show closingN1 1 2 = 110592; norm_num [closingN1, closingL]

theorem card_goodRowsD : slabD.goodRows.card = rN := by rw [goodRowsD, card_R0D]

/-- The slab subpath determines the dense row. -/
theorem slabSub_rowD_inj {j j' : ℕ} (h1 : hN ≤ j) (h2 : j < WN) (h1' : hN ≤ j') (h2' : j' < WN)
    (h : slabD.slabSub (rowD j) = slabD.slabSub (rowD j')) : j = j' := by
  have hw : (cw j, 0, false) ∈ wander j := mem_wander.2 ⟨rfl, dN_pos, rfl⟩
  have hv : (cw j, 0, false) ∈ slabD.slabSub (rowD j) :=
    mem_slabSubD.2 ⟨mem_rowD.2 (Or.inr (Or.inr (Or.inl hw))), wander_slab h1 h2 hw⟩
  rw [h] at hv
  have hb := (rowD_bounds h1' h2' (mem_slabSubD.1 hv).1).2.2
  have := hN_ge
  rcases hb with hb | ⟨hb, -⟩
  · simp only at hb; omega
  · exact cw_inj h1 h1' hb

end Paper.Checks.S2bD

/-! ## The witnesses of the dense case of `clm:stage2-step1` -/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Checks.S2b Paper.Checks.S2bD

/-- Hypotheses of `clm_stage2_step1.step_dense_choose`: the counts of the first inequality, and no `n₁`
good rows whose slab subpaths each meet fewer than `δ|𝓥|` paths of `𝓥` (every row is dense). -/
theorem clm_stage2_step1_step_dense_choose_hyps :
    ∃ τ : Stage2Slab V3,
      (τ.r : ℝ) - (3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2) < τ.goodRows.card ∧
      closingNStar τ.w τ.ℓ + τ.cN1 ≤ (τ.r : ℝ) - (3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2) ∧
      ¬ ∃ R2 ⊆ τ.goodRows, R2.card = τ.cN1 ∧
        ∀ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) < closingDelta τ.w τ.ℓ * τ.Vcal.card := by
  refine ⟨slabD, ?_, ?_, ?_⟩
  · rw [slabD_r, card_goodRowsD, slabD_cP]
    show (rN : ℝ) - (3 * ((1 : ℕ) : ℝ) * (((768 : ℕ) : ℝ) + 2) + 36 * ((1 : ℕ) : ℝ) ^ 2) < rN
    norm_num
  · rw [slabD_r, slabD_cP, slabD_cN1]
    show closingNStar 1 2 + ((110592 : ℕ) : ℝ) ≤
      (rN : ℝ) - (3 * ((1 : ℕ) : ℝ) * (((768 : ℕ) : ℝ) + 2) + 36 * ((1 : ℕ) : ℝ) ^ 2)
    rw [closingNStar_one_two, rN_eq_nsN]
    have := nsN_ge
    have h : ((2346 + 110592 : ℕ) : ℝ) ≤ (nsN : ℝ) := by exact_mod_cast this
    push_cast at h ⊢
    linarith
  · rintro ⟨R2, hR2, hc, hlt⟩
    have hne : R2.Nonempty := by
      rw [← Finset.card_pos, hc, slabD_cN1]; norm_num
    obtain ⟨a, ha⟩ := hne
    have haR : a ∈ R0D := goodRowsD ▸ hR2 ha
    obtain ⟨j, h1, h2, rfl⟩ := mem_R0D.1 haR
    exact absurd (dense_rowD h1 h2) (not_le.2 (hlt _ ha))

/-- Hypotheses of `clm_stage2_step1.step_dense_hyp` and `.step_dense_apply`: the slab subpaths `𝓣` of
`n_*` dense rows, each meeting at least `δ|𝓥|` paths of `𝓥`. -/
theorem clm_stage2_step1_step_dense_hyp_hyps :
    ∃ (τ : Stage2Slab V3) (T : Finset (List V3)), T ⊆ τ.Cminus ∧
      (T.card : ℝ) = closingNStar τ.w τ.ℓ ∧
      ∀ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal x : ℝ) := by
  have hW : WN = hN + rN := WN_def
  have hns : nsN ≤ rN := by rw [rN_eq_nsN]; omega
  refine ⟨slabD, ((Finset.Ico hN (hN + nsN)).image rowD).image slabD.slabSub, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    have hj' := Finset.mem_Ico.1 hj
    refine Finset.mem_image.2 ⟨rowD j, ?_, rfl⟩
    rw [goodRowsD]; exact mem_R0D.2 ⟨j, hj'.1, by omega, rfl⟩
  · show _ = closingNStar 1 2
    rw [closingNStar_one_two, Finset.image_image, Finset.card_image_of_injOn, Nat.card_Ico,
      Nat.add_sub_cancel_left]
    · intro j hj j' hj' h
      have a := Finset.mem_Ico.1 (Finset.mem_coe.1 hj)
      have b := Finset.mem_Ico.1 (Finset.mem_coe.1 hj')
      exact slabSub_rowD_inj a.1 (by omega) b.1 (by omega) h
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ha
    have hj' := Finset.mem_Ico.1 hj
    exact dense_rowD hj'.1 (by omega)

/-- `clm_stage2_step1.step_dense_choose` applied to its witness. -/
example (h : Paper.Statements.clm_stage2_step1.step_dense_choose) :
    ∃ τ : Stage2Slab V3, ∃ T ⊆ τ.Cminus, (T.card : ℝ) = closingNStar τ.w τ.ℓ ∧
      ∀ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal x : ℝ) := by
  obtain ⟨τ, h1, h2, h3⟩ := clm_stage2_step1_step_dense_choose_hyps
  exact ⟨τ, h V3 τ h1 h2 h3⟩

/-- Hypotheses of `clm_stage2_step1.step_dense_apply` (the same as for `.step_dense_hyp`). -/
theorem clm_stage2_step1_step_dense_apply_hyps :
    ∃ (τ : Stage2Slab V3) (T : Finset (List V3)), T ⊆ τ.Cminus ∧
      (T.card : ℝ) = closingNStar τ.w τ.ℓ ∧
      ∀ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal x : ℝ) :=
  clm_stage2_step1_step_dense_hyp_hyps

/-- `clm_stage2_step1.step_dense_hyp` applied to its witness. -/
example (h : Paper.Statements.clm_stage2_step1.step_dense_hyp) :
    ∃ (τ : Stage2Slab V3) (T : Finset (List V3)), IsMinimalPair τ.D τ.R τ.F ∧
      closingDelta τ.w τ.ℓ * T.card * τ.Vcal.card ≤ ((meetPairs T τ.Vcal).card : ℝ) := by
  obtain ⟨τ, T, h1, h2, h3⟩ := clm_stage2_step1_step_dense_hyp_hyps
  obtain ⟨hm, -, -, -, -, -, hp⟩ := h V3 τ T h1 h2 h3
  exact ⟨τ, T, hm, hp⟩

/-- `clm_stage2_step1.step_dense_apply` applied to its witness. -/
example (h : Paper.Statements.clm_stage2_step1.step_dense_apply) :
    ∃ (τ : Stage2Slab V3) (T : Finset (List V3)),
      HasEnteredEither (linkGraph (T ∪ τ.Vcal)) τ.w0 (τ.ℓ - 1) T τ.Vcal := by
  obtain ⟨τ, T, h1, h2, h3⟩ := clm_stage2_step1_step_dense_apply_hyps
  exact ⟨τ, T, h V3 τ T h1 h2 h3⟩

end Paper.Checks
