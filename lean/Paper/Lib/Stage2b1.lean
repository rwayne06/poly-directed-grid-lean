import Paper.Defs.Stage2b
import Paper.Lib.Linkages
import Paper.Lib.Paths

/-!
# Helpers for the proofs of Section 12, second half (layout, slab, holes)

General facts about the arithmetic of the layout (`LayoutParams`, the inclusions that hold by the
definition of the layout), lists, prefixes and suffixes, and finite sets, used by
`Paper.Proofs.Stage2b1`. No claim of the paper is stated here. The inclusions of bands in windows and
of windows in stretches (`band_sub_window`, `window_sub_stretch`) and the order of the stretches
(`stretch_snd_lt_fst`) are the definition of the layout (`def:layout`: the window is partitioned into
`h₀` blocks whose first `ℓ` indices form the band, the stretch into `b` windows, and the stretches and
spacers are placed consecutively), computed for the Lean encoding `LayoutParams`. `part_isSubgraph`
uses `sec_prelim_digraphs.path_subgraph` (paths of the linkages are subgraphs) and takes it as an
argument; `infix_pair_of_infix` and `listGraph_eq_induce_of_infix` are about a subpath `Q[u,w]` and use
`sec_prelim_digraphs.subpath_wd` (the subpath is a path and a subgraph of `Q`) and `obs_subpath.i_arcs`
(an arc of a path between two vertices of a subpath is an arc of the subpath), and take both as
arguments.
-/

namespace Paper.Lib.Stage2b1

open Paper.Defs

/-! ### The layout: inclusions given by its definition -/

section Layout

variable (ly : LayoutParams)

/-- By the definition of the layout, the `p`-th band (`1 ≤ p ≤ h₀`) of a window lies in the window. -/
theorem band_sub_window (t k p : ℕ) (hp1 : 1 ≤ p) (hp : p ≤ ly.h0) :
    ivSet (ly.band t k p) ⊆ ivSet (ly.window t k) := by
  intro x hx
  simp only [ivSet, Finset.mem_Icc, LayoutParams.band, LayoutParams.window, LayoutParams.g] at hx ⊢
  have h1 : (p - 1) * (ly.ℓ + 1) + (ly.ℓ + 1) ≤ ly.h0 * (ly.ℓ + 1) := by
    have : (p - 1) * (ly.ℓ + 1) + (ly.ℓ + 1) = p * (ly.ℓ + 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    rw [this]; exact Nat.mul_le_mul_right _ hp
  have h2 : (k + 1) * (ly.h0 * (ly.ℓ + 1)) = k * (ly.h0 * (ly.ℓ + 1)) + ly.h0 * (ly.ℓ + 1) := by ring
  omega

/-- By the definition of the layout, the `k`-th window (`k < b`) of a stretch lies in the stretch. -/
theorem window_sub_stretch (t k : ℕ) (hk : k < ly.b) :
    ivSet (ly.window t k) ⊆ ivSet (ly.stretch t) := by
  intro x hx
  simp only [ivSet, Finset.mem_Icc, LayoutParams.window, LayoutParams.stretch] at hx ⊢
  have : (k + 1) * ly.g ≤ ly.b * ly.g := Nat.mul_le_mul_right _ hk
  omega

/-- The last index of a window is the index after the end of its last band (definition of the
layout, for `h₀ ≥ 1`). -/
theorem window_snd_eq_band_snd (t k : ℕ) (h : 1 ≤ ly.h0) :
    (ly.window t k).2 = (ly.band t k ly.h0).2 + 1 := by
  simp only [LayoutParams.window, LayoutParams.band, LayoutParams.g]
  obtain ⟨q, hq⟩ : ∃ q, ly.h0 = q + 1 := ⟨ly.h0 - 1, by omega⟩
  rw [hq, Nat.add_sub_cancel]
  ring

end Layout

/-! ### Antitone sequences of finite sets -/

/-- A sequence of sets that decreases at each step up to `n` is antitone on `[0, n]`. -/
theorem subset_of_succ_subset {α : Type} (f : ℕ → Finset α) (n : ℕ)
    (h : ∀ t < n, f (t + 1) ⊆ f t) {t t' : ℕ} (htt : t ≤ t') (ht' : t' ≤ n) : f t' ⊆ f t := by
  induction t' with
  | zero => obtain rfl : t = 0 := by omega
            exact le_rfl
  | succ t' ih =>
    rcases Nat.lt_or_ge t (t' + 1) with h1 | h1
    · exact (h t' (by omega)).trans (ih (by omega) (by omega))
    · obtain rfl : t = t' + 1 := by omega
      exact le_rfl

variable {V : Type} [DecidableEq V]

/-- `Bef(Ω)` is monotone in `Ω` (definition of `befSet`). -/
theorem befSet_mono (R : Finset (List V)) (G : Digraph V) {Ω Ω' : Finset (V × Bool)}
    (h : Ω ⊆ Ω') : befSet R G Ω ⊆ befSet R G Ω' := by
  intro v hv
  simp only [befSet, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, h hv.2⟩

/-! ### Lists: order, prefixes, suffixes, infixes -/

section Lists

variable {Q Y : List V} {u v a b : V}

omit [DecidableEq V] in
/-- A vertex of an initial segment precedes every vertex of the list outside that segment. -/
theorem precedes_of_mem_take {i : ℕ} (hu : u ∈ Q.take i) (hv : v ∈ Q) (hv' : v ∉ Q.take i) :
    Precedes Q u v := by
  refine ⟨fun h => hv' (h ▸ hu), ?_⟩
  obtain ⟨a, ha, hau⟩ := List.getElem_of_mem hu
  obtain ⟨b, hb, hbv⟩ := List.getElem_of_mem hv
  rw [List.length_take] at ha
  rw [List.getElem_take] at hau
  have hab : a < b := by
    by_contra h
    apply hv'
    rw [← hbv]
    exact List.mem_iff_getElem.2 ⟨b, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  exact ⟨a, b, hab, by rw [List.getElem?_eq_getElem (by omega), hau],
    by rw [List.getElem?_eq_getElem hb, hbv]⟩

omit [DecidableEq V] in
/-- A vertex of the list outside a final segment precedes every vertex of that segment. -/
theorem precedes_of_not_mem_drop {i : ℕ} (hu : u ∈ Q) (hu' : u ∉ Q.drop i) (hv : v ∈ Q.drop i) :
    Precedes Q u v := by
  refine ⟨fun h => hu' (h ▸ hv), ?_⟩
  obtain ⟨a, ha, hau⟩ := List.getElem_of_mem hu
  obtain ⟨b, hb, hbv⟩ := List.getElem_of_mem hv
  rw [List.length_drop] at hb
  rw [List.getElem_drop] at hbv
  have hai : a < i := by
    by_contra h
    apply hu'
    rw [← hau]
    exact List.mem_iff_getElem.2 ⟨a - i, by rw [List.length_drop]; omega,
      by rw [List.getElem_drop]; congr 1; omega⟩
  exact ⟨a, i + b, by omega, by rw [List.getElem?_eq_getElem ha, hau],
    by rw [List.getElem?_eq_getElem (by omega), hbv]⟩

omit [DecidableEq V] in
/-- In a list without repetitions, two positions holding the same entry are equal. -/
theorem nodup_index_eq (hnd : Q.Nodup) {i j : ℕ} {x : V} (hi : Q[i]? = some x) (hj : Q[j]? = some x) :
    i = j := by
  obtain ⟨hi', hix⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', hjx⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff hnd).1 (hix.trans hjx.symm)

/-- In a list without repetitions, two consecutive entries that both lie on a subpath `Q[u,w]` are
consecutive on the subpath. This is `obs:subpath` (i) ("every arc of `Q` with both ends in `V(Y)` is an
arc of `Y`", `obs_subpath.i_arcs`) for the path `Q` of the digraph it forms and its subpath `Y = Q[u,w]`,
which is a path and a subgraph of `Q` by `sec_prelim_digraphs.subpath_wd`; so it is derived from these
two claims, which are arguments. -/
theorem infix_pair_of_infix (hC : Paper.Statements.obs_subpath.i_arcs)
    (hCs : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hnd : Q.Nodup) {w : V} (hu : u ∈ Q)
    (huw : u = w ∨ Precedes Q u w) (h : [a, b] <:+: Q) (ha : a ∈ subpath Q u w)
    (hb : b ∈ subpath Q u w) : [a, b] <:+: subpath Q u w := by
  have hQp : IsPath (listGraph Q) Q := Paper.Lib.isPath_listGraph_of_nodup (List.ne_nil_of_mem hu) hnd
  obtain ⟨hYp, -, -, hYQ⟩ := hCs V (listGraph Q) Q u w hQp hu huw
  have hab : a ≠ b := by
    have := h.nodup hnd
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at this
    exact this
  have he : (a, b) ∈ (listGraph Q).arcs := Paper.Lib.mem_listGraph_arcs.2 ⟨Paper.Lib.mem_listArcs.2 h, hab⟩
  exact Paper.Lib.mem_listArcs.1 (Paper.Lib.mem_listGraph_arcs.1 (hC V (listGraph Q) Q _ hQp hYp hYQ
    (a, b) he ha hb)).1

omit [DecidableEq V] in
/-- Filtering a list without repetitions by membership in an infix gives the infix. -/
theorem filter_eq_of_infix (hnd : Q.Nodup) (hY : Y <:+: Q) (p : V → Bool)
    (hp : ∀ x ∈ Q, p x = true ↔ x ∈ Y) : Q.filter p = Y := by
  obtain ⟨s, t, rfl⟩ := hY
  have hnd' := hnd
  simp only [List.nodup_append] at hnd'
  obtain ⟨⟨_, hY, hsY⟩, _, hst⟩ := hnd'
  have hs : s.filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx h
    have hxY := (hp x (by simp [hx])).1 (by simpa using h)
    exact hsY x hx x hxY rfl
  have ht : t.filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx h
    have hxY := (hp x (by simp [hx])).1 (by simpa using h)
    exact hst x (by simp [hxY]) x hx rfl
  have hYf : Y.filter p = Y := by
    rw [List.filter_eq_self]
    intro x hx
    exact (hp x (by simp [hx])).2 hx
  simp [List.filter_append, hs, ht, hYf]

/-- For a list without repetitions and a subpath `Q[u,w]` whose entries are exactly the entries of the
list in `S`, the subpath forms the subgraph of the list induced by `S` (with
`sec_prelim_digraphs.subpath_wd`, an argument, for the arcs of the subpath, which are arcs of `Q`, and
`obs_subpath.i_arcs`, an argument, for the arcs of `Q` between its vertices). -/
theorem listGraph_eq_induce_of_infix (hC : Paper.Statements.obs_subpath.i_arcs)
    (hCs : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hnd : Q.Nodup) {w : V} (hu : u ∈ Q)
    (huw : u = w ∨ Precedes Q u w) (S : Finset V)
    (hS : ∀ x ∈ Q, x ∈ S ↔ x ∈ subpath Q u w) : listGraph (subpath Q u w) = (listGraph Q).induce S := by
  have hsub : ∀ x ∈ subpath Q u w, x ∈ Q := fun x hx => Paper.Lib.mem_of_mem_subpath hx
  have hQp : IsPath (listGraph Q) Q := Paper.Lib.isPath_listGraph_of_nodup (List.ne_nil_of_mem hu) hnd
  obtain ⟨-, -, -, hYQ⟩ := hCs V (listGraph Q) Q u w hQp hu huw
  apply Paper.Lib.Digraph.ext'
  · ext x
    simp only [listGraph, Digraph.induce, Finset.mem_inter, List.mem_toFinset]
    constructor
    · intro hx; exact ⟨hsub x hx, (hS x (hsub x hx)).2 hx⟩
    · rintro ⟨hx, hxS⟩; exact (hS x hx).1 hxS
  · ext e
    simp only [listGraph, Digraph.induce, Finset.mem_filter, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨he, hne⟩
      have heQ : e ∈ listArcs Q :=
        (Paper.Lib.mem_listGraph_arcs.1 (hYQ.2 (Paper.Lib.mem_listGraph_arcs.2 ⟨he, hne⟩))).1
      have h1 := Paper.Lib.fst_mem_of_mem_listArcs he
      have h2 := Paper.Lib.snd_mem_of_mem_listArcs he
      exact ⟨⟨heQ, hne⟩, (hS _ (hsub _ h1)).2 h1, (hS _ (hsub _ h2)).2 h2⟩
    · rintro ⟨⟨he, hne⟩, h1, h2⟩
      have h1Q := Paper.Lib.fst_mem_of_mem_listArcs he
      have h2Q := Paper.Lib.snd_mem_of_mem_listArcs he
      refine ⟨Paper.Lib.mem_listArcs.2 (infix_pair_of_infix hC hCs hnd hu huw
        (Paper.Lib.mem_listArcs.1 he) ((hS _ h1Q).1 h1) ((hS _ h2Q).1 h2)), hne⟩

end Lists

/-! ### Parts of paths of well-linked sets -/

/-- A vertex of a cluster `S_i`, `i ∈ [a, b]`, is a vertex of the part `D_{a,b}`. -/
theorem mem_part_of_mem_S (p : WLData V) {a b i : ℕ} (hi : i ∈ Finset.Icc a b) {v : V}
    (hv : v ∈ (p.S i).verts) : v ∈ (p.part a b).verts :=
  Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, hi, hv⟩)

/-- The union of a path of well-linked sets in `D` is a subgraph of `D` (the clusters are subgraphs of
`D` by the definition of a path of well-linked sets, and the paths of its linkages are subgraphs of `D`
by the claim `sec_prelim_digraphs.path_subgraph`, which is therefore an argument). -/
theorem part_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph) {D : Digraph V}
    {p : WLData V} {w a b : ℕ} (h : IsWLPath D p w a b) :
    (p.part a b).IsSubgraph D := by
  apply Paper.Lib.union_isSubgraph
  · apply Paper.Lib.biUnion_isSubgraph
    intro i hi
    exact h.2.2.1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2
  · apply Paper.Lib.linkGraph_isSubgraph hC
    intro Q hQ
    obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
    exact Paper.Lib.IsXYLinkage.isPath
      (h.2.2.2.2.2.2 i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2).1 hQ

/-! ### Positivity of the closing parameters (products of positive factors) -/

theorem closingH0_pos {w : ℕ} (ℓ : ℕ) (hw : 1 ≤ w) : 1 ≤ closingH0 w ℓ := by
  unfold closingH0 closingL
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hw 2)) (pow_pos (Nat.succ_pos _) 2)

theorem closingM1_pos {w : ℕ} (ℓ : ℕ) (hw : 1 ≤ w) : 1 ≤ closingM1 w ℓ := by
  unfold closingM1 closingL
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hw 5)) (pow_pos (Nat.succ_pos _) 2)

theorem closingK2_pos {w : ℕ} (ℓ : ℕ) (hw : 1 ≤ w) : 1 ≤ closingK2 w ℓ := by
  unfold closingK2 closingL
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) hw) (Nat.succ_pos _)

/-! ### Windows inside `[0, ℓ']` from the position of their last band -/

/-- If the last band of a window lies in `[1, ℓ'-1]` (and bands are non-empty), the window is a
non-empty interval of indices at most `ℓ'`. -/
theorem window_bounds_of_band (ly : LayoutParams) (t k ℓ' : ℕ) (hℓ : 1 ≤ ly.ℓ) (hh0 : 1 ≤ ly.h0)
    (hb : ivSet (ly.band t k ly.h0) ⊆ Finset.Ico 1 ℓ') :
    (ly.window t k).1 ≤ (ly.window t k).2 ∧ (ly.window t k).2 ≤ ℓ' := by
  have hmem : (ly.band t k ly.h0).2 ∈ ivSet (ly.band t k ly.h0) := by
    simp only [ivSet, Finset.mem_Icc, LayoutParams.band]
    exact ⟨by omega, le_rfl⟩
  have h1 := Finset.mem_Ico.1 (hb hmem)
  have h2 := window_snd_eq_band_snd ly t k hh0
  have h3 : (ly.window t k).1 ≤ (ly.band t k ly.h0).2 + 1 := by
    simp only [LayoutParams.window, LayoutParams.band]
    omega
  exact ⟨by omega, by omega⟩

/-- Stretches are in increasing order: the last index of `T_t` is below the first index of `T_{t'}`
for `t < t'` (definition of the layout). -/
theorem stretch_snd_lt_fst (ly : LayoutParams) {t t' : ℕ} (h : t < t') :
    (ly.stretch t).2 < (ly.stretch t').1 := by
  simp only [LayoutParams.stretch]
  have h1 : (t + 1) * ly.period ≤ t' * ly.period := Nat.mul_le_mul_right _ h
  have h2 : (t + 1) * ly.period = t * ly.period + ly.period := by ring
  have h3 : ly.period = ly.b * ly.g + ly.s := rfl
  omega

/-! ### Monotonicity of parts -/

/-- `D_{i,j} ⊆ D_{i',j'}` for `[i,j] ⊆ [i',j']` (definition of the part). -/
theorem part_mono (p : WLData V) {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  apply Paper.Lib.union_isSubgraph
  · exact Paper.Lib.IsSubgraph.trans (Paper.Lib.biUnion_mono p.S (Finset.Icc_subset_Icc hi hj))
      (Paper.Lib.isSubgraph_union_left _ _)
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.linkGraph_mono ?_) (Paper.Lib.isSubgraph_union_right _ _)
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Ico_subset_Ico hi hj)

/-! ### `List.find?` on `List.range` -/

omit [DecidableEq V] in
/-- The index found by `List.find?` on `List.range n` satisfies the predicate, and no smaller
index does. -/
theorem find?_range_spec (p : ℕ → Bool) {n i : ℕ} (h : (List.range n).find? p = some i) :
    p i = true ∧ i < n ∧ ∀ j < i, p j = false := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.find?_append] at h
    cases h' : (List.range n).find? p with
    | some i' =>
      rw [h'] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨a, b, c⟩ := ih h'
      exact ⟨a, by omega, c⟩
    | none =>
      rw [h', Option.none_or] at h
      have hn := List.find?_eq_none.1 h'
      simp only [List.find?_cons, List.find?_nil] at h
      split at h
      · rename_i hpn
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨hpn, by omega, fun j hj => ?_⟩
        simpa using hn j (List.mem_range.2 hj)
      · simp at h

omit [DecidableEq V] in
/-- `List.find?` on `List.range n` finds an index if some index `< n` satisfies the predicate. -/
theorem find?_range_isSome (p : ℕ → Bool) {n m : ℕ} (hm : m < n) (hp : p m = true) :
    ∃ i, (List.range n).find? p = some i := by
  cases h : (List.range n).find? p with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have := List.find?_eq_none.1 h m (List.mem_range.2 hm)
    simp [hp] at this

/-! ### Counting met paths -/

/-- `numMet` is monotone in the list. -/
theorem numMet_mono (A : Finset (List V)) {L L' : List V} (h : ∀ x ∈ L, x ∈ L') :
    numMet A L ≤ numMet A L' := by
  unfold numMet
  refine Finset.card_le_card (fun x hx => ?_)
  simp only [Finset.mem_filter] at hx ⊢
  obtain ⟨hxA, v, hv, hvx⟩ := hx
  exact ⟨hxA, v, h v hv, hvx⟩

/-- Appending one vertex `y` increases `numMet` by at most the number of paths through `y`. -/
theorem numMet_append_le (A : Finset (List V)) (L : List V) (y : V) :
    numMet A (L ++ [y]) ≤ numMet A L + (A.filter (fun x => y ∈ x)).card := by
  unfold numMet
  refine le_trans (Finset.card_le_card (fun x hx => ?_)) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_union, List.mem_append, List.mem_singleton] at hx ⊢
  obtain ⟨hxA, v, hv, hvx⟩ := hx
  rcases hv with hv | rfl
  · exact Or.inl ⟨hxA, v, hv, hvx⟩
  · exact Or.inr ⟨hxA, hvx⟩

/-- At most one path of a linkage passes through a given vertex. -/
theorem card_filter_mem_le_one {D : Digraph V} {A : Finset (List V)} (hA : IsLinkage D A) (y : V) :
    (A.filter (fun x => y ∈ x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact Paper.Lib.IsLinkage.eq_of_mem hA ha.1 hb.1 ha.2 hb.2

end Paper.Lib.Stage2b1
