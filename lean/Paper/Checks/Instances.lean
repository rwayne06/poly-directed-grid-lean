import Paper.Defs.DTW
import Paper.Defs.Expansion
import Paper.Defs.Packing
import Paper.Defs.Undirected
import Paper.Lib.Linkages
import Paper.Checks.LibCopy

/-!
# Explicit instances for the sanity checks

A library of explicit digraphs and of facts about them, shared by the files of `Paper.Checks`
(nothing here is a claim of the paper):

* small digraphs on `ℕ`: `emptyD` (no vertex), `pointD` (one vertex), `arcD` (the arc `0 → 1`),
  `cycleD n` (the directed cycle `0 → 1 → ⋯ → n-1 → 0`), and the bidirected complete digraph
  `completeD n` on `Fin n`; their cycles, strong connectivity and acyclicity;
* directed treewidth (`def:dtw`): every digraph with a vertex has the one-node arboreal decomposition
  (`isArborealDecomp_point`), every arboreal decomposition has width at least `0`
  (`IsArborealDecomp.decompWidth_nonneg`), so `dtw D` is a minimum that is attained
  (`exists_decomp_width_eq_dtw`), `0 ≤ dtw D ≤ |V(D)| - 1` for `D` with a vertex, and `dtw D = -1`
  exactly when `D` has no vertex;
* large directed treewidth: `dtw (completeD n) = n - 1` (`dtw_completeD`, from
  `decompWidth_ge_of_complete`), so for every `t` there is a digraph of directed treewidth at least `t`
  (`dtw_completeD_succ`, `le_dtw_completeD`, `exists_dtw_ge`);
* linkages of two-vertex paths (`isXYLinkage_pairs`), well-linkedness of complete bipartite digraphs
  (`wellLinkedTo_of_forall_arcs`), monotonicity and congruence of paths and cycles of well-linked sets;
* paths and cycles of well-linked sets of every width `w ≥ 1` and length `ℓ` on the vertex type
  `ℕ × Bool × ℕ`: `isWLPath_wlPathD`, the good path `isGoodWLPath_Hwl` in `H(w, ℓ)` (identity
  bijections), the cycles `isWLCycle_wlCycleD` (`ℓ ≥ 1`) and `isWLCycle_Hwl` (length `ℓ + 1` in
  `H(w, ℓ)`);
* `ν`, `τ` (`def:nu-tau`) and `tw` are attained (`exists_packing_card_eq_nu`, `exists_fvs_card_eq_tau`,
  `exists_treeDecomp_width_eq_tw`), with `2ν(D) ≤ |V(D)|`, `τ(D) ≤ |V(D)|`, `-1 ≤ tw G ≤ |V(G)| - 1`, and
  `ν(D) = 0 ↔ τ(D) = 0 ↔ D` acyclic.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

/-! ### Small digraphs -/

/-- The digraph on `ℕ` with no vertex. -/
def emptyD : Digraph ℕ := Digraph.empty

/-- The digraph with the single vertex `0` and no arc. -/
def pointD : Digraph ℕ := ⟨{0}, ∅, by simp, by simp⟩

/-- The digraph with the two vertices `0, 1` and the single arc `0 → 1`. -/
def arcD : Digraph ℕ := ⟨{0, 1}, {(0, 1)}, by decide, by decide⟩

/-- The directed cycle on the vertices `0, …, n-1`, with the arcs `i → i + 1 mod n` (loops removed:
`cycleD 1` is a single vertex without arc, `cycleD 0` has no vertex). -/
def cycleD (n : ℕ) : Digraph ℕ where
  verts := Finset.range n
  arcs := ((Finset.range n).image (fun i => (i, (i + 1) % n))).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at he
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := he
    exact ⟨Finset.mem_range.2 hi, Finset.mem_range.2 (Nat.mod_lt _ (by omega))⟩
  loopless := fun e he => (Finset.mem_filter.1 he).2

/-- The bidirected complete digraph on `Fin n`: all arcs `(i, j)` with `i ≠ j`. -/
def completeD (n : ℕ) : Digraph (Fin n) where
  verts := Finset.univ
  arcs := Finset.univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2)
  arcs_sub := fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  loopless := fun _ he => (Finset.mem_filter.1 he).2

@[simp] theorem emptyD_verts : emptyD.verts = ∅ := rfl
@[simp] theorem emptyD_arcs : emptyD.arcs = ∅ := rfl
@[simp] theorem pointD_verts : pointD.verts = {0} := rfl
@[simp] theorem pointD_arcs : pointD.arcs = ∅ := rfl
@[simp] theorem arcD_verts : arcD.verts = {0, 1} := rfl
@[simp] theorem arcD_arcs : arcD.arcs = {(0, 1)} := rfl
@[simp] theorem cycleD_verts (n : ℕ) : (cycleD n).verts = Finset.range n := rfl
@[simp] theorem completeD_verts (n : ℕ) : (completeD n).verts = Finset.univ := rfl

theorem mem_cycleD_arcs {n a b : ℕ} : (a, b) ∈ (cycleD n).arcs ↔ a < n ∧ b = (a + 1) % n ∧ a ≠ b := by
  simp only [cycleD, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, hi, rfl, rfl⟩, hne⟩; exact ⟨hi, rfl, hne⟩
  · rintro ⟨ha, rfl, hne⟩; exact ⟨⟨a, ha, rfl, rfl⟩, hne⟩

theorem mem_completeD_arcs {n : ℕ} {a b : Fin n} : (a, b) ∈ (completeD n).arcs ↔ a ≠ b := by
  simp [completeD]

@[simp] theorem completeD_card_verts (n : ℕ) : (completeD n).verts.card = n := by
  simp [completeD]

/-- For `n ≥ 2`, the list `[0, 1, …, n-1]` is a cycle of `cycleD n`. -/
theorem isCycle_cycleD {n : ℕ} (hn : 2 ≤ n) : IsCycle (cycleD n) (List.range n) := by
  refine ⟨by simpa using hn, ⟨⟨by simp; omega, by simp, ?_⟩, List.nodup_range⟩, n - 1, 0, ?_, ?_, ?_⟩
  · rw [List.isChain_range]
    intro m hm
    rw [mem_cycleD_arcs, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl, by omega⟩
  · rw [List.getLast?_range]; simp; omega
  · rw [List.head?_range]; simp; omega
  · rw [mem_cycleD_arcs, Nat.sub_add_cancel (by omega), Nat.mod_self]
    exact ⟨by omega, rfl, by omega⟩

/-! ### Basic properties of the small digraphs -/

section SmallProps

/-- In `cycleD n`, the vertex `(i + k) mod n` is reachable from `i`. -/
theorem reachable_cycleD_add {n i : ℕ} (hi : i < n) (k : ℕ) : Reachable (cycleD n) i ((i + k) % n) := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt hi]; exact LibCopy.Reachable.refl (Finset.mem_range.2 hi)
  | succ k ih =>
    have hx : (i + k) % n < n := Nat.mod_lt _ (by omega)
    have hstep : ((i + k) % n + 1) % n = (i + (k + 1)) % n := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    by_cases hn : n = 1
    · subst hn
      have h1 : ∀ m, m % 1 = 0 := Nat.mod_one
      rw [h1]; rw [h1] at ih; exact ih
    · refine LibCopy.Reachable.trans_arc ih ?_
      rw [mem_cycleD_arcs, ← hstep]
      refine ⟨hx, rfl, fun h => ?_⟩
      have h2 : (i + k) % n + 1 < n ∨ (i + k) % n + 1 = n := by omega
      rcases h2 with h2 | h2
      · rw [Nat.mod_eq_of_lt h2] at h; omega
      · rw [h2, Nat.mod_self] at h; omega

/-- The directed cycle `cycleD n` (`n ≥ 1`) is strongly connected. -/
theorem isStronglyConnected_cycleD {n : ℕ} (hn : 1 ≤ n) : IsStronglyConnected (cycleD n) := by
  refine ⟨⟨0, Finset.mem_range.2 hn⟩, fun u hu v hv => ?_⟩
  rw [cycleD_verts, Finset.mem_range] at hu hv
  have := reachable_cycleD_add hu (v + n - u)
  rwa [show u + (v + n - u) = v + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv] at this

/-- The bidirected complete digraph `completeD n` (`n ≥ 1`) is strongly connected. -/
theorem isStronglyConnected_completeD {n : ℕ} (hn : 1 ≤ n) : IsStronglyConnected (completeD n) := by
  refine ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun u _ v _ => ?_⟩
  by_cases h : u = v
  · subst h; exact LibCopy.Reachable.refl (Finset.mem_univ _)
  · exact Reachable.of_arc (mem_completeD_arcs.2 h)

/-- A single vertex is strongly connected. -/
theorem isStronglyConnected_pointD : IsStronglyConnected pointD := by
  refine ⟨⟨0, by simp⟩, fun u hu v hv => ?_⟩
  simp only [pointD_verts, Finset.mem_singleton] at hu hv
  subst hu; subst hv
  exact LibCopy.Reachable.refl (by simp)

/-- A digraph without arcs is acyclic. -/
theorem isAcyclic_of_arcs_eq_empty {V : Type} [DecidableEq V] {D : Digraph V} (h : D.arcs = ∅) :
    IsAcyclic D := by
  rintro C ⟨hlen, hP, a, b, -, -, hab⟩
  rw [h] at hab; exact Finset.notMem_empty _ hab

theorem isAcyclic_emptyD : IsAcyclic emptyD := isAcyclic_of_arcs_eq_empty rfl
theorem isAcyclic_pointD : IsAcyclic pointD := isAcyclic_of_arcs_eq_empty rfl

/-- The single arc `0 → 1` is acyclic (a cycle would need an arc back to `0`). -/
theorem isAcyclic_arcD : IsAcyclic arcD := by
  rintro C ⟨hlen, hP, a, b, ha, hb, hab⟩
  rw [arcD_arcs, Finset.mem_singleton, Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  -- `C` starts at `1`, and no arc leaves `1`
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, C = 1 :: c :: rest := by
    match C, hlen, hb with
    | x :: y :: r, _, hb => exact ⟨y, r, by rw [startsAt_cons.1 hb]⟩
  have := (isWalk_cons_cons.1 hP.1).1
  simp at this

/-- `[0, 1]` is a path of `arcD`. -/
theorem isPath_arcD : IsPath arcD [0, 1] := isPath_pair.2 (by simp)

/-- `[0, 1]` is a cycle (of length `2`) of the `2`-cycle `completeD 2`. -/
theorem isCycle_completeD_two : IsCycle (completeD 2) [0, 1] :=
  ⟨by simp, isPath_pair.2 (by decide), 1, 0, rfl, rfl, by decide⟩

/-- `completeD 2` is the `2`-cycle `0 ⇄ 1`. -/
theorem completeD_two_arcs : (completeD 2).arcs = {(0, 1), (1, 0)} := by decide

/-- `cycleD 2` is the `2`-cycle `0 ⇄ 1`, and `cycleD 3` the directed triangle `0 → 1 → 2 → 0`. -/
theorem cycleD_two_arcs : (cycleD 2).arcs = {(0, 1), (1, 0)} := by decide

theorem cycleD_three_arcs : (cycleD 3).arcs = {(0, 1), (1, 2), (2, 0)} := by decide

end SmallProps

/-! ### Directed treewidth: the infimum is a minimum -/

section DTW

variable {V : Type} [DecidableEq V]

/-- `pointD` (one vertex, no arc) is an arborescence with root `0`. -/
theorem isArborescence_pointD : IsArborescence pointD 0 := by
  have hbot : underlyingGraph pointD = ⊥ := by
    ext a b
    rw [underlyingGraph, SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false]
    simp [pointD]
  refine ⟨by simp [pointD], ?_, by simp [pointD], ?_⟩
  · rw [hbot]
    have hne : Nonempty (pointD.verts) := ⟨⟨0, by simp [pointD]⟩⟩
    refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun a b => ?_, hne⟩, SimpleGraph.isAcyclic_bot⟩
    have ha := a.2; have hb := b.2
    simp only [pointD, Finset.mem_singleton] at ha hb
    have : a = b := Subtype.ext (ha.trans hb.symm)
    subst this; rfl
  · intro y hy
    simp only [pointD, Finset.mem_singleton] at hy
    subst hy
    exact LibCopy.Reachable.refl (by simp [pointD])

/-- Every digraph with a vertex has the arboreal decomposition with the single node `0`, whose set
`Ω_0` is `V(D)`. -/
theorem isArborealDecomp_point (D : Digraph V) (hD : D.verts.Nonempty) :
    IsArborealDecomp D pointD (fun _ => ∅) (fun _ => D.verts) := by
  refine ⟨⟨0, isArborescence_pointD⟩, by simp [pointD], fun _ _ => ⟨hD, subset_rfl⟩, ?_, ?_, ?_⟩
  · intro y hy y' hy' hne
    simp only [pointD, Finset.mem_singleton] at hy hy'
    exact absurd (hy.trans hy'.symm) hne
  · intro v hv; exact ⟨0, by simp [pointD], hv⟩
  · intro e he; simp [pointD] at he

/-- The one-node decomposition has width `|V(D)| - 1`. -/
theorem decompWidth_point (D : Digraph V) :
    decompWidth pointD (fun _ => (∅ : Finset V)) (fun _ => D.verts) = (D.verts.card : ℤ) - 1 := by
  simp [decompWidth, pointD]

/-- An arborescence has a vertex (its root). -/
theorem IsArborealDecomp.exists_mem {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V}
    {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) : ∃ r, r ∈ Y.verts :=
  let ⟨r, hr⟩ := h.1; ⟨r, hr.2.2.1⟩

/-- A digraph with an arboreal decomposition has a vertex. -/
theorem IsArborealDecomp.verts_nonempty {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V}
    {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) : D.verts.Nonempty := by
  obtain ⟨r, hr⟩ := IsArborealDecomp.exists_mem h
  obtain ⟨v, hv⟩ := (h.2.2.1 r hr).1
  exact ⟨v, (h.2.2.1 r hr).2 hv⟩

/-- A digraph without vertices has no arboreal decomposition. -/
theorem not_isArborealDecomp_of_verts_eq_empty {D : Digraph V} (hD : D.verts = ∅) (Y : Digraph ℕ)
    (Θ : ℕ × ℕ → Finset V) (Ω : ℕ → Finset V) : ¬ IsArborealDecomp D Y Θ Ω := fun h => by
  have := IsArborealDecomp.verts_nonempty h
  rw [hD] at this
  exact Finset.not_nonempty_empty this

/-- In an arboreal decomposition, the maximum in the width is at least `1`. -/
theorem IsArborealDecomp.one_le_sup {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V}
    {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) :
    1 ≤ Y.verts.sup (fun y => (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) := by
  obtain ⟨r, hr⟩ := IsArborealDecomp.exists_mem h
  refine le_trans ?_ (Finset.le_sup hr)
  have hne : (Ω r ∪ (Y.arcs.filter (fun e => e.1 = r ∨ e.2 = r)).biUnion Θ).Nonempty :=
    (h.2.2.1 r hr).1.mono Finset.subset_union_left
  exact Nat.one_le_iff_ne_zero.2 (Finset.card_ne_zero.2 hne)

/-- Every arboreal decomposition has width at least `0`. -/
theorem IsArborealDecomp.decompWidth_nonneg {D : Digraph V} {Y : Digraph ℕ}
    {Θ : ℕ × ℕ → Finset V} {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) :
    0 ≤ decompWidth Y Θ Ω := by
  have := IsArborealDecomp.one_le_sup h
  unfold decompWidth
  omega

/-- The set of widths whose infimum is `dtw D` is bounded below by `0`. -/
theorem bddBelow_widths (D : Digraph V) :
    BddBelow {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k} :=
  ⟨0, by rintro k ⟨Y, Θ, Ω, h, rfl⟩; exact IsArborealDecomp.decompWidth_nonneg h⟩

/-- The set of widths whose infimum is `dtw D` is non-empty if `D` has a vertex. -/
theorem nonempty_widths {D : Digraph V} (hD : D.verts.Nonempty) :
    {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k}.Nonempty :=
  ⟨_, pointD, fun _ => ∅, fun _ => D.verts, isArborealDecomp_point D hD, rfl⟩

/-- `dtw D = -1` for a digraph without vertices. -/
theorem dtw_of_verts_eq_empty {D : Digraph V} (hD : D.verts = ∅) : dtw D = -1 := by
  simp [dtw, hD]

/-- For a digraph with a vertex, `dtw D` is the infimum of the widths. -/
theorem dtw_of_verts_nonempty {D : Digraph V} (hD : D.verts.Nonempty) :
    dtw D = sInf {k : ℤ | ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = k} := by
  simp [dtw, Finset.nonempty_iff_ne_empty.1 hD]

/-- `dtw D` is attained: a digraph with a vertex has an arboreal decomposition of width `dtw D`. -/
theorem exists_decomp_width_eq_dtw {D : Digraph V} (hD : D.verts.Nonempty) :
    ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = dtw D := by
  rw [dtw_of_verts_nonempty hD]
  exact Int.csInf_mem (nonempty_widths hD) (bddBelow_widths D)

/-- `dtw D` is at most the width of every arboreal decomposition of `D`. -/
theorem dtw_le_decompWidth {D : Digraph V} {Y : Digraph ℕ} {Θ : ℕ × ℕ → Finset V}
    {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) : dtw D ≤ decompWidth Y Θ Ω := by
  rw [dtw_of_verts_nonempty (IsArborealDecomp.verts_nonempty h)]
  exact csInf_le (bddBelow_widths D) ⟨Y, Θ, Ω, h, rfl⟩

/-- For a digraph with a vertex: `k ≤ dtw D` iff every arboreal decomposition has width `≥ k`. -/
theorem le_dtw_iff {D : Digraph V} (hD : D.verts.Nonempty) (k : ℤ) :
    k ≤ dtw D ↔ ∀ Y Θ Ω, IsArborealDecomp D Y Θ Ω → k ≤ decompWidth Y Θ Ω := by
  constructor
  · intro hk Y Θ Ω h; exact hk.trans (dtw_le_decompWidth h)
  · intro hk
    rw [dtw_of_verts_nonempty hD]
    exact le_csInf (nonempty_widths hD) (by rintro _ ⟨Y, Θ, Ω, h, rfl⟩; exact hk Y Θ Ω h)

/-- `dtw D ≥ 0` for a digraph with a vertex. -/
theorem dtw_nonneg {D : Digraph V} (hD : D.verts.Nonempty) : 0 ≤ dtw D := by
  obtain ⟨Y, Θ, Ω, h, hw⟩ := exists_decomp_width_eq_dtw hD
  rw [← hw]; exact IsArborealDecomp.decompWidth_nonneg h

/-- `dtw D ≥ -1` for every digraph. -/
theorem neg_one_le_dtw (D : Digraph V) : -1 ≤ dtw D := by
  rcases D.verts.eq_empty_or_nonempty with hD | hD
  · rw [dtw_of_verts_eq_empty hD]
  · have := dtw_nonneg hD; omega

/-- `dtw D ≤ |V(D)| - 1` for every digraph (the one-node decomposition). -/
theorem dtw_le_card_sub_one (D : Digraph V) : dtw D ≤ (D.verts.card : ℤ) - 1 := by
  rcases D.verts.eq_empty_or_nonempty with hD | hD
  · rw [dtw_of_verts_eq_empty hD, hD]; simp
  · rw [← decompWidth_point D]; exact dtw_le_decompWidth (isArborealDecomp_point D hD)

/-- `dtw D = -1` iff `D` has no vertex. -/
theorem dtw_eq_neg_one_iff (D : Digraph V) : dtw D = -1 ↔ D.verts = ∅ := by
  constructor
  · intro h
    by_contra hD
    have := dtw_nonneg (Finset.nonempty_iff_ne_empty.2 hD)
    omega
  · exact dtw_of_verts_eq_empty

end DTW

/-- `dtw` of the digraph without vertices is `-1`. -/
theorem dtw_emptyD : dtw emptyD = -1 := dtw_of_verts_eq_empty rfl

/-- `dtw` of a single vertex is `0`. -/
theorem dtw_pointD : dtw pointD = 0 := by
  have h1 := dtw_le_card_sub_one pointD
  have h2 := dtw_nonneg (D := pointD) ⟨0, by simp⟩
  simp at h1
  omega

/-! ### Large directed treewidth: the bidirected complete digraph

The argument (as for the directed tree-decompositions of [HKMM26b] in `Paper.Checks.Intro`): call an
arc `e` of `Y` *downward* if every vertex of `D` in the union `A_e` of the sets `Ω_y` below `e` lies in
`Θ_e`. For an arc `e` that is not downward, every vertex outside `A_e` lies in `Θ_e`: otherwise a vertex
`a ∈ A_e ∖ Θ_e` and a vertex `b ∉ A_e ∪ Θ_e` give the walk `a, b, a` of `D - Θ_e`, which starts and ends in
`A_e` and leaves `Θ_e ∪ A_e`. If some arc is not downward, take one `e = (s, t)` with the smallest subtree
below it: every arc `(t, c)` is downward, so the vertices of `A_e` lie in `Ω_t` or in some `Θ_{(t,c)}`,
and the others lie in `Θ_e`. Otherwise every vertex lies in `Ω_r` or in `Θ_{(r,c)}` for the root `r`.
In both cases one node sees all `n` vertices, so the width is at least `n - 1`. -/

section Complete

variable {V : Type} [DecidableEq V]

/-- In a digraph `Y`, a vertex `y ≠ t` reachable from `t` is reachable from an out-neighbour of `t`. -/
theorem exists_child_of_reachable {Y : Digraph ℕ} {t y : ℕ} (h : Reachable Y t y) (hne : y ≠ t) :
    ∃ c, (t, c) ∈ Y.arcs ∧ Reachable Y c y := by
  obtain ⟨Q, hQ, hs, he⟩ := h
  rw [StartsAt.eq_cons hs] at hQ he
  cases hrest : Q.tail with
  | nil => rw [hrest] at he; exact absurd (endsAt_singleton.1 he).symm hne
  | cons c rest =>
    rw [hrest] at hQ he
    have hW := hQ.1
    rw [isWalk_cons_cons] at hW
    exact ⟨c, hW.1, LibCopy.IsWalk.reachable hW.2 (by simp) ((endsAt_cons_of_ne_nil (by simp)).1 he)⟩

/-- A walk of `Y` none of whose arcs joins `t` and `c` (in either direction) gives a walk of the
underlying graph of `Y` minus the edge `tc`. -/
theorem reachable_underlying_of_walk {Y : Digraph ℕ} {t c : ℕ} (ht : t ∈ Y.verts)
    (hc : c ∈ Y.verts) :
    ∀ (W : List ℕ) (a b : ℕ) (ha : a ∈ Y.verts) (hb : b ∈ Y.verts), IsWalk Y W → StartsAt W a →
      EndsAt W b → (∀ e ∈ listArcs W, e ≠ (t, c) ∧ e ≠ (c, t)) →
      ((underlyingGraph Y).deleteEdges {s(⟨t, ht⟩, ⟨c, hc⟩)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | [], _, _, _, _, h, _, _, _ => absurd rfl h.1
  | [w], a, b, ha, hb, _, hs, he, _ => by
    have h1 : w = a := startsAt_cons.1 hs
    have h2 : w = b := endsAt_singleton.1 he
    subst h1; subst h2; rfl
  | w :: w' :: W, a, b, ha, hb, hW, hs, he, harcs => by
    have h1 : w = a := startsAt_cons.1 hs
    subst h1
    rw [isWalk_cons_cons] at hW
    have hw' : w' ∈ Y.verts := IsWalk.mem_verts hW.2 (by simp)
    have ih := reachable_underlying_of_walk ht hc (w' :: W) w' b hw' hb hW.2 (by simp)
      ((endsAt_cons_cons).1 he) (fun e he' => harcs e (by rw [listArcs_cons_cons]; simp [he']))
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
    rw [SimpleGraph.deleteEdges_adj]
    have hne := harcs (w, w') (by rw [listArcs_cons_cons]; simp)
    refine ⟨?_, ?_⟩
    · rw [underlyingGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h => Y.loopless _ hW.1 (congrArg Subtype.val h), Or.inl hW.1⟩
    · rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · simp only [Subtype.mk.injEq] at h1 h2
        exact hne.1 (by rw [h1, h2])
      · simp only [Subtype.mk.injEq] at h1 h2
        exact hne.2 (by rw [h1, h2])

/-- In an arborescence, the tail of an arc is not reachable from its head. -/
theorem not_reachable_of_arc {Y : Digraph ℕ} {r t c : ℕ} (hY : IsArborescence Y r)
    (htc : (t, c) ∈ Y.arcs) : ¬ Reachable Y c t := by
  rintro ⟨Q, hQ, hs, he⟩
  have ht : t ∈ Y.verts := (Y.arcs_sub _ htc).1
  have hc : c ∈ Y.verts := (Y.arcs_sub _ htc).2
  have hadj : (underlyingGraph Y).Adj ⟨t, ht⟩ ⟨c, hc⟩ := by
    rw [underlyingGraph, SimpleGraph.fromRel_adj]
    exact ⟨fun h => Y.loopless _ htc (congrArg Subtype.val h), Or.inl htc⟩
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hY.2.1.isAcyclic hadj
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  refine SimpleGraph.Reachable.symm (reachable_underlying_of_walk ht hc Q c t hc ht hQ.1 hs he ?_)
  intro e he'
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [StartsAt.eq_cons hs, mem_listArcs] at he'
    rcases List.infix_cons_iff.1 he' with hp | hi
    · obtain ⟨u, hu⟩ := hp
      simp only [List.cons_append, List.cons.injEq] at hu
      exact Y.loopless _ htc hu.1
    · have hnd := hQ.2
      rw [StartsAt.eq_cons hs, List.nodup_cons] at hnd
      exact hnd.1 (hi.subset (by simp))
  · rintro rfl
    exact hY.1 _ htc (IsPath.mem_arcs hQ he')

/-- If any two distinct vertices of `D` are joined by an arc (in both directions), then every
arboreal decomposition of `D` has width at least `|V(D)| - 1`. -/
theorem decompWidth_ge_of_complete {D : Digraph V}
    (hK : ∀ a ∈ D.verts, ∀ b ∈ D.verts, a ≠ b → (a, b) ∈ D.arcs) {Y : Digraph ℕ}
    {Θ : ℕ × ℕ → Finset V} {Ω : ℕ → Finset V} (h : IsArborealDecomp D Y Θ Ω) :
    (D.verts.card : ℤ) - 1 ≤ decompWidth Y Θ Ω := by
  obtain ⟨⟨r, harb⟩, -, -, -, hcov, hnorm⟩ := h
  -- it suffices to find a node `t` with `V(D) ⊆ Ω_t ∪ ⋃_{e ∼ t} Θ_e`
  suffices hs : ∃ t ∈ Y.verts, ∀ x ∈ D.verts,
      x ∈ Ω t ∪ (Y.arcs.filter (fun e => e.1 = t ∨ e.2 = t)).biUnion Θ by
    obtain ⟨t, ht, hsub⟩ := hs
    have h1 := Finset.card_le_card (show D.verts ⊆ _ from hsub)
    have h2 : (Ω t ∪ (Y.arcs.filter (fun e => e.1 = t ∨ e.2 = t)).biUnion Θ).card ≤
        Y.verts.sup (fun y => (Ω y ∪ (Y.arcs.filter (fun e => e.1 = y ∨ e.2 = y)).biUnion Θ).card) := by
      apply Finset.le_sup ht
    unfold decompWidth
    omega
  have hmemΓ : ∀ t x e, e ∈ Y.arcs → (e.1 = t ∨ e.2 = t) → x ∈ Θ e →
      x ∈ Ω t ∪ (Y.arcs.filter (fun e => e.1 = t ∨ e.2 = t)).biUnion Θ := by
    intro t x e he hinc hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨he, hinc⟩, hx⟩)
  -- for every arc `e` that is not downward, every vertex outside `A_e` lies in `Θ_e`
  have hF1 : ∀ e ∈ Y.arcs, ¬ (∀ a ∈ D.verts, a ∈ (subtreeBelow Y e).biUnion Ω → a ∈ Θ e) →
      ∀ b ∈ D.verts, b ∉ (subtreeBelow Y e).biUnion Ω → b ∈ Θ e := by
    intro e he hdown b hb hbA
    by_contra hbΘ
    simp only [not_forall] at hdown
    obtain ⟨a, ha, haA, haΘ⟩ := hdown
    have hab : a ≠ b := by rintro rfl; exact hbA haA
    have hW : IsWalk (D.deleteVerts (Θ e)) [a, b, a] := by
      rw [isWalk_deleteVerts_iff]
      refine ⟨?_, ?_⟩
      · rw [isWalk_cons_cons, isWalk_pair]
        exact ⟨hK a ha b hb hab, hK b hb a ha hab.symm⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
    have hmem := (hnorm e he).2 [a, b, a] hW ⟨a, haA, rfl⟩ ⟨a, haA, rfl⟩ b (by simp)
    rcases Finset.mem_union.1 hmem with h' | h'
    · exact hbΘ h'
    · exact hbA h'
  classical
  have hsubmem : ∀ e y, y ∈ subtreeBelow Y e ↔ y ∈ Y.verts ∧ Reachable Y e.2 y := by
    intro e y; unfold subtreeBelow; exact Finset.mem_filter
  by_cases hDn : (Y.arcs.filter (fun e => ¬ ∀ a ∈ D.verts,
      a ∈ (subtreeBelow Y e).biUnion Ω → a ∈ Θ e)).Nonempty
  · -- a lowest arc `e = (s, t)` that is not downward: then `V(D) ⊆ Γ(t)`
    obtain ⟨e, heDn, hmin⟩ := Finset.exists_min_image _ (fun e => (subtreeBelow Y e).card) hDn
    obtain ⟨he, hedown⟩ := Finset.mem_filter.1 heDn
    refine ⟨e.2, (Y.arcs_sub e he).2, fun x hx => ?_⟩
    by_cases hxA : x ∈ (subtreeBelow Y e).biUnion Ω
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 hxA
      obtain ⟨hyY, hyr⟩ := (hsubmem e y).1 hy
      by_cases hyt : y = e.2
      · subst hyt; exact Finset.mem_union_left _ hxy
      obtain ⟨c, htc, hcy⟩ := exists_child_of_reachable hyr hyt
      have hxA' : x ∈ (subtreeBelow Y (e.2, c)).biUnion Ω :=
        Finset.mem_biUnion.2 ⟨y, (hsubmem _ y).2 ⟨hyY, hcy⟩, hxy⟩
      by_cases hdown' : ∀ a ∈ D.verts, a ∈ (subtreeBelow Y (e.2, c)).biUnion Ω → a ∈ Θ (e.2, c)
      · exact hmemΓ _ x (e.2, c) htc (Or.inl rfl) (hdown' x hx hxA')
      · have hle := hmin (e.2, c) (Finset.mem_filter.2 ⟨htc, hdown'⟩)
        have hss : subtreeBelow Y (e.2, c) ⊂ subtreeBelow Y e := by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun heq => ?_⟩
          · obtain ⟨hzY, hzr⟩ := (hsubmem _ z).1 hz
            exact (hsubmem e z).2 ⟨hzY, LibCopy.Reachable.arc_trans htc hzr⟩
          · have hte : e.2 ∈ subtreeBelow Y e :=
              (hsubmem e e.2).2 ⟨(Y.arcs_sub e he).2, LibCopy.Reachable.refl (Y.arcs_sub e he).2⟩
            rw [← heq] at hte
            exact not_reachable_of_arc harb htc ((hsubmem _ _).1 hte).2
        exact absurd (Finset.card_lt_card hss) (not_lt.2 hle)
    · exact hmemΓ _ x e he (Or.inr rfl) (hF1 e he hedown x hx hxA)
  · -- every arc is downward: `V(D) ⊆ Γ(r)` for the root `r`
    refine ⟨r, harb.2.2.1, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    by_cases hyr : y = r
    · subst hyr; exact Finset.mem_union_left _ hxy
    obtain ⟨c, hrc, hcy⟩ := exists_child_of_reachable (harb.2.2.2 y hy) hyr
    have hnd : ∀ a ∈ D.verts, a ∈ (subtreeBelow Y (r, c)).biUnion Ω → a ∈ Θ (r, c) := by
      by_contra hcon
      exact hDn ⟨(r, c), Finset.mem_filter.2 ⟨hrc, hcon⟩⟩
    exact hmemΓ _ x (r, c) hrc (Or.inl rfl)
      (hnd x hx (Finset.mem_biUnion.2 ⟨y, (hsubmem _ y).2 ⟨hy, hcy⟩, hxy⟩))

/-- A digraph in which any two distinct vertices are joined by arcs in both directions has
directed treewidth `|V(D)| - 1`. -/
theorem dtw_of_complete {D : Digraph V}
    (hK : ∀ a ∈ D.verts, ∀ b ∈ D.verts, a ≠ b → (a, b) ∈ D.arcs) :
    dtw D = (D.verts.card : ℤ) - 1 := by
  refine le_antisymm (dtw_le_card_sub_one D) ?_
  rcases D.verts.eq_empty_or_nonempty with hD | hD
  · rw [dtw_of_verts_eq_empty hD, hD]; simp
  · exact (le_dtw_iff hD _).2 (fun Y Θ Ω h => decompWidth_ge_of_complete hK h)

end Complete

/-- The bidirected complete digraph on `n` vertices has directed treewidth `n - 1`. -/
theorem dtw_completeD (n : ℕ) : dtw (completeD n) = (n : ℤ) - 1 := by
  rw [dtw_of_complete (fun a _ b _ hab => mem_completeD_arcs.2 hab), completeD_card_verts]

/-- Witness for hypotheses of the form `dtw(D) ≥ t`: `completeD (t + 1)` has directed treewidth `t`. -/
theorem dtw_completeD_succ (t : ℕ) : dtw (completeD (t + 1)) = t := by
  rw [dtw_completeD]; push_cast; omega

/-- For every integer `t` there is a digraph of directed treewidth at least `t`: `completeD (t + 1)`
for `t ≥ 0`. -/
theorem le_dtw_completeD (t : ℕ) : (t : ℤ) ≤ dtw (completeD (t + 1)) := (dtw_completeD_succ t).ge

/-- For every integer `t` there is a digraph (on a type `Fin n`) of directed treewidth at least `t`. -/
theorem exists_dtw_ge (t : ℤ) : ∃ n, t ≤ dtw (completeD n) :=
  ⟨t.toNat + 1, by rw [dtw_completeD]; push_cast; omega⟩

/-- The bidirected `2`-cycle `completeD 2` has directed treewidth `1`. -/
theorem dtw_completeD_two : dtw (completeD 2) = 1 := by rw [dtw_completeD]; omega

/-! ### Linkages of two-vertex paths, complete bipartite clusters -/

section Pairs

variable {V : Type} [DecidableEq V]

/-- The complete bipartite digraph from `X` to `Y` (disjoint): vertices `X ∪ Y`, arcs `X × Y`. -/
def bipD (X Y : Finset V) (h : Disjoint X Y) : Digraph V where
  verts := X ∪ Y
  arcs := X ×ˢ Y
  arcs_sub := fun _ he => ⟨Finset.mem_union_left _ (Finset.mem_product.1 he).1,
    Finset.mem_union_right _ (Finset.mem_product.1 he).2⟩
  loopless := fun _ he heq =>
    Finset.disjoint_left.1 h (Finset.mem_product.1 he).1 (heq ▸ (Finset.mem_product.1 he).2)

@[simp] theorem bipD_verts (X Y : Finset V) (h : Disjoint X Y) : (bipD X Y h).verts = X ∪ Y := rfl
@[simp] theorem bipD_arcs (X Y : Finset V) (h : Disjoint X Y) : (bipD X Y h).arcs = X ×ˢ Y := rfl

/-- The two-vertex paths `[f i, g i]` (`i ∈ s`) form an `X`-`Y`-linkage if the arcs `(f i, g i)` exist,
`f` and `g` are injective on `s`, no `f i` equals a `g j`, `f i ∈ X` and `g i ∈ Y`. -/
theorem isXYLinkage_pairs {ι : Type} {D : Digraph V} {X Y : Finset V} (s : Finset ι) (f g : ι → V)
    (hf : Set.InjOn f s) (hg : Set.InjOn g s) (hfg : ∀ i ∈ s, ∀ j ∈ s, f i ≠ g j)
    (harc : ∀ i ∈ s, (f i, g i) ∈ D.arcs) (hX : ∀ i ∈ s, f i ∈ X) (hY : ∀ i ∈ s, g i ∈ Y) :
    IsXYLinkage D X Y (s.image (fun i => [f i, g i])) := by
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_pair.2 (harc i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h' | h'
    · exact hij (hf hi hj h')
    · exact hfg i hi j hj h'
    · exact hfg j hj i hi h'.symm
    · exact hij (hg hi hj h')
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨f i, hX i hi, rfl⟩, ⟨g i, hY i hi, rfl⟩⟩

/-- The linkage of two-vertex paths `[f i, g i]` has `|s|` paths if `f` is injective on `s`. -/
theorem card_pairs {ι : Type} (s : Finset ι) (f g : ι → V) (hf : Set.InjOn f s) :
    (s.image (fun i => [f i, g i])).card = s.card :=
  Finset.card_image_of_injOn (fun _ hi _ hj h => hf hi hj (List.cons.inj h).1)

/-- If every vertex of `X` has an arc to every vertex of the disjoint set `Y`, then `X` is well-linked
to `Y` (by two-vertex paths). -/
theorem wellLinkedTo_of_forall_arcs {D : Digraph V} {X Y : Finset V} (hXY : Disjoint X Y)
    (hK : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ D.arcs) : WellLinkedTo D X Y := by
  intro X' hX' Y' hY' hc
  let e := Finset.equivOfCardEq hc
  refine ⟨X'.attach.image (fun x => [x.1, (e x).1]), ?_, ?_⟩
  · refine isXYLinkage_pairs X'.attach (fun x => x.1) (fun x => (e x).1)
      (fun x _ y _ h => Subtype.ext h) (fun x _ y _ h => e.injective (Subtype.ext h))
      (fun x _ y _ h => Finset.disjoint_left.1 hXY (hX' x.2) (h ▸ hY' (e y).2))
      (fun x _ => hK _ (hX' x.2) _ (hY' (e x).2)) (fun x _ => x.2) (fun x _ => (e x).2)
  · rw [card_pairs _ _ _ (fun x _ y _ h => Subtype.ext h), Finset.card_attach]

/-- The complete bipartite digraph from `X` to `Y`: `X` is well-linked to `Y`. -/
theorem wellLinkedTo_bipD (X Y : Finset V) (h : Disjoint X Y) : WellLinkedTo (bipD X Y h) X Y :=
  wellLinkedTo_of_forall_arcs h (fun _ hx _ hy => Finset.mem_product.2 ⟨hx, hy⟩)

/-- Monotonicity of paths of well-linked sets under taking supergraphs. -/
theorem isWLPath_mono {D D' : Digraph V} (hD : D.IsSubgraph D') {p : WLData V} {w a b : ℕ}
    (h : IsWLPath D p w a b) : IsWLPath D' p w a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, fun i hi hi' => IsSubgraph.trans (h3 i hi hi') hD, h4, h5, h6, fun i hi hi' => ?_⟩
  obtain ⟨hl, hc, hQ⟩ := h7 i hi hi'
  exact ⟨IsXYLinkage.mono hD hl, hc, hQ⟩

/-- Monotonicity of cycles of well-linked sets under taking supergraphs. -/
theorem isWLCycle_mono {D D' : Digraph V} (hD : D.IsSubgraph D') {p : WLData V} {w ℓ : ℕ}
    (h : IsWLCycle D p w ℓ) : IsWLCycle D' p w ℓ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, isWLPath_mono hD h2, IsXYLinkage.mono hD h3, h4, h5⟩

/-- A path of well-linked sets depends only on the clusters and interfaces with indices in `[a, b]`
and on the linkages with indices in `[a, b)`. -/
theorem isWLPath_congr {D : Digraph V} {p p' : WLData V} {w a b : ℕ}
    (hS : ∀ i, a ≤ i → i ≤ b → p'.S i = p.S i) (hA : ∀ i, a ≤ i → i ≤ b → p'.A i = p.A i)
    (hB : ∀ i, a ≤ i → i ≤ b → p'.B i = p.B i) (hP : ∀ i, a ≤ i → i < b → p'.P i = p.P i)
    (h : IsWLPath D p w a b) : IsWLPath D p' w a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, fun i hi hi' => ?_, fun i j hi hi' hj hj' hij => ?_, fun i hi hi' => ?_,
    fun i j hi hi' hj hj' hij => ?_, fun i hi hi' => ?_⟩
  · rw [hS i hi hi']; exact h3 i hi hi'
  · rw [hS i hi hi', hS j hj hj']; exact h4 i j hi hi' hj hj' hij
  · rw [hS i hi hi', hA i hi hi', hB i hi hi']; exact h5 i hi hi'
  · rw [hP i hi hi', hP j hj hj']; exact h6 i j hi hi' hj hj' hij
  · rw [hP i hi hi', hB i hi hi'.le, hA (i + 1) (by omega) hi', hS i hi hi'.le,
      hS (i + 1) (by omega) hi']
    obtain ⟨hl, hc, hQ⟩ := h7 i hi hi'
    refine ⟨hl, hc, fun Q hQ' => ?_⟩
    obtain ⟨q1, q2, q3⟩ := hQ Q hQ'
    exact ⟨q1, q2, fun k hk hk' hk1 hk2 => by rw [hS k hk hk']; exact q3 k hk hk' hk1 hk2⟩

end Pairs

/-! ### Paths and cycles of well-linked sets of every width and length

The vertices are triples `(i, false, j)` (`a_{i,j}`, forming `A_i`) and `(i, true, j)` (`b_{i,j}`,
forming `B_i`), for `j < w`. The cluster `S_i` is the complete bipartite digraph from `A_i` to `B_i`,
and the linkage `𝓟_i` consists of the arcs `b_{i,j} → a_{i+1,j}`. With all arcs from `B_ℓ` to `A_0`
added, this is the digraph `H(w, ℓ)` of `def:Hwl` with identity bijections. -/

section WL

/-- The vertex type of the instances: `(i, false, j)` is `a_{i,j}`, `(i, true, j)` is `b_{i,j}`. -/
abbrev WV := ℕ × Bool × ℕ

/-- `A_i = {a_{i,j} | j < w}`. -/
def wlA (w i : ℕ) : Finset WV := (Finset.range w).image (fun j => (i, false, j))

/-- `B_i = {b_{i,j} | j < w}`. -/
def wlB (w i : ℕ) : Finset WV := (Finset.range w).image (fun j => (i, true, j))

@[simp] theorem mem_wlA {w i a c : ℕ} {b : Bool} : (a, b, c) ∈ wlA w i ↔ a = i ∧ b = false ∧ c < w := by
  simp only [wlA, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hj⟩
  · rintro ⟨rfl, rfl, hc⟩; exact ⟨c, hc, rfl, rfl, rfl⟩

@[simp] theorem mem_wlB {w i a c : ℕ} {b : Bool} : (a, b, c) ∈ wlB w i ↔ a = i ∧ b = true ∧ c < w := by
  simp only [wlB, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hj⟩
  · rintro ⟨rfl, rfl, hc⟩; exact ⟨c, hc, rfl, rfl, rfl⟩

theorem card_wlA (w i : ℕ) : (wlA w i).card = w := by
  rw [wlA, Finset.card_image_of_injective _ (fun j j' h => by simpa using h), Finset.card_range]

theorem card_wlB (w i : ℕ) : (wlB w i).card = w := by
  rw [wlB, Finset.card_image_of_injective _ (fun j j' h => by simpa using h), Finset.card_range]

theorem disjoint_wlA_wlB (w i i' : ℕ) : Disjoint (wlA w i) (wlB w i') := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b, c⟩ h h'
  rw [mem_wlA] at h; rw [mem_wlB] at h'
  rw [h.2.1] at h'; exact absurd h'.2.1 (by decide)

/-- The cluster `S_i`: all arcs from `A_i` to `B_i`. -/
def wlCluster (w i : ℕ) : Digraph WV := bipD (wlA w i) (wlB w i) (disjoint_wlA_wlB w i i)

theorem mem_wlCluster_verts {w i a c : ℕ} {b : Bool} :
    (a, b, c) ∈ (wlCluster w i).verts ↔ a = i ∧ c < w := by
  cases b <;> simp [wlCluster]

/-- The joining linkage `𝓟_i`: the paths `b_{i,j} a_{i+1,j}`. -/
def wlJoin (w i : ℕ) : Finset (List WV) :=
  (Finset.range w).image (fun j => [(i, true, j), (i + 1, false, j)])

/-- The return linkage of the cycle instance, from `B_i` to `A_0`: the paths `b_{i,j} a_{0,j}`. -/
def wlRet (w i : ℕ) : Finset (List WV) :=
  (Finset.range w).image (fun j => [(i, true, j), (0, false, j)])

/-- The data of the path instance: clusters `wlCluster w i`, interfaces `A_i`, `B_i`, linkages
`wlJoin w i`. -/
def wlData (w : ℕ) : WLData WV := ⟨wlCluster w, wlA w, wlB w, wlJoin w⟩

/-- The data of the cycle instance of length `ℓ`: as `wlData`, with the return linkage `wlRet w (ℓ-1)`
at the index `ℓ - 1`. -/
def wlCycleData (w ℓ : ℕ) : WLData WV :=
  ⟨wlCluster w, wlA w, wlB w, fun i => if i + 1 = ℓ then wlRet w i else wlJoin w i⟩

/-- The arcs of the path instance: the cluster arcs `a_{i,j} → b_{i,j'}` (`i ≤ ℓ`) and the joining arcs
`b_{i,j} → a_{i+1,j}` (`i < ℓ`). -/
def wlPathArcs (w ℓ : ℕ) : Finset (WV × WV) :=
  (Finset.range (ℓ + 1)).biUnion (fun i => wlA w i ×ˢ wlB w i) ∪
    (Finset.range ℓ ×ˢ Finset.range w).image (fun t => ((t.1, true, t.2), (t.1 + 1, false, t.2)))

theorem mem_HwlVerts {w ℓ a c : ℕ} {b : Bool} : (a, b, c) ∈ HwlVerts w ℓ ↔ a ≤ ℓ ∧ c < w := by
  simp [HwlVerts]

theorem mem_wlPathArcs {w ℓ a c a' c' : ℕ} {b b' : Bool} :
    ((a, b, c), (a', b', c')) ∈ wlPathArcs w ℓ ↔
      (a ≤ ℓ ∧ a' = a ∧ b = false ∧ b' = true ∧ c < w ∧ c' < w) ∨
      (a < ℓ ∧ a' = a + 1 ∧ b = true ∧ b' = false ∧ c < w ∧ c' = c) := by
  simp only [wlPathArcs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    mem_wlA, mem_wlB, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (⟨i, hi, ⟨rfl, rfl, hc⟩, ⟨rfl, rfl, hc'⟩⟩ |
      ⟨i, j, ⟨hi, hj⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩)
    · exact Or.inl ⟨by omega, rfl, rfl, rfl, hc, hc'⟩
    · exact Or.inr ⟨hi, rfl, rfl, rfl, hj, rfl⟩
  · rintro (⟨ha, rfl, rfl, rfl, hc, hc'⟩ | ⟨ha, rfl, rfl, rfl, hc, rfl⟩)
    · exact Or.inl ⟨_, Nat.lt_succ_of_le ha, ⟨rfl, rfl, hc⟩, ⟨rfl, rfl, hc'⟩⟩
    · exact Or.inr ⟨_, _, ⟨ha, hc⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- The digraph of the path instance (`H(w, ℓ)` without the arcs from `B_ℓ` to `A_0`). -/
def wlPathD (w ℓ : ℕ) : Digraph WV where
  verts := HwlVerts w ℓ
  arcs := wlPathArcs w ℓ
  arcs_sub := by
    rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ he
    rw [mem_wlPathArcs] at he
    simp only [mem_HwlVerts]
    omega
  loopless := by
    rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ he
    rw [mem_wlPathArcs] at he
    rcases he with ⟨-, -, rfl, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp

/-- The arcs of the cycle instance of length `ℓ`: those of `wlPathD w (ℓ - 1)` and the return arcs
`b_{ℓ-1,j} → a_{0,j}`. -/
def wlCycleArcs (w ℓ : ℕ) : Finset (WV × WV) :=
  wlPathArcs w (ℓ - 1) ∪ (Finset.range w).image (fun j => ((ℓ - 1, true, j), (0, false, j)))

/-- The digraph of the cycle instance of length `ℓ ≥ 1`. -/
def wlCycleD (w ℓ : ℕ) : Digraph WV where
  verts := HwlVerts w (ℓ - 1)
  arcs := wlCycleArcs w ℓ
  arcs_sub := by
    rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ he
    simp only [wlCycleArcs, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq] at he
    simp only [mem_HwlVerts]
    rcases he with he | ⟨j, hj, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    · rw [mem_wlPathArcs] at he; omega
    · omega
  loopless := by
    rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ he
    simp only [wlCycleArcs, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq] at he
    rcases he with he | ⟨j, hj, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    · rw [mem_wlPathArcs] at he
      rcases he with ⟨-, -, rfl, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp
    · simp

theorem wlCluster_isSubgraph_wlPathD {w ℓ i : ℕ} (hi : i ≤ ℓ) :
    (wlCluster w i).IsSubgraph (wlPathD w ℓ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩ h
    rw [mem_wlCluster_verts] at h
    show (a, b, c) ∈ HwlVerts w ℓ
    rw [mem_HwlVerts]; omega
  · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h
    simp only [wlCluster, bipD_arcs, Finset.mem_product, mem_wlA, mem_wlB] at h
    show _ ∈ wlPathArcs w ℓ
    rw [mem_wlPathArcs]
    obtain ⟨⟨rfl, rfl, hc⟩, ⟨rfl, rfl, hc'⟩⟩ := h
    exact Or.inl ⟨hi, rfl, rfl, rfl, hc, hc'⟩

theorem vDisjoint_wlCluster {w i i' : ℕ} (h : i ≠ i') : VDisjoint (wlCluster w i) (wlCluster w i') := by
  unfold VDisjoint
  rw [Finset.disjoint_left]
  rintro ⟨a, b, c⟩ h1 h2
  rw [mem_wlCluster_verts] at h1 h2
  exact h (h1.1.symm.trans h2.1)

theorem mem_wlJoin {w i : ℕ} {Q : List WV} :
    Q ∈ wlJoin w i ↔ ∃ j < w, Q = [(i, true, j), (i + 1, false, j)] := by
  simp only [wlJoin, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

theorem mem_wlRet {w i : ℕ} {Q : List WV} :
    Q ∈ wlRet w i ↔ ∃ j < w, Q = [(i, true, j), (0, false, j)] := by
  simp only [wlRet, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h.symm⟩⟩

theorem isXYLinkage_wlJoin {w ℓ i : ℕ} (hi : i < ℓ) :
    IsXYLinkage (wlPathD w ℓ) (wlB w i) (wlA w (i + 1)) (wlJoin w i) := by
  refine isXYLinkage_pairs (Finset.range w) (fun j => (i, true, j)) (fun j => (i + 1, false, j))
    (fun j _ j' _ h => by simpa using h) (fun j _ j' _ h => by simpa using h)
    (fun j _ j' _ h => by simp at h) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
  · show _ ∈ wlPathArcs w ℓ
    rw [mem_wlPathArcs]
    exact Or.inr ⟨hi, rfl, rfl, rfl, Finset.mem_range.1 hj, rfl⟩
  · simpa using Finset.mem_range.1 hj
  · simpa using Finset.mem_range.1 hj

theorem card_wlJoin (w i : ℕ) : (wlJoin w i).card = w := by
  rw [wlJoin, card_pairs _ _ _ (fun j _ j' _ h => by simpa using h), Finset.card_range]

theorem card_wlRet (w i : ℕ) : (wlRet w i).card = w := by
  rw [wlRet, card_pairs _ _ _ (fun j _ j' _ h => by simpa using h), Finset.card_range]

theorem mem_linkVerts_wlJoin {w i : ℕ} {x : WV} (hx : x ∈ linkVerts (wlJoin w i)) :
    (x.1 = i ∧ x.2.1 = true) ∨ (x.1 = i + 1 ∧ x.2.1 = false) := by
  obtain ⟨Q, hQ, hxQ⟩ := mem_linkVerts.1 hx
  obtain ⟨j, -, rfl⟩ := mem_wlJoin.1 hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ
  rcases hxQ with rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- For all `w ≥ 1` and `ℓ`, `wlData w` is a path of well-linked sets of width `w` and length `ℓ` in
`wlPathD w ℓ`. -/
theorem isWLPath_wlPathD {w : ℕ} (hw : 1 ≤ w) (ℓ : ℕ) : IsWLPath (wlPathD w ℓ) (wlData w) w 0 ℓ := by
  refine ⟨hw, Nat.zero_le _, fun i _ hi => wlCluster_isSubgraph_wlPathD hi,
    fun i j _ _ _ _ hij => vDisjoint_wlCluster hij, fun i _ _ => ?_, fun i j _ _ _ _ hij => ?_,
    fun i _ hi => ?_⟩
  · exact ⟨Finset.subset_union_left, Finset.subset_union_right, disjoint_wlA_wlB w i i, card_wlA w i,
      card_wlB w i, wellLinkedTo_bipD _ _ (disjoint_wlA_wlB w i i)⟩
  · show Disjoint (linkVerts (wlJoin w i)) (linkVerts (wlJoin w j))
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases mem_linkVerts_wlJoin h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases mem_linkVerts_wlJoin h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact hij (h1a.symm.trans h2a)
    · rw [h1b] at h2b; exact absurd h2b (by decide)
    · rw [h1b] at h2b; exact absurd h2b (by decide)
    · omega
  · refine ⟨isXYLinkage_wlJoin hi, card_wlJoin w i, fun Q hQ => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_wlJoin.1 hQ
    refine ⟨by simp [InternallyDisjoint], by simp [InternallyDisjoint], fun k _ _ hk1 hk2 => ?_⟩
    show Disjoint _ (wlCluster w k).verts
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c⟩ hx hx'
    rw [mem_wlCluster_verts] at hx'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at hx
    omega

theorem wlPathD_isSubgraph_Hwl (w ℓ : ℕ) : (wlPathD w ℓ).IsSubgraph (Hwl w ℓ (fun _ => 1)) := by
  refine ⟨subset_rfl, ?_⟩
  rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ h
  change _ ∈ wlPathArcs w ℓ at h
  rw [mem_wlPathArcs] at h
  show _ ∈ HwlArcs w ℓ (fun _ => 1)
  simp only [HwlArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_univ, Prod.mk.injEq, Prod.exists]
  rcases h with ⟨ha, rfl, rfl, rfl, hc, hc'⟩ | ⟨ha, rfl, rfl, rfl, hc, rfl⟩
  · exact Or.inl (Or.inl ⟨a', c, c', ⟨by omega, hc, hc'⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
  · exact Or.inl (Or.inr ⟨a, ⟨c', hc⟩, ⟨ha, trivial⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)

/-- For all `w ≥ 1` and `ℓ`, `H(w, ℓ)` (identity bijections) contains the good path of well-linked
sets `wlData w` of width `w` and length `ℓ`. -/
theorem isGoodWLPath_Hwl {w : ℕ} (hw : 1 ≤ w) (ℓ : ℕ) :
    IsGoodWLPath (Hwl w ℓ (fun _ => 1)) (wlData w) w 0 ℓ := by
  refine ⟨isWLPath_mono (wlPathD_isSubgraph_Hwl w ℓ) (isWLPath_wlPathD hw ℓ), ?_⟩
  show WellLinkedTo _ (wlB w ℓ) (wlA w 0)
  refine wellLinkedTo_of_forall_arcs (disjoint_wlA_wlB w 0 ℓ).symm ?_
  rintro ⟨a, b, c⟩ hx ⟨a', b', c'⟩ hy
  rw [mem_wlB] at hx; rw [mem_wlA] at hy
  obtain ⟨rfl, rfl, hc⟩ := hx; obtain ⟨rfl, rfl, hc'⟩ := hy
  show _ ∈ HwlArcs w _ (fun _ => 1)
  simp only [HwlArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact Or.inr ⟨(c, c'), ⟨hc, hc'⟩, rfl⟩

theorem wlPathD_isSubgraph_wlCycleD (w ℓ : ℕ) : (wlPathD w (ℓ - 1)).IsSubgraph (wlCycleD w ℓ) :=
  ⟨subset_rfl, Finset.subset_union_left⟩

/-- For all `w, ℓ ≥ 1`, `wlCycleData w ℓ` is a cycle of well-linked sets of width `w` and length `ℓ`
in `wlCycleD w ℓ`. -/
theorem isWLCycle_wlCycleD {w ℓ : ℕ} (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) :
    IsWLCycle (wlCycleD w ℓ) (wlCycleData w ℓ) w ℓ := by
  have hP : (wlCycleData w ℓ).P (ℓ - 1) = wlRet w (ℓ - 1) := by
    simp [wlCycleData, Nat.sub_add_cancel hℓ]
  refine ⟨hℓ, ?_, ?_, by rw [hP, card_wlRet], ?_⟩
  · refine isWLPath_congr (p := wlData w) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun i _ hi => ?_) (isWLPath_mono (wlPathD_isSubgraph_wlCycleD w ℓ) (isWLPath_wlPathD hw _))
    show (if i + 1 = ℓ then wlRet w i else wlJoin w i) = wlJoin w i
    rw [ite_eq_right_iff]; intro h; omega
  · rw [hP]
    refine isXYLinkage_pairs (Finset.range w) (fun j => (ℓ - 1, true, j)) (fun j => (0, false, j))
      (fun j _ j' _ h => by simpa using h) (fun j _ j' _ h => by simpa using h)
      (fun j _ j' _ h => by simp at h) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · show _ ∈ wlCycleArcs w ℓ
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, hj, rfl⟩)
    · show (ℓ - 1, true, j) ∈ wlB w (ℓ - 1)
      simpa using Finset.mem_range.1 hj
    · show (0, false, j) ∈ wlA w 0
      simpa using Finset.mem_range.1 hj
  · rw [hP]
    intro R hR v hv _
    obtain ⟨j, -, rfl⟩ := mem_wlRet.1 hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem wlCycleD_isSubgraph_Hwl (w ℓ : ℕ) : (wlCycleD w (ℓ + 1)).IsSubgraph (Hwl w ℓ (fun _ => 1)) := by
  refine ⟨subset_rfl, ?_⟩
  intro e he
  change e ∈ wlCycleArcs w (ℓ + 1) at he
  simp only [wlCycleArcs, Nat.add_sub_cancel, Finset.mem_union] at he
  rcases he with he | he
  · exact (wlPathD_isSubgraph_Hwl w ℓ).2 he
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    show _ ∈ HwlArcs w ℓ (fun _ => 1)
    simp only [HwlArcs, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact Or.inr ⟨(j, j), ⟨Finset.mem_range.1 hj, Finset.mem_range.1 hj⟩, rfl⟩

/-- For all `w ≥ 1` and `ℓ`, `H(w, ℓ)` (identity bijections) contains a cycle of well-linked sets of
width `w` and length `ℓ + 1`. -/
theorem isWLCycle_Hwl {w : ℕ} (hw : 1 ≤ w) (ℓ : ℕ) :
    IsWLCycle (Hwl w ℓ (fun _ => 1)) (wlCycleData w (ℓ + 1)) w (ℓ + 1) :=
  isWLCycle_mono (wlCycleD_isSubgraph_Hwl w ℓ) (isWLCycle_wlCycleD hw (Nat.succ_pos ℓ))

theorem hasWLPath_wlPathD {w : ℕ} (hw : 1 ≤ w) (ℓ : ℕ) : HasWLPath (wlPathD w ℓ) w ℓ :=
  ⟨_, isWLPath_wlPathD hw ℓ⟩

theorem hasGoodWLPath_Hwl {w : ℕ} (hw : 1 ≤ w) (ℓ : ℕ) : HasGoodWLPath (Hwl w ℓ (fun _ => 1)) w ℓ :=
  ⟨_, isGoodWLPath_Hwl hw ℓ⟩

theorem hasWLCycle_wlCycleD {w ℓ : ℕ} (hw : 1 ≤ w) (hℓ : 1 ≤ ℓ) : HasWLCycle (wlCycleD w ℓ) w ℓ :=
  ⟨_, isWLCycle_wlCycleD hw hℓ⟩

theorem hasWLCycle_Hwl {w : ℕ} (hw : 1 ≤ w) (ℓ : ℕ) : HasWLCycle (Hwl w ℓ (fun _ => 1)) w (ℓ + 1) :=
  ⟨_, isWLCycle_Hwl hw ℓ⟩

end WL

/-! ### `ν`, `τ` and `tw`: the extrema are attained -/

section Extrema

variable {V : Type} [DecidableEq V]

/-- A cycle packing is a linkage (its cycles are paths, pairwise vertex-disjoint). -/
theorem IsCyclePacking.isLinkage {D : Digraph V} {C : Finset (List V)} (h : IsCyclePacking D C) :
    IsLinkage D C :=
  ⟨fun c hc => (h.1 c hc).2.1, h.2⟩

/-- A cycle packing has at most `|V(D)|` cycles. -/
theorem IsCyclePacking.card_le {D : Digraph V} {C : Finset (List V)} (h : IsCyclePacking D C) :
    C.card ≤ D.verts.card :=
  LibCopy.IsLinkage.card_le (IsCyclePacking.isLinkage h)

/-- The empty family is a cycle packing. -/
theorem isCyclePacking_empty (D : Digraph V) : IsCyclePacking D ∅ := ⟨by simp, by simp⟩

/-- The set whose supremum is `ν(D)` is bounded by `|V(D)|`. -/
theorem bddAbove_packings (D : Digraph V) :
    BddAbove {n | ∃ C, IsCyclePacking D C ∧ C.card = n} :=
  ⟨D.verts.card, by rintro n ⟨C, hC, rfl⟩; exact IsCyclePacking.card_le hC⟩

/-- `ν(D)` is attained: some cycle packing has exactly `ν(D)` cycles. -/
theorem exists_packing_card_eq_nu (D : Digraph V) : ∃ C, IsCyclePacking D C ∧ C.card = nu D :=
  Nat.sSup_mem (s := {n | ∃ C, IsCyclePacking D C ∧ C.card = n}) ⟨0, ∅, isCyclePacking_empty D, rfl⟩
    (bddAbove_packings D)

/-- Every cycle packing has at most `ν(D)` cycles. -/
theorem card_le_nu {D : Digraph V} {C : Finset (List V)} (h : IsCyclePacking D C) : C.card ≤ nu D :=
  le_csSup (bddAbove_packings D) ⟨C, h, rfl⟩

/-- `ν(D)` is the maximum size of a cycle packing. -/
theorem nu_eq_iff (D : Digraph V) (n : ℕ) :
    nu D = n ↔ (∃ C, IsCyclePacking D C ∧ C.card = n) ∧ ∀ C, IsCyclePacking D C → C.card ≤ n := by
  constructor
  · rintro rfl; exact ⟨exists_packing_card_eq_nu D, fun C h => card_le_nu h⟩
  · rintro ⟨⟨C, hC, rfl⟩, hmax⟩
    obtain ⟨C', hC', hc'⟩ := exists_packing_card_eq_nu D
    exact le_antisymm (hc' ▸ hmax C' hC') (card_le_nu hC)

/-- `ν(D) ≤ |V(D)|`. -/
theorem nu_le_card (D : Digraph V) : nu D ≤ D.verts.card := by
  obtain ⟨C, hC, hc⟩ := exists_packing_card_eq_nu D
  rw [← hc]; exact IsCyclePacking.card_le hC

/-- `V(D)` is a feedback vertex set of `D`. -/
theorem isFeedbackVertexSet_verts (D : Digraph V) : IsFeedbackVertexSet D D.verts := by
  refine ⟨subset_rfl, fun C hC => ?_⟩
  obtain ⟨hlen, hP, -⟩ := hC
  obtain ⟨v, hv⟩ : ∃ v, v ∈ C := List.exists_mem_of_length_pos (by omega)
  have := IsPath.mem_verts hP hv
  simp at this

/-- `τ(D)` is attained: some feedback vertex set has exactly `τ(D)` vertices. -/
theorem exists_fvs_card_eq_tau (D : Digraph V) : ∃ X, IsFeedbackVertexSet D X ∧ X.card = tau D :=
  Nat.sInf_mem (s := {n | ∃ X, IsFeedbackVertexSet D X ∧ X.card = n})
    ⟨_, D.verts, isFeedbackVertexSet_verts D, rfl⟩

/-- `τ(D)` is at most the size of every feedback vertex set. -/
theorem tau_le_card {D : Digraph V} {X : Finset V} (h : IsFeedbackVertexSet D X) : tau D ≤ X.card :=
  Nat.sInf_le ⟨X, h, rfl⟩

/-- `τ(D) ≤ |V(D)|`. -/
theorem tau_le_card_verts (D : Digraph V) : tau D ≤ D.verts.card :=
  tau_le_card (isFeedbackVertexSet_verts D)

end Extrema

/-! ### `ν` and `τ`: the value `0`, and the bound `2ν ≤ |V|` -/

section NuTau

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- A digraph in which no arc starts at the head of an arc is acyclic. -/
theorem isAcyclic_of_no_two_arcs {D : Digraph V} (h : ∀ e ∈ D.arcs, ∀ f ∈ D.arcs, e.2 ≠ f.1) :
    IsAcyclic D := by
  rintro C ⟨hlen, hP, a, b, -, hb, hab⟩
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, C = b :: c :: rest := by
    match C, hlen, hb with
    | x :: y :: r, _, hb => exact ⟨y, r, by rw [startsAt_cons.1 hb]⟩
  exact h _ hab _ (isWalk_cons_cons.1 hP.1).1 rfl

/-- `ν(D) = 0` iff `D` is acyclic. -/
theorem nu_eq_zero_iff (D : Digraph V) : nu D = 0 ↔ IsAcyclic D := by
  constructor
  · intro h C hC
    have := card_le_nu (D := D) (C := {C}) ⟨by simpa using hC, by simp⟩
    rw [h, Finset.card_singleton] at this
    omega
  · intro h
    obtain ⟨C, hC, hc⟩ := exists_packing_card_eq_nu D
    rw [← hc, Finset.card_eq_zero]
    by_contra hne
    obtain ⟨c, hc'⟩ := Finset.nonempty_iff_ne_empty.2 hne
    exact h c (hC.1 c hc')

/-- `τ(D) = 0` iff `D` is acyclic. -/
theorem tau_eq_zero_iff (D : Digraph V) : tau D = 0 ↔ IsAcyclic D := by
  constructor
  · intro h
    obtain ⟨X, hX, hc⟩ := exists_fvs_card_eq_tau D
    rw [h, Finset.card_eq_zero] at hc
    subst hc
    have := hX.2
    rwa [Digraph.deleteVerts_empty] at this
  · intro h
    have := tau_le_card (D := D) (X := ∅) ⟨Finset.empty_subset _, by rwa [Digraph.deleteVerts_empty]⟩
    simpa using this

/-- The cycles of a packing are disjoint and have at least two vertices each: `2|𝓒| ≤ |V(D)|`. -/
theorem IsCyclePacking.two_mul_card_le {D : Digraph V} {C : Finset (List V)}
    (h : IsCyclePacking D C) : 2 * C.card ≤ D.verts.card := by
  have h1 : (C.biUnion List.toFinset).card = ∑ c ∈ C, c.toFinset.card := Finset.card_biUnion h.2
  have h2 : C.biUnion List.toFinset ⊆ D.verts := fun v hv => by
    obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.1 hv
    exact IsPath.mem_verts (h.1 c hc).2.1 (List.mem_toFinset.1 hv)
  have h3 : ∑ _c ∈ C, 2 ≤ ∑ c ∈ C, c.toFinset.card := Finset.sum_le_sum (fun c hc => by
    have hcy := h.1 c hc
    rw [List.toFinset_card_of_nodup hcy.2.1.2]; exact hcy.1)
  rw [Finset.sum_const, smul_eq_mul] at h3
  have := Finset.card_le_card h2
  omega

/-- `2ν(D) ≤ |V(D)|`. -/
theorem two_mul_nu_le (D : Digraph V) : 2 * nu D ≤ D.verts.card := by
  obtain ⟨C, hC, hc⟩ := exists_packing_card_eq_nu D
  rw [← hc]; exact IsCyclePacking.two_mul_card_le hC

end NuTau

section TW

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Every finite graph has the tree-decomposition with one bag `V(G)`. -/
theorem isTreeDecomp_single (G : SimpleGraph W) :
    IsTreeDecomp G (⊥ : SimpleGraph (Fin 1)) (fun _ => Finset.univ) :=
  ⟨SimpleGraph.IsTree.of_subsingleton, fun _ => ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.subset_univ _⟩

omit [Fintype W] in
/-- The tree of a tree-decomposition has a node. -/
theorem IsTreeDecomp.nonempty {G : SimpleGraph W} {n : ℕ} {T : SimpleGraph (Fin n)}
    {bag : Fin n → Finset W} (h : IsTreeDecomp G T bag) : Nonempty (Fin n) :=
  h.1.connected.nonempty

omit [Fintype W] in
/-- The set whose infimum is `tw G` is bounded below by `-1`. -/
theorem bddBelow_tw (G : SimpleGraph W) :
    BddBelow {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
      IsTreeDecomp G T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k} := by
  refine ⟨-1, ?_⟩
  rintro k ⟨n, T, bag, h, hk⟩
  obtain ⟨t⟩ := IsTreeDecomp.nonempty h
  have := hk t
  omega

/-- The set whose infimum is `tw G` contains `|V(G)| - 1`. -/
theorem card_sub_one_mem_tw (G : SimpleGraph W) :
    ((Fintype.card W : ℤ) - 1) ∈ {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
      IsTreeDecomp G T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k} :=
  ⟨1, ⊥, fun _ => Finset.univ, isTreeDecomp_single G, fun _ => by simp⟩

/-- `tw G` is at most the width of every tree-decomposition. -/
theorem tw_le_of_isTreeDecomp {G : SimpleGraph W} {n : ℕ} {T : SimpleGraph (Fin n)}
    {bag : Fin n → Finset W} (h : IsTreeDecomp G T bag) {k : ℤ} (hk : ∀ t, ((bag t).card : ℤ) - 1 ≤ k) :
    tw G ≤ k :=
  csInf_le (bddBelow_tw G) ⟨n, T, bag, h, hk⟩

/-- `tw G` is attained: some tree-decomposition has all bags of size at most `tw G + 1`, and one bag
of size exactly `tw G + 1`. -/
theorem exists_treeDecomp_width_eq_tw (G : SimpleGraph W) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W), IsTreeDecomp G T bag ∧
      (∀ t, ((bag t).card : ℤ) - 1 ≤ tw G) ∧ ∃ t, ((bag t).card : ℤ) - 1 = tw G := by
  have hmem : tw G ∈ {k : ℤ | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset W),
      IsTreeDecomp G T bag ∧ ∀ t, ((bag t).card : ℤ) - 1 ≤ k} :=
    Int.csInf_mem ⟨_, card_sub_one_mem_tw G⟩ (bddBelow_tw G)
  obtain ⟨n, T, bag, h, hk⟩ := hmem
  refine ⟨n, T, bag, h, hk, ?_⟩
  by_contra hne
  simp only [not_exists] at hne
  have hlt : ∀ t, ((bag t).card : ℤ) - 1 ≤ tw G - 1 := fun t => by
    have := hk t; have := hne t; omega
  have := tw_le_of_isTreeDecomp h hlt
  omega

/-- `-1 ≤ tw G`. -/
theorem neg_one_le_tw (G : SimpleGraph W) : -1 ≤ tw G := by
  obtain ⟨n, T, bag, h, hk, -⟩ := exists_treeDecomp_width_eq_tw G
  obtain ⟨t⟩ := IsTreeDecomp.nonempty h
  have := hk t
  omega

/-- `tw G ≤ |V(G)| - 1`. -/
theorem tw_le_card_sub_one (G : SimpleGraph W) : tw G ≤ (Fintype.card W : ℤ) - 1 :=
  csInf_le (bddBelow_tw G) (card_sub_one_mem_tw G)

end TW

end Paper.Checks
