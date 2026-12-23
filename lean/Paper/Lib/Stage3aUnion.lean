import Paper.Defs.Stage3
import Paper.Lib.Paths
import Paper.Lib.Stage3a1
import Mathlib.Order.Prod.Lex.Basic

/-!
# Helpers for the proof of `def_s3_grid.union_acyclic` (line 8123)

General facts used by `Paper.Proofs.Stage3aUnion`, none of which states a claim of the paper: a digraph
with a potential (in any preordered type) that strictly increases along every arc is acyclic; the arcs
of the digraph of a list without repetitions join consecutive entries; exchanging the rows and the
columns of an acyclic grid gives an acyclic grid (`def:s3-grid` is symmetric: (W2) for the rows is (W3)
for the columns, and `∩` is commutative); a path digraph has a vertex; and the potentials of the proof
with their defining equations:

* `rowPot K U Z v` (`ρ` in the proof): `2x` if `v` lies on the row `U x`, and otherwise
  `2·|before K U Z v| + 1`, where `before K U Z v` is the set of the indices `x ∈ [K]` such that some vertex
  of `U x` precedes `v` on a column `Z y` through `v`; exchanging the roles of `U` and `Z` gives `κ`;
* `rowPos K U Z v` (`π` in the proof): the position of `v` on its row if it lies on a row, and otherwise
  its position on its column.
-/

namespace Paper.Lib.Stage3aUnion

open Paper.Defs Paper.Lib

variable {V : Type}

/-- A digraph with a potential that strictly increases along every arc is acyclic (the potential takes
values in any preordered type, for instance a lexicographic product). -/
theorem isAcyclic_of_lt_potential {α : Type} [Preorder α] {D : Digraph V} (φ : V → α)
    (h : ∀ e ∈ D.arcs, φ e.1 < φ e.2) : IsAcyclic D := by
  rintro C ⟨hlen, hP, a, b, ha, hb, hab⟩
  have hc : C.IsChain (fun u v => φ u < φ v) := hP.1.2.2.imp (fun u v huv => h _ huv)
  have hc' : (C.map φ).IsChain (· < ·) := List.isChain_map φ |>.2 hc
  have hpw : (C.map φ).Pairwise (· < ·) := List.isChain_iff_pairwise.1 hc'
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hP.1.1
  have hrest : rest ≠ [] := by rintro rfl; simp at hlen
  simp only [List.head?_cons, Option.some.injEq] at hb
  subst hb
  have hlast : a ∈ rest := by
    rw [List.getLast?_cons, List.getLast?_eq_some_getLast hrest] at ha
    simp only [Option.getD_some, Option.some.injEq] at ha
    rw [← ha]; exact List.getLast_mem hrest
  rw [List.map_cons, List.pairwise_cons] at hpw
  exact lt_asymm (hpw.1 (φ a) (List.mem_map_of_mem hlast)) (h _ hab)

variable [DecidableEq V]

/-- An arc of the digraph of a list without repetitions joins two consecutive entries. -/
theorem arc_listGraph_of_nodup {Q : List V} (hQ : Q.Nodup) {u v : V}
    (h : (u, v) ∈ (listGraph Q).arcs) : u ∈ Q ∧ v ∈ Q ∧ Q.idxOf v = Q.idxOf u + 1 := by
  rw [mem_listGraph_arcs] at h
  obtain ⟨i, hi, he⟩ := Paper.Lib.Stage3a1.mem_listArcs_iff_getElem'.1 h.1
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨List.getElem_mem _, List.getElem_mem _, by
    rw [List.Nodup.idxOf_getElem hQ, List.Nodup.idxOf_getElem hQ]⟩

/-- The tail of an arc of the digraph of a list without repetitions precedes its head. -/
theorem precedes_of_arc_listGraph {Q : List V} (hQ : Q.Nodup) {u v : V}
    (h : (u, v) ∈ (listGraph Q).arcs) : Precedes Q u v := by
  obtain ⟨hu, hv, hi⟩ := arc_listGraph_of_nodup hQ h
  exact (precedes_iff_idxOf hQ).2 ⟨hu, hv, by omega⟩

/-- `∩` of digraphs is commutative. -/
theorem inter_comm' (F₁ F₂ : Digraph V) : F₁.inter F₂ = F₂.inter F₁ :=
  Digraph.ext' (Finset.inter_comm _ _) (Finset.inter_comm _ _)

/-- Exchanging the rows and the columns of an acyclic grid gives an acyclic grid: the conditions on the
rows and on the columns in `GridBase` are the same, (W1) is symmetric since `∩` is commutative, and (W2)
for `U, Z` is (W3) for `Z, U` and conversely. -/
theorem IsAcyclicGrid.transpose {F : Digraph V} {K : ℕ} {U Z : ℕ → List V}
    (h : IsAcyclicGrid F K U Z) : IsAcyclicGrid F K Z U := by
  obtain ⟨hK, ⟨hUp, hUd, hZp, hZd⟩, hW1, hW2, hW3⟩ := h
  refine ⟨hK, ⟨hZp, hZd, hUp, hUd⟩, fun x hx y hy => ?_, hW3, hW2⟩
  rw [inter_comm']; exact hW1 y hy x hx

/-- Pairwise disjoint lists: a vertex lies on at most one of them. -/
theorem eq_of_mem_of_mem {K : ℕ} {P : ℕ → List V}
    (hd : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x ≠ x' → Disjoint (P x).toFinset (P x').toFinset)
    {x x' : ℕ} (hx : x ∈ Finset.Icc 1 K) (hx' : x' ∈ Finset.Icc 1 K) {v : V} (hv : v ∈ P x)
    (hv' : v ∈ P x') : x = x' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hd x hx x' hx' hne) (List.mem_toFinset.2 hv) (List.mem_toFinset.2 hv')

/-- The subgraph intersection of two lists that is a path digraph has a common vertex. -/
theorem exists_mem_of_isPathDigraph_inter {A B : List V}
    (h : IsPathDigraph ((listGraph A).inter (listGraph B))) : ∃ w, w ∈ A ∧ w ∈ B := by
  obtain ⟨w, hw⟩ := Paper.Lib.Stage3a1.IsPathDigraph.verts_nonempty h
  have hw' : w ∈ A.toFinset ∩ B.toFinset := hw
  rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hw'
  exact ⟨w, hw'⟩

/-- The indices `x ∈ [K]` such that some vertex of `U x` precedes `v` on a column `Z y`, `y ∈ [K]`, through
`v` (for pairwise disjoint columns, the column through `v` is unique). -/
noncomputable def before (K : ℕ) (U Z : ℕ → List V) (v : V) : Finset ℕ :=
  @Finset.filter ℕ (fun x => ∃ y ∈ Finset.Icc 1 K, v ∈ Z y ∧ ∃ w ∈ U x, Precedes (Z y) w v)
    (Classical.decPred _) (Finset.Icc 1 K)

open Classical in
/-- The potential `ρ` of the proof of `def_s3_grid.union_acyclic`: `2x` if `v` lies on the row `U x`
(`x ∈ [K]`), and otherwise `2·|before K U Z v| + 1`. -/
noncomputable def rowPot (K : ℕ) (U Z : ℕ → List V) (v : V) : ℕ :=
  if h : ∃ x ∈ Finset.Icc 1 K, v ∈ U x then 2 * h.choose else 2 * (before K U Z v).card + 1

open Classical in
/-- The potential `π` of the proof of `def_s3_grid.union_acyclic`: the position of `v` on its row if it
lies on a row, and otherwise its position on its column (`0` if it lies on neither, a value never used). -/
noncomputable def rowPos (K : ℕ) (U Z : ℕ → List V) (v : V) : ℕ :=
  if h : ∃ x ∈ Finset.Icc 1 K, v ∈ U x then (U h.choose).idxOf v
  else if h' : ∃ y ∈ Finset.Icc 1 K, v ∈ Z y then (Z h'.choose).idxOf v else 0

section Pot

variable {K : ℕ} {U Z : ℕ → List V}

/-- Membership in `before K U Z v` for a vertex `v` of the column `Z y`, columns pairwise disjoint. -/
theorem mem_before_iff
    (hZd : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' → Disjoint (Z y).toFinset (Z y').toFinset)
    {y : ℕ} (hy : y ∈ Finset.Icc 1 K) {v : V} (hv : v ∈ Z y) {x : ℕ} :
    x ∈ before K U Z v ↔ x ∈ Finset.Icc 1 K ∧ ∃ w ∈ U x, Precedes (Z y) w v := by
  unfold before
  rw [@Finset.mem_filter ℕ _ (Classical.decPred _)]
  constructor
  · rintro ⟨hx, y', hy', hv', w, hw, hwv⟩
    obtain rfl := eq_of_mem_of_mem hZd hy hy' hv hv'
    exact ⟨hx, w, hw, hwv⟩
  · rintro ⟨hx, w, hw, hwv⟩
    exact ⟨hx, y, hy, hv, w, hw, hwv⟩

/-- `ρ(v) = 2x` for a vertex `v` of the row `U x`, rows pairwise disjoint. -/
theorem rowPot_of_mem
    (hUd : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x ≠ x' → Disjoint (U x).toFinset (U x').toFinset)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 K) {v : V} (hv : v ∈ U x) : rowPot K U Z v = 2 * x := by
  unfold rowPot
  split_ifs with h
  · rw [eq_of_mem_of_mem hUd h.choose_spec.1 hx h.choose_spec.2 hv]
  · exact absurd ⟨x, hx, hv⟩ h

omit [DecidableEq V] in
/-- `ρ(v) = 2·|before K U Z v| + 1` for a vertex `v` on no row. -/
theorem rowPot_of_not {v : V} (h : ¬ ∃ x ∈ Finset.Icc 1 K, v ∈ U x) :
    rowPot K U Z v = 2 * (before K U Z v).card + 1 := by
  unfold rowPot
  split_ifs
  rfl

/-- `π(v)` is the position of `v` on its row `U x`, rows pairwise disjoint. -/
theorem rowPos_of_mem
    (hUd : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x ≠ x' → Disjoint (U x).toFinset (U x').toFinset)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 K) {v : V} (hv : v ∈ U x) : rowPos K U Z v = (U x).idxOf v := by
  unfold rowPos
  split_ifs with h
  · rw [eq_of_mem_of_mem hUd h.choose_spec.1 hx h.choose_spec.2 hv]
  all_goals exact absurd ⟨x, hx, hv⟩ h

/-- `π(v)` is the position of `v` on its column `Z y` if `v` lies on no row, columns pairwise disjoint. -/
theorem rowPos_of_not
    (hZd : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' → Disjoint (Z y).toFinset (Z y').toFinset)
    {v : V} (h : ¬ ∃ x ∈ Finset.Icc 1 K, v ∈ U x) {y : ℕ} (hy : y ∈ Finset.Icc 1 K) (hv : v ∈ Z y) :
    rowPos K U Z v = (Z y).idxOf v := by
  unfold rowPos
  split_ifs with h₁
  · rw [eq_of_mem_of_mem hZd h₁.choose_spec.1 hy h₁.choose_spec.2 hv]
  · exact absurd ⟨y, hy, hv⟩ h₁

end Pot

end Paper.Lib.Stage3aUnion
