import Paper.Statements.Stage3a
import Paper.Lib.Stage3aUnion

/-!
# Proof of `def_s3_grid.union_acyclic` (line 8123): the union of an acyclic grid is acyclic

The paper states the claim with the justification "which follows from conditions (W1)-(W3)" and gives no
further argument. The proof below uses, besides the definition of an acyclic grid, only the sentence of
line 8127, four lines after the claim in the same remark after `def:s3-grid`
(`def_s3_grid.cell_subpath`: "By `obs:subpath`(i), every path `U_x ∩ Z_y` is a subpath of both `U_x` and
`Z_y`, and its vertices have the same order on both"), applied to the path `U_x ∩ Z_y` given by (W1). This
is a tacit use: the justification of line 8123 does not mention it, but it is the paper's own statement of
the properties of the cells `U_x ∩ Z_y` that "follows from conditions (W1)-(W3)" needs, and it does not
depend on the claim.

The argument: every vertex `v` of the union `H` lies on at most one row and on at most one column (rows,
resp. columns, are pairwise disjoint). Let `ρ(v) = 2x` if `v` lies on the row `U_x`, and otherwise
`ρ(v) = 2·|{x ∈ [K] : some vertex of U_x precedes v on its column}| + 1`; let `κ` be defined in the same way
with rows and columns exchanged, and let `π(v)` be the position of `v` on its row if it lies on a row, and
otherwise its position on its column.

* (A) Along an arc `uv` of a column `Z_y`, `κ(u) = κ(v) = 2y` and `ρ(u) ≤ ρ(v)`: by (W3) if both ends lie
  on rows; by (W1) (every `U_x ∩ Z_y` has a vertex) and (W3) if only `u` does; by (W3) and the contiguity
  of `U_x ∩ Z_y` on `Z_y` (it is a subpath of `Z_y`, `def_s3_grid.cell_subpath`) if only `v` does; and
  since "precedes" is transitive if neither does. (B) Exchanging rows and columns (an acyclic grid with
  rows and columns exchanged is an acyclic grid, (W2) and (W3) being exchanged): along an arc `uv` of a
  row, `ρ(u) = ρ(v)` and `κ(u) ≤ κ(v)`.
* (C) If `ρ(u) = ρ(v)` along an arc `uv` of a column, then `π(u) < π(v)`: if `ρ(u)` is even, `u` and `v` lie
  on one row `U_x`, hence on `U_x ∩ Z_y`, and `u` precedes `v` on `U_x` as on `Z_y`
  (`def_s3_grid.cell_subpath`, the same order on both);
  if it is odd, neither lies on a row and `π` is the position on `Z_y`. Along an arc of a row, `π` is the
  position on the row and increases by one.

Hence `(ρ + κ, π)` increases strictly in the lexicographic order along every arc of `H`, and `H` has no
cycle.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Stage3aUnion

namespace Stage3aUnion

variable {V : Type} [DecidableEq V]

/-- Contiguity of a cell: if `U ∩ Z` is a path for paths `U` and `Z`, `a` and `c` are common vertices
of `U` and `Z`, and `b` lies between `a` and `c` on `Z`, then `b` lies on `U`. By the second conjunct of
`def_s3_grid.cell_subpath` (`hcell`, line 8127), `U ∩ Z` is the digraph of a subpath of `Z`, which
contains `a` and `c`, hence `b`. -/
private theorem mem_of_between (hcell : Paper.Statements.def_s3_grid.cell_subpath) {F : Digraph V}
    {Ux Zy : List V} (hU : IsPath F Ux) (hZ : IsPath F Zy)
    (hI : IsPathDigraph ((listGraph Ux).inter (listGraph Zy))) {a b c : V}
    (ha : a ∈ Ux) (haZ : a ∈ Zy) (hc : c ∈ Ux) (hcZ : c ∈ Zy) (hab : Precedes Zy a b)
    (hbc : Precedes Zy b c) : b ∈ Ux := by
  obtain ⟨-, ⟨s, t, -, hsub⟩, -⟩ := hcell V F Ux Zy hU hZ hI
  have hnd := hZ.2
  have memI : ∀ x ∈ Ux, x ∈ Zy → x ∈ subpath Zy s t := fun x hxU hxZ => by
    have : x ∈ ((listGraph Ux).inter (listGraph Zy)).verts :=
      Finset.mem_inter.2 ⟨Paper.Lib.mem_listGraph_verts.2 hxU, Paper.Lib.mem_listGraph_verts.2 hxZ⟩
    rw [hsub] at this; exact Paper.Lib.mem_listGraph_verts.1 this
  have haY := memI a ha haZ
  have hcY := memI c hc hcZ
  rw [mem_subpath_iff hnd] at haY hcY
  have hbY : b ∈ subpath Zy s t := by
    rw [mem_subpath_iff hnd]
    exact ⟨Precedes.mem_right hab, by have := Precedes.idxOf_lt hnd hab; omega,
      by have := Precedes.idxOf_lt hnd hbc; omega⟩
  have : b ∈ (listGraph (subpath Zy s t)).verts := Paper.Lib.mem_listGraph_verts.2 hbY
  rw [← hsub] at this
  exact Paper.Lib.mem_listGraph_verts.1 (Finset.mem_inter.1 this).1

/-- Step (A): along an arc `uv` of a column `Z_y` of an acyclic grid, `ρ(u) ≤ ρ(v)`. -/
private theorem rowPot_le (hcell : Paper.Statements.def_s3_grid.cell_subpath) {F : Digraph V}
    {K : ℕ} {U Z : ℕ → List V} (hG : IsAcyclicGrid F K U Z) {y : ℕ} (hy : y ∈ Finset.Icc 1 K)
    {u v : V} (he : (u, v) ∈ (listGraph (Z y)).arcs) : rowPot K U Z u ≤ rowPot K U Z v := by
  obtain ⟨-, ⟨hUp, hUd, hZp, hZd⟩, hW1, -, hW3⟩ := hG
  have hZnd := (hZp y hy).2
  obtain ⟨huZ, hvZ, -⟩ := arc_listGraph_of_nodup hZnd he
  have hpre : Precedes (Z y) u v := precedes_of_arc_listGraph hZnd he
  -- (W3): the column `Z_y` meets `U_x` before `U_{x'}` for `x < x'`
  have w3 : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x < x' → ∀ a ∈ U x, a ∈ Z y →
      ∀ b ∈ U x', b ∈ Z y → Precedes (Z y) a b := fun x hx x' hx' hlt a ha haZ b hb hbZ =>
    (hW3 y hy x x' (Finset.mem_Icc.1 hx).1 hlt (Finset.mem_Icc.1 hx').2).2.2.2 a
      (Paper.Lib.mem_listGraph_verts.2 ha) haZ b (Paper.Lib.mem_listGraph_verts.2 hb) hbZ
  by_cases hu : ∃ x ∈ Finset.Icc 1 K, u ∈ U x <;> by_cases hv : ∃ x' ∈ Finset.Icc 1 K, v ∈ U x'
  · -- both ends on rows `U_x`, `U_{x'}`: `x ≤ x'` by (W3)
    obtain ⟨x, hx, hux⟩ := hu
    obtain ⟨x', hx', hvx'⟩ := hv
    rw [rowPot_of_mem hUd hx hux, rowPot_of_mem hUd hx' hvx']
    by_contra hlt
    exact Precedes.asymm hZnd hpre (w3 x' hx' x hx (by omega) v hvx' hvZ u hux huZ)
  · -- `u` on the row `U_x`, `v` on no row: the rows `1, …, x` are counted for `v`
    obtain ⟨x, hx, hux⟩ := hu
    rw [rowPot_of_mem hUd hx hux, rowPot_of_not hv]
    have hsub : Finset.Icc 1 x ⊆ before K U Z v := by
      intro x'' hx''
      have hx''I : x'' ∈ Finset.Icc 1 K := Finset.mem_Icc.2
        ⟨(Finset.mem_Icc.1 hx'').1, (Finset.mem_Icc.1 hx'').2.trans (Finset.mem_Icc.1 hx).2⟩
      rw [mem_before_iff hZd hy hvZ]
      refine ⟨hx''I, ?_⟩
      rcases (Finset.mem_Icc.1 hx'').2.lt_or_eq with hlt | rfl
      · obtain ⟨w, hw, hwZ⟩ := exists_mem_of_isPathDigraph_inter (hW1 x'' hx''I y hy)
        exact ⟨w, hw, Precedes.trans hZnd (w3 x'' hx''I x hx hlt w hw hwZ u hux huZ) hpre⟩
      · exact ⟨u, hux, hpre⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    omega
  · -- `u` on no row, `v` on the row `U_{x'}`: only rows `x'' < x'` are counted for `u`
    obtain ⟨x', hx', hvx'⟩ := hv
    rw [rowPot_of_not hu, rowPot_of_mem hUd hx' hvx']
    have hsub : before K U Z u ⊆ Finset.Icc 1 (x' - 1) := by
      intro x'' hx''
      obtain ⟨hx''I, w, hw, hwu⟩ := (mem_before_iff hZd hy huZ).1 hx''
      have hwZ : w ∈ Z y := Precedes.mem_left hwu
      rcases lt_trichotomy x'' x' with hlt | rfl | hgt
      · exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hx''I).1, by omega⟩
      · exact absurd ⟨x'', hx', mem_of_between hcell (hUp x'' hx') (hZp y hy) (hW1 x'' hx' y hy) hw hwZ
          hvx' hvZ hwu hpre⟩ hu
      · exact absurd (Precedes.trans hZnd hwu hpre)
          (Precedes.asymm hZnd (w3 x' hx' x'' hx''I hgt v hvx' hvZ w hw hwZ))
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    have := (Finset.mem_Icc.1 hx').1
    omega
  · -- neither end on a row: every row counted for `u` is counted for `v`
    rw [rowPot_of_not hu, rowPot_of_not hv]
    have hsub : before K U Z u ⊆ before K U Z v := fun x'' hx'' => by
      obtain ⟨hx''I, w, hw, hwu⟩ := (mem_before_iff hZd hy huZ).1 hx''
      exact (mem_before_iff hZd hy hvZ).2 ⟨hx''I, w, hw, Precedes.trans hZnd hwu hpre⟩
    have := Finset.card_le_card hsub
    omega

/-- Step (C): along an arc `uv` of a column `Z_y` of an acyclic grid with `ρ(u) = ρ(v)`, `π(u) < π(v)`. -/
private theorem rowPos_lt (hcell : Paper.Statements.def_s3_grid.cell_subpath) {F : Digraph V}
    {K : ℕ} {U Z : ℕ → List V} (hG : IsAcyclicGrid F K U Z) {y : ℕ} (hy : y ∈ Finset.Icc 1 K)
    {u v : V} (he : (u, v) ∈ (listGraph (Z y)).arcs) (heq : rowPot K U Z u = rowPot K U Z v) :
    rowPos K U Z u < rowPos K U Z v := by
  obtain ⟨-, ⟨hUp, hUd, hZp, hZd⟩, hW1, -, -⟩ := hG
  have hZnd := (hZp y hy).2
  obtain ⟨huZ, hvZ, hidx⟩ := arc_listGraph_of_nodup hZnd he
  have hpre : Precedes (Z y) u v := precedes_of_arc_listGraph hZnd he
  by_cases hu : ∃ x ∈ Finset.Icc 1 K, u ∈ U x <;> by_cases hv : ∃ x' ∈ Finset.Icc 1 K, v ∈ U x'
  · -- `ρ` even: `u` and `v` lie on one row `U_x`, and `u` precedes `v` on it (the same order on `U_x`
    -- and on `Z_y`, third conjunct of `def_s3_grid.cell_subpath`)
    obtain ⟨x, hx, hux⟩ := hu
    obtain ⟨x', hx', hvx'⟩ := hv
    rw [rowPot_of_mem hUd hx hux, rowPot_of_mem hUd hx' hvx'] at heq
    obtain rfl : x = x' := by omega
    rw [rowPos_of_mem hUd hx hux, rowPos_of_mem hUd hx hvx']
    exact Precedes.idxOf_lt (hUp x hx).2
      (((hcell V F (U x) (Z y) (hUp x hx) (hZp y hy) (hW1 x hx y hy)).2.2 u hux huZ v hvx' hvZ).2 hpre)
  · obtain ⟨x, hx, hux⟩ := hu
    rw [rowPot_of_mem hUd hx hux, rowPot_of_not hv] at heq
    omega
  · obtain ⟨x', hx', hvx'⟩ := hv
    rw [rowPot_of_not hu, rowPot_of_mem hUd hx' hvx'] at heq
    omega
  · -- `ρ` odd: neither end on a row, `π` is the position on `Z_y`
    rw [rowPos_of_not hZd hu hy huZ, rowPos_of_not hZd hv hy hvZ]
    omega

end Stage3aUnion

open Stage3aUnion in
/-- `def_s3_grid.union_acyclic` (line 8123): the union of an acyclic grid is acyclic.

The paper's justification is "which follows from conditions (W1)-(W3)"; the argument is in the module
docstring: the potential `(ρ + κ, π)` increases strictly, in the lexicographic order, along every arc of
the union. Hypothesis: `def_s3_grid.cell_subpath` (`hcell`), the sentence of line 8127, four lines after
the claim in the same remark: every path `U_x ∩ Z_y` is a subpath of `Z_y` (contiguity on `Z_y`, step
(A)), and its vertices have the same order on `U_x` and on `Z_y` (step (C)). This is a tacit use of that
sentence: the paper's justification of line 8123 does not cite it. It does not depend on the claim (its
proof uses only `obs:subpath`(i)), so no circularity arises.

Tacit uses (definitions and elementary facts, no claim of the paper): the arcs of the union are the arcs
of its rows and columns (definition of `gridUnion` by `Digraph.union` and `Digraph.biUnion`, as in
`sec_prelim_digraphs.union_arcs`, used as an unfolding as in the other proofs); the two ends of an arc
of a path are consecutive on it, the tail first; "precedes" on a path is transitive and asymmetric
(Section 3.1, definition of "precedes"); a digraph with a potential that strictly increases along every
arc has no cycle; and exchanging the rows and the columns of an acyclic grid gives an acyclic grid
(`def:s3-grid` is symmetric, with (W2) and (W3) exchanged). -/
theorem def_s3_grid.union_acyclic (hcell : Paper.Statements.def_s3_grid.cell_subpath) :
    Paper.Statements.def_s3_grid.union_acyclic := by
  intro V _ F K U Z hG
  have hGt := IsAcyclicGrid.transpose hG
  obtain ⟨hUp, hUd, hZp, hZd⟩ := hG.2.1
  refine isAcyclic_of_lt_potential
    (fun v => toLex (rowPot K U Z v + rowPot K Z U v, rowPos K U Z v)) ?_
  rintro ⟨u, v⟩ he
  simp only [gridUnion, Paper.Lib.Digraph.union_arcs, Paper.Lib.Digraph.biUnion_arcs, Finset.mem_union,
    Finset.mem_biUnion] at he
  rw [Prod.Lex.toLex_lt_toLex]
  rcases he with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
  · -- an arc of the row `U_x`: `ρ(u) = ρ(v) = 2x`, `κ(u) ≤ κ(v)` (step (A) for the exchanged grid), and
    -- `π` is the position on `U_x`
    have hUnd := (hUp x hx).2
    obtain ⟨hux, hvx, hidx⟩ := arc_listGraph_of_nodup hUnd he
    have hκ := rowPot_le hcell hGt hx he
    simp only
    rw [rowPot_of_mem hUd hx hux, rowPot_of_mem hUd hx hvx, rowPos_of_mem hUd hx hux,
      rowPos_of_mem hUd hx hvx]
    omega
  · -- an arc of the column `Z_y`: `κ(u) = κ(v) = 2y`, `ρ(u) ≤ ρ(v)` (step (A)), and step (C) if equal
    have hZnd := (hZp y hy).2
    obtain ⟨huy, hvy, -⟩ := arc_listGraph_of_nodup hZnd he
    have hρ := rowPot_le hcell hG hy he
    simp only
    rw [rowPot_of_mem hZd hy huy, rowPot_of_mem hZd hy hvy]
    rcases hρ.lt_or_eq with hlt | heq
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, rowPos_lt hcell hG hy he heq⟩

end Paper.Proofs
