import Paper.Statements.PrelimGrid
import Paper.Statements.Intro
import Paper.Cited.Prelim
import Paper.Checks.Instances
import Paper.Checks.PrelimWL
import Mathlib.Tactic.IntervalCases
import Paper.Checks.LibCopy

/-!
# Sanity checks for Sections 3.5-3.7 (`sec:prelim-expansions`, `sec:prelim-dtw`, `sec:prelim-grid`)

Non-vacuity witnesses for the claims of `Paper.Statements.PrelimGrid` and for the cited results of
`Paper.Cited.Prelim` other than [HKMM26a, Lemma 8.4] (which is in `Paper.Checks.PrelimWL`): for each
claim `∀ args, H₁ → … → Hₙ → C`, a theorem `<name>_hyps : ∃ args, H₁ ∧ … ∧ Hₙ` with an explicit
instance (the type of vertices is fixed to a concrete type).

Two hypotheses cannot be witnessed outright, because they are themselves deep theorems: the
hypothesis of `prop_grid_lower_bound` (a function `f` as in the Directed Grid Theorem) and the
hypothesis `∀ k ≥ k₀, HasRSTGraph c k` of `prop_rst_lower.extend_range` (the content of [RST94]). For
these, the witnesses are conditional: on `thm_grid_main` and on `prop_rst_lower`, respectively.

Main instances: the expansion `PrelimBAux.splitD H` of an arbitrary digraph `H` (each vertex `v`
becomes a bidirected star `Z_v` with one leaf per arc at `v`, each arc `uv` becomes an arc between the
corresponding leaves of `Z_u` and `Z_v`); the cylindrical grid `cylGrid 2` with its cycles and paths;
the single-arc arborescence `arcD`; the bidirected complete digraphs `completeD n` of
`Paper.Checks.Instances` (directed treewidth `n - 1`, and `(k, r)`-linked sets in the sense of
[CLMS22]).
-/

namespace Paper.Checks

open Paper.Defs

namespace PrelimBAux

/-! ## An expansion of an arbitrary digraph -/

section Split

variable {W : Type} [DecidableEq W]

/-- The arcs of `H` at `v`. -/
def splitPorts (H : Digraph W) (v : W) : Finset (W × W) := H.arcs.filter (fun e => e.1 = v ∨ e.2 = v)

/-- The subgraph `Z_v` of the expansion `splitD H`: the hub `(v, none)` and one leaf `(v, some e)` for
each arc `e` at `v`, with the arcs from the hub to each leaf and back. -/
def splitZ (H : Digraph W) (v : W) : Digraph (W × Option (W × W)) where
  verts := insert (v, none) ((splitPorts H v).image (fun e => (v, some e)))
  arcs := (splitPorts H v).image (fun e => ((v, none), (v, some e))) ∪
    (splitPorts H v).image (fun e => ((v, some e), (v, none)))
  arcs_sub := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
    · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf)⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hf), Finset.mem_insert_self _ _⟩
  loopless := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_image] at he
    rcases he with ⟨f, -, rfl⟩ | ⟨f, -, rfl⟩ <;> simp

/-- The path `R_e` of the expansion `splitD H`: the arc from the leaf of `e` in `Z_{e.1}` to the leaf of
`e` in `Z_{e.2}`. -/
def splitR (e : W × W) : List (W × Option (W × W)) := [(e.1, some e), (e.2, some e)]

/-- The expansion of `H`: the union of the `Z_v` and of the paths `R_e`. -/
def splitD (H : Digraph W) : Digraph (W × Option (W × W)) :=
  (Digraph.biUnion H.verts (splitZ H)).union (Digraph.biUnion H.arcs (fun e => listGraph (splitR e)))

theorem mem_splitZ_verts {H : Digraph W} {v a : W} {o : Option (W × W)} :
    (a, o) ∈ (splitZ H v).verts ↔ a = v ∧ (o = none ∨ ∃ e ∈ splitPorts H v, o = some e) := by
  simp only [splitZ, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr ⟨e, he, rfl⟩⟩
  · rintro ⟨rfl, rfl | ⟨e, he, rfl⟩⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨e, he, rfl, rfl⟩

theorem splitZ_arc_out {H : Digraph W} {v : W} {e : W × W} (he : e ∈ splitPorts H v) :
    ((v, none), (v, some e)) ∈ (splitZ H v).arcs :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

theorem splitZ_arc_in {H : Digraph W} {v : W} {e : W × W} (he : e ∈ splitPorts H v) :
    ((v, some e), (v, none)) ∈ (splitZ H v).arcs :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

theorem mem_splitPorts_fst {H : Digraph W} {e : W × W} (he : e ∈ H.arcs) : e ∈ splitPorts H e.1 :=
  Finset.mem_filter.2 ⟨he, Or.inl rfl⟩

theorem mem_splitPorts_snd {H : Digraph W} {e : W × W} (he : e ∈ H.arcs) : e ∈ splitPorts H e.2 :=
  Finset.mem_filter.2 ⟨he, Or.inr rfl⟩

theorem splitD_arc {H : Digraph W} {e : W × W} (he : e ∈ H.arcs) :
    ((e.1, some e), (e.2, some e)) ∈ (splitD H).arcs := by
  have hne : (e.1, some e) ≠ (e.2, some e) := fun h => H.loopless e he (Prod.mk.inj h).1
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, ?_⟩)
  simp [listGraph, listArcs, splitR, hne]

theorem splitZ_isStronglyConnected (H : Digraph W) (v : W) : IsStronglyConnected (splitZ H v) := by
  have hub : (v, none) ∈ (splitZ H v).verts := Finset.mem_insert_self _ _
  have key : ∀ x ∈ (splitZ H v).verts,
      Reachable (splitZ H v) x (v, none) ∧ Reachable (splitZ H v) (v, none) x := by
    rintro ⟨a, o⟩ hx
    obtain ⟨rfl, rfl | ⟨e, he, rfl⟩⟩ := mem_splitZ_verts.1 hx
    · exact ⟨Paper.Checks.LibCopy.Reachable.refl hub, Paper.Checks.LibCopy.Reachable.refl hub⟩
    · exact ⟨Paper.Lib.Reachable.of_arc (splitZ_arc_in he),
        Paper.Lib.Reachable.of_arc (splitZ_arc_out he)⟩
  exact ⟨⟨_, hub⟩, fun x hx y hy => Paper.Checks.LibCopy.Reachable.trans (key x hx).1 (key y hy).2⟩

/-- `splitD H` with the subgraphs `splitZ H v` and the paths `splitR e` is an `H`-expansion. -/
theorem isExpansion_split (H : Digraph W) : IsExpansion H (splitD H) (splitZ H) splitR := by
  refine ⟨fun v hv => ⟨?_, splitZ_isStronglyConnected H v⟩, ?_, ?_, ?_, ?_⟩
  · exact Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_biUnion hv)
      (Paper.Lib.isSubgraph_union_left _ _)
  · intro u _ v _ huv
    rw [VDisjoint, Finset.disjoint_left]
    rintro ⟨a, o⟩ h1 h2
    exact huv ((mem_splitZ_verts.1 h1).1.symm.trans (mem_splitZ_verts.1 h2).1)
  · intro e he
    exact isPath_pair (splitD_arc he)
  · intro e he f hf hef
    rw [Finset.disjoint_left]
    rintro ⟨a, o⟩ h1 h2
    simp only [splitR, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at h1 h2
    have h1' : o = some e := by rcases h1 with h | h <;> exact h.2
    have h2' : o = some f := by rcases h2 with h | h <;> exact h.2
    exact hef (Option.some_injective _ (h1'.symm.trans h2'))
  · intro e he
    refine ⟨⟨_, mem_splitZ_verts.2 ⟨rfl, Or.inr ⟨e, mem_splitPorts_fst he, rfl⟩⟩, rfl⟩,
      ⟨_, mem_splitZ_verts.2 ⟨rfl, Or.inr ⟨e, mem_splitPorts_snd he, rfl⟩⟩, rfl⟩, ?_⟩
    intro x hx _
    simp only [splitR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The hubs of the `Z_v`, `v ∈ T`, have one vertex in each `Z_v`, `v ∈ T`. -/
theorem hasOneIn_hubs (H : Digraph W) (T : Finset W) :
    HasOneIn (T.image (fun v => ((v, none) : W × Option (W × W)))) (splitZ H) T := by
  refine ⟨?_, fun v hv => ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_insert_self _ _⟩
  · have : T.image (fun v => ((v, none) : W × Option (W × W))) ∩ (splitZ H v).verts = {(v, none)} := by
      ext ⟨a, o⟩
      rw [Finset.mem_inter, mem_splitZ_verts, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, -, h⟩, rfl, -⟩
        rw [Prod.mk.injEq] at h
        rw [← h.2]
      · intro h
        rw [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨⟨a, hv, rfl⟩, rfl, Or.inl rfl⟩
    rw [this, Finset.card_singleton]

end Split

/-- `IsContractibleArc` is decidable. -/
scoped instance decIsContractibleArc {V : Type} [DecidableEq V] (F : Digraph V) (u v : V) :
    Decidable (IsContractibleArc F u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ F.arcs ∧ ((∀ e ∈ F.arcs, e.1 = u → e = (u, v)) ∨
    (∀ e ∈ F.arcs, e.2 = v → e = (u, v)))))

/-- Two disjoint arcs `0 → 1` and `2 → 3`. -/
def twoArcsD : Digraph ℕ := ⟨{0, 1, 2, 3}, {(0, 1), (2, 3)}, by decide, by decide⟩

/-! ## Arborescences and decompositions -/

/-- The single arc `0 → 1` is an arborescence with root `0`. -/
theorem isArborescence_arcD : IsArborescence arcD 0 := by
  refine ⟨by decide, ⟨?_, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩, by decide, ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun a b => ?_, ⟨⟨0, by decide⟩⟩⟩
    by_cases h : a = b
    · subst h; rfl
    · apply SimpleGraph.Adj.reachable
      rw [underlyingGraph, SimpleGraph.fromRel_adj]
      refine ⟨h, ?_⟩
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      have hab : a ≠ b := fun h' => h (Subtype.ext h')
      simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at ha hb
      simp only [arcD_arcs, Finset.mem_singleton, Prod.mk.injEq]
      omega
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
    decide
  · intro y hy
    simp only [arcD_verts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Paper.Checks.LibCopy.Reachable.refl (by decide)
    · exact Paper.Lib.Reachable.of_arc (by decide)

/-- The one-node arborescence `pointD` in the sense of [CLMS22] (an orientation of a tree). -/
theorem clms_isArborescence_pointD : CLMS22.IsArborescence pointD 0 := by
  have : Subsingleton pointD.verts := ⟨fun a b => Subtype.ext (by
    have ha := a.2; have hb := b.2
    simp only [pointD_verts, Finset.mem_singleton] at ha hb
    rw [ha, hb])⟩
  have : Nonempty pointD.verts := ⟨⟨0, by simp⟩⟩
  refine ⟨⟨⊥, ⟨SimpleGraph.Connected.of_subsingleton, SimpleGraph.IsAcyclic.of_subsingleton⟩, ?_⟩,
    by simp, by simp, ?_⟩
  · intro a b
    simp only [pointD_arcs, Finset.notMem_empty, or_self, iff_false]
    exact fun h => h
  · intro v hv hne
    simp only [pointD_verts, Finset.mem_singleton] at hv
    exact absurd hv hne

/-- The one-node decomposition is a nice arboreal decomposition in the sense of [CLMS22]. -/
theorem clms_isNice_point {V : Type} [DecidableEq V] (D : Digraph V) (hD : D.verts.Nonempty) :
    CLMS22.IsNiceArborealDecomp D pointD (fun _ => ∅) (fun _ => D.verts) := by
  refine ⟨⟨⟨0, clms_isArborescence_pointD⟩, by simp, fun _ _ => ⟨hD, subset_rfl⟩, ?_, ?_, by simp⟩,
    by simp, ?_⟩
  · intro r hr r' hr' hne
    simp only [pointD_verts, Finset.mem_singleton] at hr hr'
    exact absurd (hr.trans hr'.symm) hne
  · intro v hv
    exact ⟨0, by simp, hv⟩
  · intro r _
    simp

/-! ## Linked sets in the sense of [CLMS22] -/

/-- In the bidirected complete digraph on `n` vertices, the set of all vertices is `(k, r)`-linked in
the sense of [CLMS22, Definition 2.16] whenever `0 < r` and `k + r + 1 ≤ n`: deleting at most `k`
vertices leaves a strongly connected digraph with more than `r` vertices. -/
theorem isKRLinked_completeD {n k r : ℕ} (hr : 0 < r) (hn : k + r + 1 ≤ n) :
    CLMS22.IsKRLinked (completeD n) Finset.univ k r := by
  refine ⟨subset_rfl, hr, fun Z hZ => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set X : Finset (Fin n) := Finset.univ \ Z with hX
  have hcomp : CLMS22.IsStrongComponent ((completeD n).deleteVerts Z) X := by
    refine ⟨by simp [hX], ?_, ?_⟩
    · intro u hu v hv
      by_cases h : u = v
      · subst h
        exact ⟨[u], Paper.Lib.isWalk_singleton hu, rfl, rfl⟩
      · refine ⟨[u, v], (isPath_pair ?_).1, rfl, rfl⟩
        rw [Paper.Lib.Digraph.mem_induce_arcs, Paper.Lib.Digraph.mem_deleteVerts_arcs,
          mem_completeD_arcs]
        simp only [Paper.Lib.Digraph.induce_verts, Paper.Lib.Digraph.deleteVerts_verts,
          completeD_verts, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, hX] at hu hv
        exact ⟨⟨h, hu.1, hv.1⟩, by simpa [hX] using hu.1, by simpa [hX] using hv.1⟩
    · intro Y hXY hY
      exfalso
      simp only [Paper.Lib.Digraph.deleteVerts_verts, completeD_verts] at hY
      exact (Finset.ssubset_iff_subset_ne.1 hXY).2 (Finset.Subset.antisymm hXY.1 hY)
  have h1 := hZ.2 X hcomp
  have h2 : (X ∩ Finset.univ).card = n - Z.card := by
    rw [Finset.inter_univ, hX, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  omega

/-! ## The cylindrical grid `G_2` with its cycles and paths -/

/-- The cycle `C_i = v_{i,1} v_{i,2} v_{i,3} v_{i,4}` of `G_2`. -/
def grid2C (i : ℕ) : Digraph (ℕ × ℕ) := cycleGraph [(i, 1), (i, 2), (i, 3), (i, 4)]

/-- The list of the path `P_j` of `G_2`: `v_{1,j} v_{2,j}` for odd `j`, `v_{2,j} v_{1,j}` for even
`j`. -/
def grid2q (j : ℕ) : List (ℕ × ℕ) := if j % 2 = 1 then [(1, j), (2, j)] else [(2, j), (1, j)]

/-- The path `P_j` of `G_2`. -/
def grid2P (j : ℕ) : Digraph (ℕ × ℕ) := listGraph (grid2q j)

/-- `v_{i,j} = (i, j)`. -/
def grid2v (i j : ℕ) : ℕ × ℕ := (i, j)

set_option maxRecDepth 100000 in
/-- `cylGrid 2` is a cylindrical grid of order `2` with the data `grid2C`, `grid2P`, `grid2v`. -/
theorem grid2_data : IsCylGridData (cylGrid 2) 2 grid2C grid2P grid2v := by
  refine ⟨Paper.Lib.Digraph.ext' (by decide) (by decide), ?_, ?_, by decide, by decide, by decide,
    by decide, by decide⟩
  · intro i hi
    refine ⟨[(i, 1), (i, 2), (i, 3), (i, 4)], ?_, rfl⟩
    simp only [Finset.mem_Icc] at hi
    obtain ⟨h1, h2⟩ := hi
    interval_cases i
    · exact ⟨by decide, by decide, (1, 4), (1, 1), rfl, rfl, by decide⟩
    · exact ⟨by decide, by decide, (2, 4), (2, 1), rfl, rfl, by decide⟩
  · intro j hj
    refine ⟨grid2q j, ?_, rfl⟩
    simp only [Finset.mem_Icc] at hj
    obtain ⟨h1, h2⟩ := hj
    interval_cases j <;> decide

end PrelimBAux

open PrelimBAux
open scoped PrelimBAux

/-! ## Non-vacuity witnesses: Section 3.5 -/

/-- Hypotheses of `sec_prelim_expansions.Hwl_counts.classes` (`w = ℓ = 1`). -/
theorem sec_prelim_expansions_Hwl_counts_classes_hyps :
    ∃ (w ℓ : ℕ) (_ : ℕ → Equiv.Perm (Fin w)), 1 ≤ w ∧ 1 ≤ ℓ :=
  ⟨1, 1, fun _ => 1, le_rfl, le_rfl⟩

/-- Hypotheses of `sec_prelim_expansions.Hwl_counts` (`w = 2`, `ℓ = 3`). -/
theorem sec_prelim_expansions_Hwl_counts_hyps :
    ∃ (w ℓ : ℕ) (_ : ℕ → Equiv.Perm (Fin w)), 1 ≤ w ∧ 1 ≤ ℓ :=
  ⟨2, 3, fun _ => 1, by decide, by decide⟩

/-- Hypotheses of `eq_Hwl_count` (`w = ℓ = 1`, where the inequality is an equality: `8 = 8`). -/
theorem eq_Hwl_count_hyps : ∃ (w ℓ : ℕ) (_ : ℕ → Equiv.Perm (Fin w)), 1 ≤ w ∧ 1 ≤ ℓ :=
  ⟨1, 1, fun _ => 1, le_rfl, le_rfl⟩

/-- The `H(w,ℓ)`-expansion `splitD (Hwl w ℓ σ)`, for every `w`, `ℓ`, `σ`. -/
theorem Hwl_expansion (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) :
    IsExpansion (Hwl w ℓ σ) (splitD (Hwl w ℓ σ)) (splitZ (Hwl w ℓ σ)) splitR :=
  isExpansion_split _

/-- Hypotheses of `lem_read_path` (`w = 2`, `ℓ = 1`, identity bijections). -/
theorem lem_read_path_hyps : ∃ (D : Digraph ((ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))))
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (Z : ℕ × Bool × ℕ → Digraph _)
    (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List _),
    1 ≤ w ∧ 1 ≤ ℓ ∧ IsExpansion (Hwl w ℓ σ) D Z R :=
  ⟨_, 2, 1, fun _ => 1, _, _, by decide, le_rfl, Hwl_expansion 2 1 _⟩

/-- Hypotheses of `lem_read_path.step_clusters` (as for `lem_read_path`). -/
theorem lem_read_path_step_clusters_hyps :
    ∃ (D : Digraph ((ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))))
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (Z : ℕ × Bool × ℕ → Digraph _)
    (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List _),
    1 ≤ w ∧ 1 ≤ ℓ ∧ IsExpansion (Hwl w ℓ σ) D Z R :=
  lem_read_path_hyps

/-- Hypotheses of `lem_read_path.step_choose` (as for `lem_read_path`). -/
theorem lem_read_path_step_choose_hyps :
    ∃ (D : Digraph ((ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))))
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (Z : ℕ × Bool × ℕ → Digraph _)
    (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List _),
    1 ≤ w ∧ 1 ≤ ℓ ∧ IsExpansion (Hwl w ℓ σ) D Z R :=
  lem_read_path_hyps

/-- Hypotheses of `lem_read_path.step_linkages`, `lem_read_path.step_good` and (with an index
`j ≤ ℓ`) `lem_read_path.step_cluster_wl`: the expansion `splitD (Hwl 2 1 1)`, the hubs of the `Z_v`
(`v ∈ I_0`, resp. `v ∈ O_ℓ`) as `A(S_0)` and `B(S_ℓ)`, and the path `readPath …` of the proof. -/
theorem lem_read_path_step_linkages_hyps :
    ∃ (D : Digraph ((ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))))
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (Z : ℕ × Bool × ℕ → Digraph _)
    (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List _) (A₀ Bℓ : Finset _),
    1 ≤ w ∧ 1 ≤ ℓ ∧ IsExpansion (Hwl w ℓ σ) D Z R ∧
    HasOneIn A₀ Z (HwlI w 0) ∧ HasOneIn Bℓ Z (HwlO w ℓ) ∧
    ∃ p, p = readPath Z R w ℓ σ A₀ Bℓ ∧ ∃ j, j ≤ ℓ :=
  ⟨_, 2, 1, fun _ => 1, _, _, _, _, by decide, le_rfl, Hwl_expansion 2 1 _,
    hasOneIn_hubs _ _, hasOneIn_hubs _ _, _, rfl, 1, le_rfl⟩

/-- Hypotheses of `lem_read_path.step_cluster_wl` (see `lem_read_path_step_linkages_hyps`). -/
theorem lem_read_path_step_cluster_wl_hyps :
    ∃ (D : Digraph ((ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))))
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (Z : ℕ × Bool × ℕ → Digraph _)
    (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List _) (A₀ Bℓ : Finset _),
    1 ≤ w ∧ 1 ≤ ℓ ∧ IsExpansion (Hwl w ℓ σ) D Z R ∧
    HasOneIn A₀ Z (HwlI w 0) ∧ HasOneIn Bℓ Z (HwlO w ℓ) ∧
    ∃ p, p = readPath Z R w ℓ σ A₀ Bℓ ∧ ∃ j, j ≤ ℓ :=
  lem_read_path_step_linkages_hyps

/-- Hypotheses of `lem_read_path.step_good` (see `lem_read_path_step_linkages_hyps`). -/
theorem lem_read_path_step_good_hyps :
    ∃ (D : Digraph ((ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))))
    (w ℓ : ℕ) (σ : ℕ → Equiv.Perm (Fin w)) (Z : ℕ × Bool × ℕ → Digraph _)
    (R : (ℕ × Bool × ℕ) × (ℕ × Bool × ℕ) → List _) (A₀ Bℓ : Finset _),
    1 ≤ w ∧ 1 ≤ ℓ ∧ IsExpansion (Hwl w ℓ σ) D Z R ∧
    HasOneIn A₀ Z (HwlI w 0) ∧ HasOneIn Bℓ Z (HwlO w ℓ) ∧
    ∃ p, p = readPath Z R w ℓ σ A₀ Bℓ ∧ ∃ j, j ≤ ℓ :=
  lem_read_path_step_linkages_hyps

/-- Hypotheses of `lem_read_path.step_route_exists`: the expansion `splitD arcD` of the single arc
`0 → 1`. -/
theorem lem_read_path_step_route_exists_hyps : ∃ (H : Digraph ℕ) (D : Digraph (ℕ × Option (ℕ × ℕ)))
    (Z : ℕ → Digraph _) (R : ℕ × ℕ → List _), IsExpansion H D Z R ∧ ∃ e, e ∈ H.arcs :=
  ⟨arcD, _, _, _, isExpansion_split arcD, (0, 1), by decide⟩

/-- Hypotheses of `lem_read_path.step_route`: in `splitD arcD`, `Q` runs from the hub of `Z_0` to the
leaf of the arc, `Q'` from the leaf of the arc in `Z_1` to its hub. -/
theorem lem_read_path_step_route_hyps : ∃ (H : Digraph ℕ) (D : Digraph (ℕ × Option (ℕ × ℕ)))
    (Z : ℕ → Digraph _) (R : ℕ × ℕ → List _), IsExpansion H D Z R ∧ ∃ e ∈ H.arcs, ∃ Q Q',
      IsPath (Z e.1) Q ∧ IsPath (Z e.2) Q' ∧ (∃ s, EndsAt Q s ∧ StartsAt (R e) s) ∧
      (∃ t, EndsAt (R e) t ∧ StartsAt Q' t) := by
  have he : ((0 : ℕ), (1 : ℕ)) ∈ arcD.arcs := by decide
  exact ⟨arcD, _, _, _, isExpansion_split arcD, (0, 1), he,
    [(0, none), (0, some (0, 1))], [(1, some (0, 1)), (1, none)],
    PrelimBAux.isPath_pair (splitZ_arc_out (mem_splitPorts_fst he)),
    PrelimBAux.isPath_pair (splitZ_arc_in (mem_splitPorts_snd he)),
    ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Hypotheses of `lem_read_path.step_routes_disjoint`: the expansion of the two disjoint arcs
`0 → 1` and `2 → 3`, with routes from hub to hub. -/
theorem lem_read_path_step_routes_disjoint_hyps : ∃ (H : Digraph ℕ)
    (D : Digraph (ℕ × Option (ℕ × ℕ))) (Z : ℕ → Digraph _) (R : ℕ × ℕ → List _),
    IsExpansion H D Z R ∧ ∃ e ∈ H.arcs, ∃ f ∈ H.arcs, e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧
    ∃ Q Q' Q₁ Q₁', IsPath (Z e.1) Q ∧ IsPath (Z e.2) Q' ∧ IsPath (Z f.1) Q₁ ∧ IsPath (Z f.2) Q₁' := by
  have he : ((0 : ℕ), (1 : ℕ)) ∈ twoArcsD.arcs := by decide
  have hf : ((2 : ℕ), (3 : ℕ)) ∈ twoArcsD.arcs := by decide
  exact ⟨twoArcsD, _, _, _, isExpansion_split twoArcsD, (0, 1), he, (2, 3), hf, by decide, by decide,
    by decide, by decide, _, _, _, _,
    PrelimBAux.isPath_pair (splitZ_arc_out (mem_splitPorts_fst he)),
    PrelimBAux.isPath_pair (splitZ_arc_in (mem_splitPorts_snd he)),
    PrelimBAux.isPath_pair (splitZ_arc_out (mem_splitPorts_fst hf)),
    PrelimBAux.isPath_pair (splitZ_arc_in (mem_splitPorts_snd hf))⟩

/-! ## Non-vacuity witnesses: Section 3.6

`fig_normal.subtree` is a closed claim about the drawn arborescence and has no hypotheses. -/

/-- Hypothesis of `def_dtw.wd`: a digraph with a vertex. -/
theorem def_dtw_wd_hyps : ∃ D : Digraph ℕ, D.verts.Nonempty := ⟨pointD, ⟨0, by simp⟩⟩

set_option maxRecDepth 100000 in
/-- Hypotheses of `fig_normal.reformulation`, with a walk as in its right-hand side: in the directed
triangle `0 → 1 → 2 → 0`, `Θ = {1}`, `Ω = {0}`, and the walk `0 1 2 0`, which leaves `Ω`, returns to it
and meets `Θ`. -/
theorem fig_normal_reformulation_hyps : ∃ (D : Digraph ℕ) (Θ Ω : Finset ℕ), Θ ⊆ D.verts ∧
    Ω ⊆ D.verts ∧ Disjoint Ω Θ ∧ ∃ W, IsWalk D W ∧ (∃ x ∈ Ω, StartsAt W x) ∧
      (∃ y ∈ Ω, EndsAt W y) ∧ ∃ u ∈ W, u ∉ Ω :=
  ⟨cycleD 3, {1}, {0}, by decide, by decide, by decide, [0, 1, 2, 0], by decide, by decide,
    by decide, by decide⟩

/-- Hypotheses of `fig_normal.cycle_in_normal`: in the directed triangle, `Θ = ∅` and `Ω = V(D)` (which
is `∅`-normal), and the cycle `0 1 2`. -/
theorem fig_normal_cycle_in_normal_hyps : ∃ (D : Digraph ℕ) (Θ Ω : Finset ℕ), IsNormal D Θ Ω ∧
    ∃ C, IsCycle (D.deleteVerts Θ) C ∧ ∃ v ∈ C, v ∈ Ω := by
  refine ⟨cycleD 3, ∅, {0, 1, 2}, ⟨by decide, ?_⟩, [0, 1, 2], ⟨by decide, by decide, 2, 0, rfl, rfl,
    by decide⟩, 0, by decide, by decide⟩
  intro W hW _ _ v hv
  have := hW.2.1 v hv
  simp only [Paper.Lib.Digraph.deleteVerts_verts, cycleD_verts] at this
  revert this
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.notMem_empty, not_false_eq_true, and_true,
    Finset.empty_union, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Hypotheses of `prop_linked_path` and `rem_clms.exclude` (`N = 2`, so that the threshold is
`3·3·2 - 4 = 14`): the bidirected complete digraph on `15` vertices, of directed treewidth `14`. -/
theorem prop_linked_path_hyps : ∃ (D : Digraph (Fin 15)) (N : ℕ), 2 ≤ N ∧
    3 * ((N : ℤ) + 1) * (((N / 2 : ℕ) : ℤ) + 1) - 4 ≤ dtw D := by
  refine ⟨completeD (14 + 1), 2, le_rfl, ?_⟩
  rw [dtw_completeD_succ]
  norm_num

/-- Hypotheses of `rem_clms.exclude` (as for `prop_linked_path`). -/
theorem rem_clms_exclude_hyps : ∃ (D : Digraph (Fin 15)) (N : ℕ), 2 ≤ N ∧
    3 * ((N : ℤ) + 1) * (((N / 2 : ℕ) : ℤ) + 1) - 4 ≤ dtw D :=
  prop_linked_path_hyps

/-- Hypotheses of `rem_clms.guarded_iff_normal` (the two vertices of the arc `0 → 1`). -/
theorem rem_clms_guarded_iff_normal_hyps : ∃ (D : Digraph ℕ) (Z S : Finset ℕ), Z ⊆ D.verts ∧
    S ⊆ D.verts :=
  ⟨arcD, {0}, {1}, by decide, by decide⟩

/-- Hypotheses of `rem_clms.gt_iff_subtree`: the arborescence `0 → 1`, its arc, and its vertex `1`. -/
theorem rem_clms_gt_iff_subtree_hyps : ∃ (R : Digraph ℕ) (r₀ : ℕ), IsArborescence R r₀ ∧
    ∃ e ∈ R.arcs, ∃ r, r ∈ R.verts :=
  ⟨arcD, 0, isArborescence_arcD, (0, 1), by decide, 1, by decide⟩

/-- Hypothesis of `rem_clms.width_eq`: the one-node arboreal decomposition of the arc `0 → 1`. -/
theorem rem_clms_width_eq_hyps : ∃ (D : Digraph ℕ) (R : Digraph ℕ) (X : ℕ × ℕ → Finset ℕ)
    (W : ℕ → Finset ℕ), IsArborealDecomp D R X W :=
  ⟨arcD, pointD, _, _, isArborealDecomp_point arcD ⟨0, by decide⟩⟩

/-- Hypothesis of `rem_clms.dtw_eq` and `prop_dtw_bidirected.jrst_dtw`: a digraph with a vertex. -/
theorem rem_clms_dtw_eq_hyps : ∃ D : Digraph ℕ, D.verts.Nonempty := def_dtw_wd_hyps

/-- Hypotheses of `rem_clms.wl_iff_linked`. -/
theorem rem_clms_wl_iff_linked_hyps : ∃ (D : Digraph ℕ) (A : Finset ℕ), A ⊆ D.verts :=
  ⟨arcD, {0, 1}, by decide⟩

/-- Hypothesis of `rem_clms.nice_is_arboreal`: the one-node nice arboreal decomposition (in the sense
of [CLMS22]) of the arc `0 → 1`. -/
theorem rem_clms_nice_is_arboreal_hyps : ∃ (D : Digraph ℕ) (R : Digraph ℕ) (X : ℕ × ℕ → Finset ℕ)
    (W : ℕ → Finset ℕ), CLMS22.IsNiceArborealDecomp D R X W :=
  ⟨arcD, pointD, _, _, clms_isNice_point arcD ⟨0, by decide⟩⟩

/-- Hypotheses of `rem_clms.dichotomy` (`N = 2`). -/
theorem rem_clms_dichotomy_hyps : ∃ (D : Digraph ℕ) (N : ℕ), 2 ≤ N ∧ D.verts.Nonempty :=
  ⟨pointD, 2, le_rfl, ⟨0, by simp⟩⟩

/-- `g(2) = 5`, `g(3) = 7`, `g(4) = 14` (`clmsG`). -/
theorem prelimGrid_eval_clmsG : clmsG 2 = 5 ∧ clmsG 3 = 7 ∧ clmsG 4 = 14 ∧ clmsG 0 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Hypotheses of `rem_clms.second_case` (`N = 2`, `g(2) = 5`): the bidirected complete digraph on `9`
vertices, whose vertex set (`2g(2) - 1 = 9` vertices) is `(4, 4)`-linked. -/
theorem rem_clms_second_case_hyps : ∃ (D : Digraph (Fin 9)) (N : ℕ), 2 ≤ N ∧
    ∃ T, T ⊆ D.verts ∧ T.card = 2 * clmsG N - 1 ∧
      CLMS22.IsKRLinked D T (clmsG N - 1) (clmsG N - 1) :=
  ⟨completeD 9, 2, le_rfl, Finset.univ, subset_rfl, by decide,
    isKRLinked_completeD (n := 9) (k := clmsG 2 - 1) (r := clmsG 2 - 1) (by decide) (by decide)⟩

/-! ## Non-vacuity witnesses: Section 3.7

`fig_butterfly` is a closed claim about the drawn digraphs; `par_butterfly_compose` (an equivalence),
`prop_rst_lower`, `prop_rst_lower.simplify_tw`, `prop_rst_lower.extend_range.K2_tw` and
`prop_dtw_bidirected` have no hypotheses besides type and instance binders. -/

/-- Hypotheses of `par_butterfly_compose.step_swap`: the arc `uv` of `fig:butterfly` (`u = 5`,
`v = 6`), the only arc leaving `u`, and `G'` the whole contraction (which contains the new vertex). -/
theorem par_butterfly_compose_step_swap_hyps : ∃ (F : Digraph ℕ) (u v : ℕ) (h : (u, v) ∈ F.arcs),
    IsContractibleArc F u v ∧ ∃ G' : Digraph ℕ, G'.IsSubgraph (contract F u v h) ∧ u ∈ G'.verts :=
  ⟨figButterflyF, 5, 6, by decide, by decide, _, ⟨subset_rfl, subset_rfl⟩, by decide⟩

/-- Hypotheses of `par_butterfly_compose.step_delete_new`: the subgraph `G'` of the contraction of
`fig:butterfly` induced by the vertices `a, b, c` (without the new vertex). -/
theorem par_butterfly_compose_step_delete_new_hyps : ∃ (F : Digraph ℕ) (u v : ℕ)
    (h : (u, v) ∈ F.arcs), ∃ G' : Digraph ℕ, G'.IsSubgraph (contract F u v h) ∧ u ∉ G'.verts := by
  have h : ((5 : ℕ), (6 : ℕ)) ∈ figButterflyF.arcs := by decide
  refine ⟨figButterflyF, 5, 6, h, (contract figButterflyF 5 6 h).induce {0, 1, 2},
    Paper.Lib.induce_isSubgraph _ _, ?_⟩
  change (5 : ℕ) ∉ figButterflyF.verts.erase 6 ∩ {0, 1, 2}
  decide

/-- Hypothesis of `par_butterfly_compose.step_iterate`: the one-step sequence that contracts `uv` in
`fig:butterfly`. -/
theorem par_butterfly_compose_step_iterate_hyps : ∃ (F G : Digraph ℕ), ButterflyOps F G := by
  have h : ((5 : ℕ), (6 : ℕ)) ∈ figButterflyF.arcs := by decide
  exact ⟨figButterflyF, _, ButterflyOps.contr _ _ 5 6 h (by decide) (ButterflyOps.refl _)⟩

/-- Every digraph is isomorphic to itself. -/
theorem PrelimBAux.isIso_refl {V : Type} (F : Digraph V) : IsIso F F :=
  ⟨id, Set.bijOn_id _, fun _ _ _ _ => Iff.rfl⟩

/-- Every digraph is a butterfly minor of itself. -/
theorem PrelimBAux.isButterflyMinor_refl {V : Type} [DecidableEq V] (F : Digraph V) :
    IsButterflyMinor F F :=
  ⟨F, F, ⟨subset_rfl, subset_rfl⟩, ButterflyContracts.refl _, isIso_refl F⟩

/-- The contraction of `uv` in `fig:butterfly` is a butterfly minor of `F`. -/
theorem PrelimBAux.figButterfly_minor (h : ((5 : ℕ), (6 : ℕ)) ∈ figButterflyF.arcs) :
    IsButterflyMinor (contract figButterflyF 5 6 h) figButterflyF :=
  ⟨figButterflyF, _, ⟨subset_rfl, subset_rfl⟩,
    ButterflyContracts.step _ _ 5 6 h (by decide) (ButterflyContracts.refl _), isIso_refl _⟩

/-- Hypotheses of `par_butterfly_compose.iso_transport`. -/
theorem par_butterfly_compose_iso_transport_hyps : ∃ (G M N : Digraph ℕ), IsIso G M ∧
    IsButterflyMinor N M := by
  have h : ((5 : ℕ), (6 : ℕ)) ∈ figButterflyF.arcs := by decide
  exact ⟨figButterflyF, figButterflyF, _, isIso_refl _, figButterfly_minor h⟩

/-- Hypotheses of `par_butterfly_compose.trans`. -/
theorem par_butterfly_compose_trans_hyps : ∃ (D M N : Digraph ℕ), IsButterflyMinor M D ∧
    IsButterflyMinor N M := by
  have h : ((5 : ℕ), (6 : ℕ)) ∈ figButterflyF.arcs := by decide
  exact ⟨figButterflyF, _, _, figButterfly_minor h, isButterflyMinor_refl _⟩

/-- Hypotheses of `sec_prelim_grid.path_order` (`k = 2`, `j = 2`, `i = 1 < i' = 2`). -/
theorem sec_prelim_grid_path_order_hyps : ∃ (F : Digraph (ℕ × ℕ)) (k : ℕ) (C P : ℕ → Digraph _)
    (v : ℕ → ℕ → ℕ × ℕ), 2 ≤ k ∧ IsCylGridData F k C P v ∧
    ∃ j ∈ Finset.Icc 1 (2 * k), ∃ q, IsPath F q ∧ P j = listGraph q ∧
    ∃ i ∈ Finset.Icc 1 k, ∃ i' ∈ Finset.Icc 1 k, i < i' :=
  ⟨cylGrid 2, 2, grid2C, grid2P, grid2v, le_rfl, grid2_data, 2, by decide, grid2q 2, by decide,
    rfl, 1, by decide, 2, by decide, by decide⟩

/-- Hypotheses of `sec_prelim_grid.vertices_distinct` and `sec_prelim_grid.no_other`. -/
theorem sec_prelim_grid_vertices_distinct_hyps : ∃ (F : Digraph (ℕ × ℕ)) (k : ℕ)
    (C P : ℕ → Digraph _) (v : ℕ → ℕ → ℕ × ℕ), 2 ≤ k ∧ IsCylGridData F k C P v :=
  ⟨cylGrid 2, 2, grid2C, grid2P, grid2v, le_rfl, grid2_data⟩

/-- Hypotheses of `sec_prelim_grid.no_other` (as for `sec_prelim_grid.vertices_distinct`). -/
theorem sec_prelim_grid_no_other_hyps : ∃ (F : Digraph (ℕ × ℕ)) (k : ℕ)
    (C P : ℕ → Digraph _) (v : ℕ → ℕ → ℕ × ℕ), 2 ≤ k ∧ IsCylGridData F k C P v :=
  sec_prelim_grid_vertices_distinct_hyps

/-- Hypotheses of `sec_prelim_grid.iso_unique`: the grid `cylGrid 2` with the data of `grid2_data`, on
both sides. -/
theorem sec_prelim_grid_iso_unique_hyps : ∃ (F F' : Digraph (ℕ × ℕ)) (k : ℕ)
    (C P : ℕ → Digraph _) (v : ℕ → ℕ → ℕ × ℕ) (C' P' : ℕ → Digraph _) (v' : ℕ → ℕ → ℕ × ℕ),
    2 ≤ k ∧ IsCylGridData F k C P v ∧ IsCylGridData F' k C' P' v' :=
  ⟨cylGrid 2, cylGrid 2, 2, grid2C, grid2P, grid2v, grid2C, grid2P, grid2v, le_rfl, grid2_data,
    grid2_data⟩

/-- Hypothesis of `sec_prelim_grid.Gk`, `prop_rst_lower.extend_range.K2_no_grid` and
`prop_grid_lower_bound.step_grid_in_Gk`. -/
theorem sec_prelim_grid_Gk_hyps : ∃ k : ℕ, 2 ≤ k := ⟨2, le_rfl⟩

/-- Every graph is a minor of itself (branch sets are singletons). -/
theorem PrelimBAux.isMinor_refl {W : Type} (X : SimpleGraph W) : IsMinor X X := by
  refine ⟨fun x => {x}, fun x => Set.singleton_nonempty x, fun x y hxy => ?_, fun x => ?_,
    fun x y h => ⟨x, rfl, y, rfl, h⟩⟩
  · exact Set.disjoint_singleton.2 hxy
  · have : Subsingleton ({x} : Set W) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    have : Nonempty ({x} : Set W) := ⟨⟨x, rfl⟩⟩
    exact SimpleGraph.Connected.of_subsingleton

/-- Hypotheses of `sec_prelim_grid.subgraph_is_minor` (the identity map of `K_2`). -/
theorem sec_prelim_grid_subgraph_is_minor_hyps : ∃ (X Y : SimpleGraph (Fin 2)) (f : Fin 2 → Fin 2),
    Function.Injective f ∧ ∀ a b, X.Adj a b → Y.Adj (f a) (f b) :=
  ⟨⊤, ⊤, id, Function.injective_id, fun _ _ h => h⟩

/-- Hypotheses of `sec_prelim_grid.minor_trans` (`K_2` three times). -/
theorem sec_prelim_grid_minor_trans_hyps : ∃ (X Y Z : SimpleGraph (Fin 2)), IsMinor X Y ∧ IsMinor Y Z :=
  ⟨⊤, ⊤, ⊤, isMinor_refl _, isMinor_refl _⟩

/-- Hypothesis of `sec_prelim_grid.minor_card`. -/
theorem sec_prelim_grid_minor_card_hyps : ∃ (X Y : SimpleGraph (Fin 2)), IsMinor X Y :=
  ⟨⊤, ⊤, isMinor_refl _⟩

/-- Hypotheses of `prop_rst_lower.simplify_minor` (`g = 1`; the graph with one vertex and no edge,
whose simplification has the `1 × 1` grid as a minor). -/
theorem prop_rst_lower_simplify_minor_hyps : ∃ (ends : Empty → Sym2 (Fin 1)) (g : ℕ), 1 ≤ g ∧
    IsMinor (gridGraph g) (RST94.simplification ends) := by
  refine ⟨Empty.elim, 1, le_rfl, fun _ => Set.univ, fun _ => Set.univ_nonempty, ?_, fun _ => ?_, ?_⟩
  · intro x y hxy
    exact absurd (Subsingleton.elim x y) hxy
  · have : Subsingleton (Set.univ : Set (Fin 1)) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    have : Nonempty (Set.univ : Set (Fin 1)) := ⟨⟨0, trivial⟩⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro x y h
    exact absurd (Subsingleton.elim x y) h.ne

/-- Hypotheses of `prop_rst_lower.extend_range`, conditional on `prop_rst_lower` (the hypothesis
`∀ k ≥ k₀, HasRSTGraph c k` is the content of the cited result [RST94] and cannot be witnessed by an
explicit construction here): with `k₀ = 2`, `c' = min c (1 / (4 log 2))`, `k = 2`. -/
theorem prop_rst_lower_extend_range_hyps (hRST : Paper.Statements.prop_rst_lower) :
    ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ 2 ≤ k₀ ∧ (∀ k : ℕ, k₀ ≤ k → HasRSTGraph c k) ∧
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ c' * ((k₀ : ℝ) ^ 2 * Real.log k₀) ≤ 1 ∧ ∃ k : ℕ, 2 ≤ k := by
  obtain ⟨c, hc, h⟩ := hRST
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨c, 2, hc, le_rfl, h, min c (1 / (4 * Real.log 2)), lt_min hc (by positivity),
    min_le_left _ _, ?_, 2, le_rfl⟩
  have h1 : min c (1 / (4 * Real.log 2)) ≤ 1 / (4 * Real.log 2) := min_le_right _ _
  have h2 : ((2 : ℕ) : ℝ) ^ 2 * Real.log ((2 : ℕ) : ℝ) = 4 * Real.log 2 := by norm_num
  rw [h2]
  calc min c (1 / (4 * Real.log 2)) * (4 * Real.log 2)
      ≤ 1 / (4 * Real.log 2) * (4 * Real.log 2) := by gcongr
    _ = 1 := by field_simp

/-- Hypotheses of `prop_rst_lower.exists_small_const`. -/
theorem prop_rst_lower_exists_small_const_hyps : ∃ (c : ℝ) (k₀ : ℕ), 0 < c ∧ 2 ≤ k₀ :=
  ⟨1, 2, one_pos, le_rfl⟩

/-- Hypotheses of `prop_rst_lower.extend_range.arith`. -/
theorem prop_rst_lower_extend_range_arith_hyps : ∃ (c' : ℝ) (k k₀ : ℕ), 0 < c' ∧ 2 ≤ k ∧ k < k₀ :=
  ⟨1, 2, 3, one_pos, le_rfl, by decide⟩

/-- Hypothesis of `prop_dtw_bidirected.empty`: a finite type without elements. -/
theorem prop_dtw_bidirected_empty_hyps : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W), IsEmpty W :=
  ⟨Empty, inferInstance, inferInstance, inferInstance⟩

/-- Hypothesis of `prop_grid_lower_bound`, conditional on `thm_grid_main` (the hypothesis says that `f`
is a function as in the Directed Grid Theorem; its satisfiability is the existence of such a function,
which is the main theorem of the paper): the function `f` of `thm_grid_main`, as a real function. -/
theorem prop_grid_lower_bound_hyps (hmain : Paper.Statements.thm_grid_main) :
    ∃ f : ℕ → ℝ, ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      f k ≤ (dtw D : ℝ) → IsButterflyMinor (cylGrid k) D := by
  obtain ⟨f, -, hf⟩ := hmain
  refine ⟨fun k => (f k : ℝ), fun k hk V _ D hD => hf k hk V D ?_⟩
  simp only at hD
  exact_mod_cast hD

/-- Hypothesis of `prop_grid_lower_bound.step_sub`: `↔K_2` as a subgraph of itself. -/
theorem prop_grid_lower_bound_step_sub_hyps : ∃ (U : SimpleGraph (Fin 2)) (F : Digraph (Fin 2)),
    F.IsSubgraph (bidirected U) :=
  ⟨⊤, _, ⟨subset_rfl, subset_rfl⟩⟩

/-- Hypotheses of `prop_grid_lower_bound.step_contract`: the arc `uv` of `fig:butterfly`. -/
theorem prop_grid_lower_bound_step_contract_hyps : ∃ (F : Digraph ℕ) (u v : ℕ)
    (_ : (u, v) ∈ F.arcs), IsContractibleArc F u v :=
  ⟨figButterflyF, 5, 6, by decide, by decide⟩

/-- Hypothesis of `prop_grid_lower_bound.step_iso`. -/
theorem prop_grid_lower_bound_step_iso_hyps : ∃ (G M : Digraph ℕ), IsIso G M :=
  ⟨figButterflyF, figButterflyF, isIso_refl _⟩

/-- Hypothesis of `prop_grid_lower_bound.step_underlying_minor`: `↔K_2` as a butterfly minor of
itself. -/
theorem prop_grid_lower_bound_step_underlying_minor_hyps : ∃ (U : SimpleGraph (Fin 2))
    (M : Digraph (Fin 2)), IsButterflyMinor M (bidirected U) :=
  ⟨⊤, _, isButterflyMinor_refl _⟩

/-- Hypotheses of `prop_grid_lower_bound.step_not_minor` (`k = 2`; a graph with one vertex has no
`2 × 2` grid minor, since two of the four branch sets would meet). -/
theorem prop_grid_lower_bound_step_not_minor_hyps : ∃ (k : ℕ) (U : SimpleGraph (Fin 1)), 2 ≤ k ∧
    ¬ IsMinor (gridGraph k) U := by
  refine ⟨2, ⊥, le_rfl, ?_⟩
  rintro ⟨branch, hne, hdisj, -, -⟩
  obtain ⟨a, ha⟩ := hne (0, 0)
  obtain ⟨b, hb⟩ := hne (0, 1)
  have hab : a = b := Subsingleton.elim a b
  subst hab
  exact Set.disjoint_left.1 (hdisj (0, 0) (0, 1) (by decide)) ha hb

/-! ## Non-vacuity witnesses: cited results of `Paper.Cited.Prelim`

`Paper.Cited.HKMM26a_lem_8_4` is in `Paper.Checks.PrelimWL`; `Paper.Cited.RST94_sec_1` is an existential
claim without hypotheses. -/

/-- Hypotheses of `Paper.Cited.CLMS22_thm_2_17` (`k = 2`). -/
theorem CLMS22_thm_2_17_hyps : ∃ (D : Digraph ℕ) (k : ℕ), D.verts.Nonempty ∧ 2 ≤ k :=
  ⟨pointD, 2, ⟨0, by simp⟩, le_rfl⟩

/-- Hypotheses of `Paper.Cited.CLMS22_thm_2_23` (`k = 2`, `g(2) = 5`): the bidirected complete digraph
on `9` vertices, whose vertex set is a `(4, 4)`-linked set of `2g(2) - 1 = 9` vertices. -/
theorem CLMS22_thm_2_23_hyps : ∃ (D : Digraph (Fin 9)) (k : ℕ), 2 ≤ k ∧ ∃ T : Finset (Fin 9),
    T.card = 2 * clmsG k - 1 ∧ CLMS22.IsKRLinked D T (clmsG k - 1) (clmsG k - 1) :=
  ⟨completeD 9, 2, le_rfl, Finset.univ, by decide,
    isKRLinked_completeD (n := 9) (k := clmsG 2 - 1) (r := clmsG 2 - 1) (by decide) (by decide)⟩

/-- Hypothesis of `Paper.Cited.CLNS26_prop_3_5` (`k = 2`). -/
theorem CLNS26_prop_3_5_hyps : ∃ (D : Digraph ℕ) (_ : ℕ), D.verts.Nonempty :=
  ⟨pointD, 2, ⟨0, by simp⟩⟩

/-- Hypothesis of `Paper.Cited.Johnson2001_2_1`. -/
theorem Johnson2001_2_1_hyps : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W), Nonempty W :=
  ⟨Fin 1, inferInstance, inferInstance, ⟨0⟩⟩

/-- Hypothesis of `prop_rst_lower.extend_range.K2_no_grid`. -/
theorem prop_rst_lower_extend_range_K2_no_grid_hyps : ∃ k : ℕ, 2 ≤ k := sec_prelim_grid_Gk_hyps

/-- Hypothesis of `prop_grid_lower_bound.step_grid_in_Gk`. -/
theorem prop_grid_lower_bound_step_grid_in_Gk_hyps : ∃ k : ℕ, 2 ≤ k := sec_prelim_grid_Gk_hyps

/-- Hypothesis of `prop_dtw_bidirected.jrst_dtw`: a digraph with a vertex. -/
theorem prop_dtw_bidirected_jrst_dtw_hyps : ∃ D : Digraph ℕ, D.verts.Nonempty := def_dtw_wd_hyps

/-- `rem_clms.arborescence_iff`, `rem_clms.arboreal_iff` and `par_butterfly_compose` have no hypotheses;
the right-hand sides of their equivalences hold for small instances: the arc `0 → 1` is an
arborescence, the one-node decomposition of the arc `0 → 1` is an arboreal decomposition, and the
contraction of `uv` in `fig:butterfly` is a butterfly minor of `F`. -/
theorem prelimGrid_iff_sides (h : ((5 : ℕ), (6 : ℕ)) ∈ figButterflyF.arcs) :
    IsArborescence arcD 0 ∧ IsArborealDecomp arcD pointD (fun _ => ∅) (fun _ => arcD.verts) ∧
    IsButterflyMinor (contract figButterflyF 5 6 h) figButterflyF :=
  ⟨isArborescence_arcD, isArborealDecomp_point arcD ⟨0, by decide⟩, figButterfly_minor h⟩

/-! ## Evaluations of the definitions of Sections 3.5-3.7 on small inputs -/

set_option maxRecDepth 100000 in
/-- `H(1,1)` (identity bijection) has `2(ℓ+1)w = 4` vertices and `(ℓ+1)w² + ℓw + w² = 4` arcs, so
`k_H = 8 = 8w²ℓ` (the bound of `eq:Hwl-count` is attained at `w = ℓ = 1`); `H(2,1)` has `8` vertices and
`8 + 2 + 4 = 14` arcs. -/
theorem prelimGrid_eval_Hwl :
    (Hwl 1 1 (fun _ => 1)).verts.card = 4 ∧ (Hwl 1 1 (fun _ => 1)).arcs.card = 4 ∧
    kH (Hwl 1 1 (fun _ => 1)) = 8 ∧
    (Hwl 2 1 (fun _ => 1)).verts.card = 8 ∧ (Hwl 2 1 (fun _ => 1)).arcs.card = 14 := by
  decide

/-- The vertex type of the expansion `splitD (H(w,ℓ))`. -/
abbrev PrelimBAux.HV := (ℕ × Bool × ℕ) × Option ((ℕ × Bool × ℕ) × (ℕ × Bool × ℕ))

set_option synthInstance.maxSize 1000 in
set_option maxRecDepth 100000 in
/-- The objects of the proof of `lem:read-path` on the expansion `splitD (H(1,1))`: the linkage
`𝓟_0 = {R_{b χ_0(b)}}` is the single arc from the leaf of `b_{0,0} a_{1,0}` in `Z_{b_{0,0}}` to its leaf
in `Z_{a_{1,0}}`, and `B(S_0) = st(𝓟_0)`. -/
theorem prelimGrid_eval_readPath :
    (readPath (splitZ (Hwl 1 1 (fun _ => 1))) splitR 1 1 (fun _ => 1) (∅ : Finset HV) ∅).P 0 =
      ({[((0, true, 0), some ((0, true, 0), (1, false, 0))),
        ((1, false, 0), some ((0, true, 0), (1, false, 0)))]} : Finset (List HV)) ∧
    (readPath (splitZ (Hwl 1 1 (fun _ => 1))) splitR 1 1 (fun _ => 1) (∅ : Finset HV) ∅).B 0 =
      ({((0, true, 0), some ((0, true, 0), (1, false, 0)))} : Finset HV) := by
  decide

set_option maxRecDepth 100000 in
/-- `G_2` has `8` vertices and `12` arcs, `G_3` has `18` vertices and `30` arcs, and `cylGrid 2` is a
cylindrical grid of order `2`. -/
theorem prelimGrid_eval_cylGrid :
    (cylGrid 2).verts.card = 8 ∧ (cylGrid 2).arcs.card = 12 ∧
    (cylGrid 3).verts.card = 18 ∧ (cylGrid 3).arcs.card = 30 ∧ IsCylGrid (cylGrid 2) 2 :=
  ⟨by decide, by decide, by decide, by decide, le_rfl, grid2C, grid2P, grid2v, grid2_data⟩

/-- The degree condition of `def:butterfly` on the digraph `F` of `fig:butterfly`: `uv = (5,6)`,
`au = (0,5)` and `vd = (6,3)` may be contracted; `cu = (2,5)` and `cv = (2,6)` may not. -/
theorem prelimGrid_eval_contractible :
    IsContractibleArc figButterflyF 5 6 ∧ IsContractibleArc figButterflyF 0 5 ∧
    IsContractibleArc figButterflyF 6 3 ∧ ¬ IsContractibleArc figButterflyF 2 5 ∧
    ¬ IsContractibleArc figButterflyF 2 6 := by
  decide

/-! ## The witnesses fit the statements

Each example below applies a claim to the corresponding witness, so that a mismatch between a witness
and the hypotheses of the claim would be a type error. -/

section Fit

open Paper.Statements

example (h : sec_prelim_expansions.Hwl_counts.classes) : True := by
  obtain ⟨w, ℓ, σ, h1, h2⟩ := sec_prelim_expansions_Hwl_counts_classes_hyps
  have := h w ℓ σ h1 h2; trivial

example (h : sec_prelim_expansions.Hwl_counts) : True := by
  obtain ⟨w, ℓ, σ, h1, h2⟩ := sec_prelim_expansions_Hwl_counts_hyps
  have := h w ℓ σ h1 h2; trivial

example (h : eq_Hwl_count) : True := by
  obtain ⟨w, ℓ, σ, h1, h2⟩ := eq_Hwl_count_hyps
  have := h w ℓ σ h1 h2; trivial

example (h : lem_read_path) : True := by
  obtain ⟨D, w, ℓ, σ, Z, R, h1, h2, he⟩ := lem_read_path_hyps
  have := h _ D w ℓ σ Z R h1 h2 he; trivial

example (h : lem_read_path.step_clusters) : True := by
  obtain ⟨D, w, ℓ, σ, Z, R, h1, h2, he⟩ := lem_read_path_step_clusters_hyps
  have := h _ D w ℓ σ Z R h1 h2 he; trivial

example (h : lem_read_path.step_choose) : True := by
  obtain ⟨D, w, ℓ, σ, Z, R, h1, h2, he⟩ := lem_read_path_step_choose_hyps
  have := h _ D w ℓ σ Z R h1 h2 he; trivial

example (h : lem_read_path.step_linkages) : True := by
  obtain ⟨D, w, ℓ, σ, Z, R, A₀, Bℓ, h1, h2, he, hA, hB, p, hp, -⟩ := lem_read_path_step_linkages_hyps
  have := h _ D w ℓ σ Z R A₀ Bℓ h1 h2 he hA hB p hp; trivial

example (h : lem_read_path.step_cluster_wl) : True := by
  obtain ⟨D, w, ℓ, σ, Z, R, A₀, Bℓ, h1, h2, he, hA, hB, p, hp, j, hj⟩ :=
    lem_read_path_step_cluster_wl_hyps
  have := h _ D w ℓ σ Z R A₀ Bℓ h1 h2 he hA hB p hp j hj; trivial

example (h : lem_read_path.step_good) : True := by
  obtain ⟨D, w, ℓ, σ, Z, R, A₀, Bℓ, h1, h2, he, hA, hB, p, hp, -⟩ := lem_read_path_step_good_hyps
  have := h _ D w ℓ σ Z R A₀ Bℓ h1 h2 he hA hB p hp; trivial

example (h : lem_read_path.step_route_exists) : True := by
  obtain ⟨H, D, Z, R, he, e, heH⟩ := lem_read_path_step_route_exists_hyps
  have := h _ _ H D Z R he e heH; trivial

example (h : lem_read_path.step_route) : True := by
  obtain ⟨H, D, Z, R, he, e, heH, Q, Q', hQ, hQ', hs, ht⟩ := lem_read_path_step_route_hyps
  have := h _ _ H D Z R he e heH Q Q' hQ hQ' hs ht; trivial

example (h : lem_read_path.step_routes_disjoint) : True := by
  obtain ⟨H, D, Z, R, he, e, heH, f, hfH, h1, h2, h3, h4, Q, Q', Q₁, Q₁', hQ, hQ', hQ₁, hQ₁'⟩ :=
    lem_read_path_step_routes_disjoint_hyps
  have := h _ _ H D Z R he e heH f hfH h1 h2 h3 h4 Q Q' Q₁ Q₁' hQ hQ' hQ₁ hQ₁'; trivial

example (h : def_dtw.wd) : True := by
  obtain ⟨D, hD⟩ := def_dtw_wd_hyps
  have := h _ D hD; trivial

example (h : fig_normal.reformulation) : True := by
  obtain ⟨D, Θ, Ω, h1, h2, h3, -⟩ := fig_normal_reformulation_hyps
  have := h _ D Θ Ω h1 h2 h3; trivial

example (h : fig_normal.cycle_in_normal) : True := by
  obtain ⟨D, Θ, Ω, hn, C, hC, v, hv, hvΩ⟩ := fig_normal_cycle_in_normal_hyps
  have := h _ D Θ Ω hn C hC ⟨v, hv, hvΩ⟩; trivial

example (h : prop_linked_path) : True := by
  obtain ⟨D, N, h1, h2⟩ := prop_linked_path_hyps
  have := h _ D N h1 h2; trivial

example (h : rem_clms.guarded_iff_normal) : True := by
  obtain ⟨D, Z, S, h1, h2⟩ := rem_clms_guarded_iff_normal_hyps
  have := h _ D Z S h1 h2; trivial

example (h : rem_clms.gt_iff_subtree) : True := by
  obtain ⟨R, r₀, hR, e, he, r, hr⟩ := rem_clms_gt_iff_subtree_hyps
  have := h R r₀ hR e he r hr; trivial

example (h : rem_clms.width_eq) : True := by
  obtain ⟨D, R, X, W, hd⟩ := rem_clms_width_eq_hyps
  have := h _ D R X W hd; trivial

example (h : rem_clms.dtw_eq) : True := by
  obtain ⟨D, hD⟩ := rem_clms_dtw_eq_hyps
  have := h _ D hD; trivial

example (h : rem_clms.wl_iff_linked) : True := by
  obtain ⟨D, A, hA⟩ := rem_clms_wl_iff_linked_hyps
  have := h _ D A hA; trivial

example (h : rem_clms.nice_is_arboreal) : True := by
  obtain ⟨D, R, X, W, hn⟩ := rem_clms_nice_is_arboreal_hyps
  have := h _ D R X W hn; trivial

example (h : rem_clms.dichotomy) : True := by
  obtain ⟨D, N, h1, h2⟩ := rem_clms_dichotomy_hyps
  have := h _ D N h1 h2; trivial

example (h : rem_clms.exclude) : True := by
  obtain ⟨D, N, h1, h2⟩ := rem_clms_exclude_hyps
  have := h _ D N h1 h2; trivial

example (h : rem_clms.second_case) : True := by
  obtain ⟨D, N, h1, hT⟩ := rem_clms_second_case_hyps
  have := h _ D N h1 hT; trivial

example (h : par_butterfly_compose.step_swap) : True := by
  obtain ⟨F, u, v, hh, hc, G', hG, hu⟩ := par_butterfly_compose_step_swap_hyps
  have := h _ F u v hh hc G' hG hu; trivial

example (h : par_butterfly_compose.step_delete_new) : True := by
  obtain ⟨F, u, v, hh, G', hG, hu⟩ := par_butterfly_compose_step_delete_new_hyps
  have := h _ F u v hh G' hG hu; trivial

example (h : par_butterfly_compose.step_iterate) : True := by
  obtain ⟨F, G, hops⟩ := par_butterfly_compose_step_iterate_hyps
  have := h _ F G hops; trivial

example (h : par_butterfly_compose.iso_transport) : True := by
  obtain ⟨G, M, N, hiso, hmin⟩ := par_butterfly_compose_iso_transport_hyps
  have := h _ _ _ G M N hiso hmin; trivial

example (h : par_butterfly_compose.trans) : True := by
  obtain ⟨D, M, N, h1, h2⟩ := par_butterfly_compose_trans_hyps
  have := h _ _ _ D M N h1 h2; trivial

example (h : sec_prelim_grid.path_order) : True := by
  obtain ⟨F, k, C, P, v, hk, hd, j, hj, q, hq, hP, i, hi, i', hi', hii⟩ :=
    sec_prelim_grid_path_order_hyps
  have := h _ F k C P v hk hd j hj q hq hP i hi i' hi' hii; trivial

example (h : sec_prelim_grid.vertices_distinct) : True := by
  obtain ⟨F, k, C, P, v, hk, hd⟩ := sec_prelim_grid_vertices_distinct_hyps
  have := h _ F k C P v hk hd; trivial

example (h : sec_prelim_grid.no_other) : True := by
  obtain ⟨F, k, C, P, v, hk, hd⟩ := sec_prelim_grid_no_other_hyps
  have := h _ F k C P v hk hd; trivial

example (h : sec_prelim_grid.iso_unique) : True := by
  obtain ⟨F, F', k, C, P, v, C', P', v', hk, hd, hd'⟩ := sec_prelim_grid_iso_unique_hyps
  have := h _ _ F F' k C P v C' P' v' hk hd hd'; trivial

example (h : sec_prelim_grid.Gk) : True := by
  obtain ⟨k, hk⟩ := sec_prelim_grid_Gk_hyps
  have := h k hk; trivial

example (h : sec_prelim_grid.subgraph_is_minor) : True := by
  obtain ⟨X, Y, f, hf, hadj⟩ := sec_prelim_grid_subgraph_is_minor_hyps
  have := h _ _ X Y f hf hadj; trivial

example (h : sec_prelim_grid.minor_trans) : True := by
  obtain ⟨X, Y, Z, h1, h2⟩ := sec_prelim_grid_minor_trans_hyps
  have := h _ _ _ X Y Z h1 h2; trivial

example (h : sec_prelim_grid.minor_card) : True := by
  obtain ⟨X, Y, hm⟩ := sec_prelim_grid_minor_card_hyps
  have := h _ _ X Y hm; trivial

example (h : prop_rst_lower.simplify_minor) : True := by
  obtain ⟨ends, g, hg, hm⟩ := prop_rst_lower_simplify_minor_hyps
  have := h _ _ ends g hg hm; trivial

example (h : prop_rst_lower.extend_range) (hRST : prop_rst_lower) : True := by
  obtain ⟨c, k₀, hc, hk₀, hall, c', hc', hcc, hlog, k, hk⟩ := prop_rst_lower_extend_range_hyps hRST
  have := h c k₀ hc hk₀ hall c' hc' hcc hlog k hk; trivial

example (h : prop_rst_lower.exists_small_const) : True := by
  obtain ⟨c, k₀, hc, hk⟩ := prop_rst_lower_exists_small_const_hyps
  have := h c k₀ hc hk; trivial

example (h : prop_rst_lower.extend_range.arith) : True := by
  obtain ⟨c', k, k₀, h1, h2, h3⟩ := prop_rst_lower_extend_range_arith_hyps
  have := h c' k k₀ h1 h2 h3; trivial

example (h : prop_rst_lower.extend_range.K2_no_grid) : True := by
  obtain ⟨k, hk⟩ := sec_prelim_grid_Gk_hyps
  have := h k hk; trivial

example (h : prop_dtw_bidirected.jrst_dtw) : True := by
  obtain ⟨D, hD⟩ := rem_clms_dtw_eq_hyps
  have := h _ D hD; trivial

example (h : prop_dtw_bidirected.empty) : True := by
  obtain ⟨W, i1, i2, hE⟩ := prop_dtw_bidirected_empty_hyps
  have := @h W i1 i2 hE; trivial

example (h : prop_grid_lower_bound) (hmain : thm_grid_main) : True := by
  obtain ⟨f, hf⟩ := prop_grid_lower_bound_hyps hmain
  have := h f hf; trivial

example (h : prop_grid_lower_bound.step_sub) : True := by
  obtain ⟨U, F, hF⟩ := prop_grid_lower_bound_step_sub_hyps
  have := h _ U F hF; trivial

example (h : prop_grid_lower_bound.step_contract) : True := by
  obtain ⟨F, u, v, hh, hc⟩ := prop_grid_lower_bound_step_contract_hyps
  have := h _ F u v hh hc; trivial

example (h : prop_grid_lower_bound.step_iso) : True := by
  obtain ⟨G, M, hiso⟩ := prop_grid_lower_bound_step_iso_hyps
  have := h _ _ G M hiso; trivial

example (h : prop_grid_lower_bound.step_underlying_minor) : True := by
  obtain ⟨U, M, hM⟩ := prop_grid_lower_bound_step_underlying_minor_hyps
  have := h _ U _ M hM; trivial

example (h : prop_grid_lower_bound.step_grid_in_Gk) : True := by
  obtain ⟨k, hk⟩ := sec_prelim_grid_Gk_hyps
  have := h k hk; trivial

example (h : prop_grid_lower_bound.step_not_minor) : True := by
  obtain ⟨k, U, hk, hU⟩ := prop_grid_lower_bound_step_not_minor_hyps
  have := h k hk _ U hU; trivial

example (h : Paper.Cited.CLMS22_thm_2_17) : True := by
  obtain ⟨D, k, hD, hk⟩ := CLMS22_thm_2_17_hyps
  have := h _ D k hD hk; trivial

example (h : Paper.Cited.CLMS22_thm_2_23) : True := by
  obtain ⟨D, k, hk, T, hT, hKR⟩ := CLMS22_thm_2_23_hyps
  have := h _ D k hk T hT hKR; trivial

example (h : Paper.Cited.CLNS26_prop_3_5) : True := by
  obtain ⟨D, k, hD⟩ := CLNS26_prop_3_5_hyps
  have := h _ D k hD; trivial

example (h : Paper.Cited.Johnson2001_2_1) : True := by
  obtain ⟨W, i1, i2, hne⟩ := Johnson2001_2_1_hyps
  have := @h W i1 i2 hne ⊥; trivial

end Fit

end Paper.Checks
