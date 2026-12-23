import Paper.Statements.Stage2b
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# An explicit instance of the setting of Section 12 (`Stage2Setting` up to `Stage2Slab`)

The statements of `sec:stage2-slab` to `sec:stage2-check` quantify over the setting of the section
(`Stage2Setting`) and its refinements (`Stage2Normal`, `Stage2Forward`, `Stage2Rows`, `Stage2Cuts`,
`Stage2Slices`, `Stage2Slab`). Their hypotheses force a large instance: the width `w'` of the base path
is at least `w₂'(w, ℓ)` and its length `ℓ'` at least `ℓ₂'(w, ℓ)`, with `w ≥ 1`, `ℓ ≥ 2`. This file
builds such an instance explicitly, for `w = 1`, `ℓ = 2`, as a parametric construction whose proofs do
not evaluate the (huge) sizes.

Vertices are triples `(i, j, s) : ℕ × ℕ × Bool`: cluster index `i`, slot `j`, side `s` (`false` for the
interface `A`, `true` for `B`).
* Cluster `S_i` (of width `W`): the vertices `(i, j, s)` with `j < W`, with all arcs between distinct
  vertices; `A(S_i) = {(i, j, false)}`, `B(S_i) = {(i, j, true)}`; the joining linkage `𝓟_i` consists of
  the arcs `(i, j, true) → (i+1, j, false)`. Every arc of the base path goes from an index to the same
  or the next index.
* The rows: for each slot `j` of a block of `r₂` slots, the path from `(ℓ', j, true)` that jumps back
  through vertices `(c, j, false)` with strictly decreasing indices `c`, visiting the first six bands of
  the two end windows and one cluster of the first middle stretch, and ends at `(0, j, false)`.
* The forward paths: for each slot `j < w₂'`, the path `(0,j,false), (0,j,true), (1,j,false), …,
  (ℓ',j,true)` along the base path.
* The digraph `D` is the union of the base path and of the rows; `𝓡₀ = 𝓚 = 𝓡` (the rows are already
  minimal: every row crosses every index threshold once, by a single arc, which is the only way back).
* The chain of cuts and the slices are the threshold sets `{v^± : f(v) ≥ c}`.
-/

namespace Paper.Checks.S2b

open Paper.Defs Paper.Lib

/-- The vertex type of the instance: cluster index, slot, side. -/
abbrev V3 := ℕ × ℕ × Bool

/-! ## Clusters and the base path -/

/-- The vertices of the cluster `i` of width `W`. -/
def clV (W i : ℕ) : Finset V3 := {i} ×ˢ (Finset.range W ×ˢ Finset.univ)

theorem mem_clV {W i : ℕ} {v : V3} : v ∈ clV W i ↔ v.1 = i ∧ v.2.1 < W := by
  obtain ⟨a, b, c⟩ := v
  simp only [clV, Finset.mem_product, Finset.mem_singleton, Finset.mem_range, Finset.mem_univ,
    and_true]

/-- The cluster `i` of width `W`: all arcs between distinct vertices of `clV W i`. -/
def clS (W i : ℕ) : Digraph V3 where
  verts := clV W i
  arcs := (clV W i ×ˢ clV W i).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact he.1
  loopless := fun e he => (Finset.mem_filter.1 he).2

theorem mem_clS_arcs {W i : ℕ} {e : V3 × V3} :
    e ∈ (clS W i).arcs ↔ e.1 ∈ clV W i ∧ e.2 ∈ clV W i ∧ e.1 ≠ e.2 := by
  simp [clS, and_assoc]

/-- The interface `A` of the cluster `i`. -/
def clA (W i : ℕ) : Finset V3 := {i} ×ˢ (Finset.range W ×ˢ {false})

/-- The interface `B` of the cluster `i`. -/
def clB (W i : ℕ) : Finset V3 := {i} ×ˢ (Finset.range W ×ˢ {true})

theorem mem_clA {W i : ℕ} {v : V3} : v ∈ clA W i ↔ v.1 = i ∧ v.2.1 < W ∧ v.2.2 = false := by
  obtain ⟨a, b, c⟩ := v
  simp only [clA, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

theorem mem_clB {W i : ℕ} {v : V3} : v ∈ clB W i ↔ v.1 = i ∧ v.2.1 < W ∧ v.2.2 = true := by
  obtain ⟨a, b, c⟩ := v
  simp only [clB, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

/-- The joining linkage from the cluster `i` to the cluster `i+1`. -/
def clP (W i : ℕ) : Finset (List V3) :=
  (Finset.range W).image (fun j => [(i, j, true), (i + 1, j, false)])

theorem mem_clP {W i : ℕ} {Q : List V3} :
    Q ∈ clP W i ↔ ∃ j < W, Q = [(i, j, true), (i + 1, j, false)] := by
  simp [clP, eq_comm]

/-- The base path of width `W`, with the cluster `i` placed at the index `i + o`. -/
def baseD (W o : ℕ) : WLData V3 :=
  ⟨fun i => clS W (i + o), fun i => clA W (i + o), fun i => clB W (i + o), fun i => clP W (i + o)⟩

@[simp] theorem baseD_S (W o i : ℕ) : (baseD W o).S i = clS W (i + o) := rfl
@[simp] theorem baseD_A (W o i : ℕ) : (baseD W o).A i = clA W (i + o) := rfl
@[simp] theorem baseD_B (W o i : ℕ) : (baseD W o).B i = clB W (i + o) := rfl
@[simp] theorem baseD_P (W o i : ℕ) : (baseD W o).P i = clP W (i + o) := rfl

theorem mem_part_verts {W o a b : ℕ} {v : V3} :
    v ∈ ((baseD W o).part a b).verts ↔ a + o ≤ v.1 ∧ v.1 ≤ b + o ∧ v.2.1 < W := by
  simp only [WLData.part, Digraph.union, Digraph.biUnion, baseD, clS, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_Icc, mem_clV, linkGraph, listGraph, Finset.mem_Ico,
    List.mem_toFinset, mem_clP]
  constructor
  · rintro (⟨i, ⟨h1, h2⟩, h3, h4⟩ | ⟨Q, ⟨i, ⟨h1, h2⟩, j, hj, rfl⟩, hv⟩)
    · omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp <;> omega
  · rintro ⟨h1, h2, h3⟩
    exact Or.inl ⟨v.1 - o, ⟨by omega, by omega⟩, by omega, h3⟩

theorem mem_part_arcs {W o a b : ℕ} {e : V3 × V3} :
    e ∈ ((baseD W o).part a b).arcs ↔
      (∃ i, a ≤ i ∧ i ≤ b ∧ e.1 ∈ clV W (i + o) ∧ e.2 ∈ clV W (i + o) ∧ e.1 ≠ e.2) ∨
      (∃ i, a ≤ i ∧ i < b ∧ ∃ j < W, e = ((i + o, j, true), (i + o + 1, j, false))) := by
  simp only [WLData.part, Digraph.union, Digraph.biUnion, baseD, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_Icc, mem_clS_arcs, linkGraph, Finset.mem_Ico, mem_clP]
  constructor
  · rintro (⟨i, ⟨h1, h2⟩, h3⟩ | ⟨Q, ⟨i, ⟨h1, h2⟩, j, hj, rfl⟩, he⟩)
    · exact Or.inl ⟨i, h1, h2, h3⟩
    · rw [mem_listGraph_arcs] at he
      simp [listArcs] at he
      exact Or.inr ⟨i, h1, h2, j, hj, he.1⟩
  · rintro (⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, j, hj, rfl⟩)
    · exact Or.inl ⟨i, ⟨h1, h2⟩, h3⟩
    · refine Or.inr ⟨_, ⟨i, ⟨h1, h2⟩, j, hj, rfl⟩, ?_⟩
      rw [mem_listGraph_arcs]
      simp [listArcs]

/-- Every arc of the base path goes from an index to the same or a larger index. -/
theorem part_arc_mono {W o a b : ℕ} {e : V3 × V3} (he : e ∈ ((baseD W o).part a b).arcs) :
    e.1.1 ≤ e.2.1 := by
  rcases mem_part_arcs.1 he with ⟨i, -, -, h1, h2, -⟩ | ⟨i, -, -, j, -, rfl⟩
  · rw [mem_clV] at h1 h2; omega
  · simp


theorem card_clA (W i : ℕ) : (clA W i).card = W := by simp [clA]

theorem card_clB (W i : ℕ) : (clB W i).card = W := by simp [clB]

theorem clA_subset (W i : ℕ) : clA W i ⊆ clV W i := by
  intro v hv; rw [mem_clA] at hv; rw [mem_clV]; exact ⟨hv.1, hv.2.1⟩

theorem clB_subset (W i : ℕ) : clB W i ⊆ clV W i := by
  intro v hv; rw [mem_clB] at hv; rw [mem_clV]; exact ⟨hv.1, hv.2.1⟩

theorem disjoint_clA_clB (W i j : ℕ) : Disjoint (clA W i) (clB W j) := by
  rw [Finset.disjoint_left]; intro v h1 h2
  rw [mem_clA] at h1; rw [mem_clB] at h2; rw [h1.2.2] at h2; exact Bool.false_ne_true h2.2.2

/-- The interface `A` of a cluster is well-linked to `B` in the cluster: pair the slots of `X ⊆ A` and
`Y ⊆ B` in increasing order and join them by single arcs. -/
theorem wellLinked_cl (W i : ℕ) : WellLinkedTo (clS W i) (clA W i) (clB W i) := by
  intro X hX Y hY hc
  have hXi : Set.InjOn (fun v : V3 => v.2.1) X := by
    intro u hu v hv h
    have hu' := mem_clA.1 (hX hu); have hv' := mem_clA.1 (hX hv)
    obtain ⟨a, b, c⟩ := u; obtain ⟨a', b', c'⟩ := v
    simp only at hu' hv' h; simp only [hu'.1, hv'.1, h, hu'.2.2, hv'.2.2]
  have hYi : Set.InjOn (fun v : V3 => v.2.1) Y := by
    intro u hu v hv h
    have hu' := mem_clB.1 (hY hu); have hv' := mem_clB.1 (hY hv)
    obtain ⟨a, b, c⟩ := u; obtain ⟨a', b', c'⟩ := v
    simp only at hu' hv' h; simp only [hu'.1, hv'.1, h, hu'.2.2, hv'.2.2]
  have hxk : (X.image (fun v : V3 => v.2.1)).card = X.card := Finset.card_image_of_injOn hXi
  have hyk : (Y.image (fun v : V3 => v.2.1)).card = X.card := by
    rw [Finset.card_image_of_injOn hYi]; exact hc.symm
  set ex := (X.image (fun v : V3 => v.2.1)).orderEmbOfFin hxk
  set ey := (Y.image (fun v : V3 => v.2.1)).orderEmbOfFin hyk
  have hxm : ∀ t, (i, ex t, false) ∈ X ∧ ex t < W := by
    intro t
    obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hxk t)
    have hv' := mem_clA.1 (hX hv)
    obtain ⟨a, b, c⟩ := v
    simp only at hv' hve
    rw [← hve, ← hv'.1, ← hv'.2.2]; exact ⟨hv, hv'.2.1⟩
  have hym : ∀ t, (i, ey t, true) ∈ Y ∧ ey t < W := by
    intro t
    obtain ⟨v, hv, hve⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hyk t)
    have hv' := mem_clB.1 (hY hv)
    obtain ⟨a, b, c⟩ := v
    simp only at hv' hve
    rw [← hve, ← hv'.1, ← hv'.2.2]; exact ⟨hv, hv'.2.1⟩
  have hinj : Function.Injective (fun t : Fin X.card => [(i, ex t, false), (i, ey t, true)]) := by
    intro t t' h
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at h
    exact ex.injective h.1
  refine ⟨Finset.univ.image (fun t : Fin X.card => [(i, ex t, false), (i, ey t, true)]),
    ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [isPath_pair, mem_clS_arcs, mem_clV, mem_clV]
    exact ⟨⟨rfl, (hxm t).2⟩, ⟨rfl, (hym t).2⟩, by simp⟩
  · intro Q hQ Q' hQ' hne
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hQ'
    have htt : t ≠ t' := fun h => hne (by rw [h])
    have h1 : ex t ≠ ex t' := fun h => htt (ex.injective h)
    have h2 : ey t ≠ ey t' := fun h => htt (ey.injective h)
    simp [Finset.disjoint_left, h1, h2]
  · intro Q hQ
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨_, (hxm t).1, rfl⟩, ⟨_, (hym t).1, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem card_clP (W i : ℕ) : (clP W i).card = W := by
  rw [clP, Finset.card_image_of_injective, Finset.card_range]
  intro j j' h; simpa using h

theorem linkVerts_clP {W i : ℕ} {v : V3} (hv : v ∈ linkVerts (clP W i)) :
    (v.1 = i ∧ v.2.2 = true ∨ v.1 = i + 1 ∧ v.2.2 = false) ∧ v.2.1 < W := by
  obtain ⟨Q, hQ, hvQ⟩ := mem_linkVerts.1 hv
  obtain ⟨j, hj, rfl⟩ := mem_clP.1 hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ
  rcases hvQ with rfl | rfl <;> simp [hj]

/-- The base path is a path of well-linked sets of width `W` in every digraph containing its union. -/
theorem isWLPath_baseD {D : Digraph V3} {W o a b : ℕ} (hW : 1 ≤ W) (hab : a ≤ b)
    (hD : ((baseD W o).part a b).IsSubgraph D) : IsWLPath D (baseD W o) W a b := by
  have hS : ∀ i, a ≤ i → i ≤ b → (clS W (i + o)).IsSubgraph D := by
    intro i h1 h2
    refine IsSubgraph.trans ?_ hD
    refine IsSubgraph.trans ?_ (isSubgraph_union_left _ _)
    exact isSubgraph_biUnion (f := fun i => clS W (i + o)) (Finset.mem_Icc.2 ⟨h1, h2⟩)
  refine ⟨hW, hab, hS, ?_, ?_, ?_, ?_⟩
  · intro i j _ _ _ _ hij
    show Disjoint (clV W (i + o)) (clV W (j + o))
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_clV] at h1 h2; omega
  · intro i _ _
    exact ⟨clA_subset _ _, clB_subset _ _, disjoint_clA_clB _ _ _, card_clA _ _, card_clB _ _,
      wellLinked_cl _ _⟩
  · intro i j _ _ _ _ hij
    show Disjoint (linkVerts (clP W (i + o))) (linkVerts (clP W (j + o)))
    rw [Finset.disjoint_left]; intro v h1 h2
    have h1 := linkVerts_clP h1; have h2 := linkVerts_clP h2
    rcases h1.1 with h | h <;> rcases h2.1 with h' | h' <;> simp_all
  · intro i hi hib
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, card_clP _ _, ?_⟩
    · intro Q hQ
      obtain ⟨j, hj, rfl⟩ := mem_clP.1 hQ
      rw [isPath_pair]
      exact hD.2 (mem_part_arcs.2 (Or.inr ⟨i, hi, hib, j, hj, rfl⟩))
    · intro Q hQ Q' hQ' hne
      obtain ⟨j, hj, rfl⟩ := mem_clP.1 hQ
      obtain ⟨j', hj', rfl⟩ := mem_clP.1 hQ'
      have : j ≠ j' := fun h => hne (by rw [h])
      simp [Finset.disjoint_left, this]
    · intro Q hQ
      obtain ⟨j, hj, rfl⟩ := mem_clP.1 hQ
      refine ⟨⟨(i + o, j, true), ?_, rfl⟩, ⟨(i + o + 1, j, false), ?_, rfl⟩⟩
      · rw [baseD_B, mem_clB]; exact ⟨rfl, hj, rfl⟩
      · rw [baseD_A, mem_clA]; exact ⟨by simp; omega, hj, rfl⟩
    · intro Q hQ
      obtain ⟨j, hj, rfl⟩ := mem_clP.1 hQ
      refine ⟨by simp [InternallyDisjoint, innerVerts], by simp [InternallyDisjoint, innerVerts],
        fun h _ _ hi1 hi2 => ?_⟩
      show Disjoint _ (clV W (h + o))
      rw [Finset.disjoint_left]; intro v hv hv'
      rw [mem_clV] at hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp at hv' <;> omega

/-- The base path is in normal form: every cluster vertex lies on an `A`-`B` arc of its cluster, and
every joining path is a single arc. -/
theorem isNormalForm_baseD (W o a b : ℕ) : IsNormalForm (baseD W o) a b := by
  refine ⟨fun i _ _ v hv => ?_, fun i _ _ Q hQ => ?_⟩
  · have hv' := mem_clV.1 hv
    obtain ⟨n, j, s⟩ := v
    simp only at hv'
    obtain ⟨rfl, hj⟩ := hv'
    refine ⟨[(i + o, j, false), (i + o, j, true)], ?_,
      ⟨⟨(i + o, j, false), ?_, rfl⟩, ⟨(i + o, j, true), ?_, rfl⟩⟩, by cases s <;> simp⟩
    · rw [isPath_pair, baseD_S, mem_clS_arcs, mem_clV, mem_clV]; simp [hj]
    · rw [baseD_A, mem_clA]; exact ⟨rfl, hj, rfl⟩
    · rw [baseD_B, mem_clB]; exact ⟨rfl, hj, rfl⟩
  · obtain ⟨j, -, rfl⟩ := mem_clP.1 hQ; rfl

/-! ## Lists along which the cluster index strictly decreases -/

/-- The cluster index strictly decreases along the list. -/
def DecIdx (l : List V3) : Prop := l.Pairwise (fun u v => v.1 < u.1)

theorem listArcs_cons_cons (x y : V3) (t : List V3) :
    listArcs (x :: y :: t) = (x, y) :: listArcs (y :: t) := rfl

theorem DecIdx.arc {l : List V3} (h : DecIdx l) {e : V3 × V3} (he : e ∈ listArcs l) :
    e.2.1 < e.1.1 := by
  have h' : List.Pairwise (fun u v : V3 => v.1 < u.1) [e.1, e.2] :=
    List.Pairwise.sublist (mem_listArcs.1 he).sublist h
  exact (List.pairwise_pair (R := fun u v : V3 => v.1 < u.1)).1 h'

theorem DecIdx.nodup {l : List V3} (h : DecIdx l) : l.Nodup :=
  h.imp (fun {u v} huv => by rintro rfl; exact lt_irrefl _ huv)

theorem DecIdx.le_head {b : V3} {t : List V3} (h : DecIdx (b :: t)) {x : V3} (hx : x ∈ b :: t) :
    x.1 ≤ b.1 := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact le_rfl
  · exact (List.rel_of_pairwise_cons h hx).le

/-- A list that starts above the index `m` and ends at or below it has a crossing arc. -/
theorem exists_cross (m : ℕ) : ∀ (l : List V3) (x y : V3), l.head? = some x →
    l.getLast? = some y → m < x.1 → y.1 ≤ m → ∃ e ∈ listArcs l, m < e.1.1 ∧ e.2.1 ≤ m
  | [], _, _, h, _, _, _ => by simp at h
  | [a], x, y, hx, hy, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
    subst hx; subst hy; omega
  | a :: b :: t, x, y, hx, hy, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    by_cases hb : b.1 ≤ m
    · exact ⟨(a, b), by rw [listArcs_cons_cons]; exact List.mem_cons_self, h1, hb⟩
    · obtain ⟨e, he, he1, he2⟩ := exists_cross m (b :: t) b y rfl
        (by rw [List.getLast?_cons_cons] at hy; exact hy) (by omega) h2
      exact ⟨e, by rw [listArcs_cons_cons]; exact List.mem_cons_of_mem _ he, he1, he2⟩

/-- Along a list with strictly decreasing index, the crossing arc at an index is unique. -/
theorem cross_unique (m : ℕ) : ∀ (l : List V3), DecIdx l → ∀ e ∈ listArcs l, ∀ e' ∈ listArcs l,
    m < e.1.1 → e.2.1 ≤ m → m < e'.1.1 → e'.2.1 ≤ m → e = e'
  | [], _, e, he, _, _, _, _, _, _ => by simp [listArcs] at he
  | [a], _, e, he, _, _, _, _, _, _ => by simp [listArcs] at he
  | a :: b :: t, hl, e, he, e', he', h1, h2, h3, h4 => by
    rw [listArcs_cons_cons] at he he'
    have hbt : DecIdx (b :: t) := (List.pairwise_cons.1 hl).2
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · rfl
    · have := hbt.le_head (fst_mem_of_mem_listArcs he'); simp only at h2; omega
    · have := hbt.le_head (fst_mem_of_mem_listArcs he); simp only at h4; omega
    · exact cross_unique m (b :: t) hbt e he e' he' h1 h2 h3 h4

/-- Minimality from the index: if the arcs of `G` never decrease the index, every path of `𝓡` has
strictly decreasing index, starts above and ends at or below the head of every arc of `𝓡`, then `𝓡` is
`G`-minimal. (Every `st(𝓡)`-`en(𝓡)`-path of `D(𝓡 ∪ G)` uses the crossing arc of some row at the index of
the head of `e`; each row has only one, so without `e` at most `|𝓡| - 1` disjoint paths remain.) -/
theorem isMinimalWrt_of_index {G : Digraph V3} {R : Finset (List V3)}
    (hG : ∀ e ∈ G.arcs, e.1.1 ≤ e.2.1) (hdec : ∀ Q ∈ R, DecIdx Q)
    (hst : ∀ x ∈ starts R, ∀ e ∈ (linkGraph R).arcs, e.2.1 < x.1)
    (hen : ∀ y ∈ ends R, ∀ e ∈ (linkGraph R).arcs, y.1 ≤ e.2.1) : IsMinimalWrt G R := by
  rintro e he - ⟨L, hL, hcard⟩
  obtain ⟨Qe, hQe, heQe⟩ := mem_linkGraph_arcs.1 he
  have heQe' : e ∈ listArcs Qe := (mem_listGraph_arcs.1 heQe).1
  have hcross : ∀ Q' ∈ L, ∃ Q ∈ R, ∃ f ∈ listArcs Q, f ∈ listArcs Q' ∧ f ≠ e ∧ e.2.1 < f.1.1 ∧
      f.2.1 ≤ e.2.1 := by
    intro Q' hQ'
    obtain ⟨⟨x, hx, hsx⟩, ⟨y, hy, hey⟩⟩ := hL.2 Q' hQ'
    obtain ⟨f, hf, hf1, hf2⟩ := exists_cross e.2.1 Q' x y hsx hey (hst x hx e he) (hen y hy e he)
    have hfarc : f ∈ ((linkUnion R G).deleteArc e).arcs := IsPath.mem_arcs (hL.1.1 Q' hQ') hf
    simp only [Digraph.deleteArc, Finset.mem_erase, linkUnion, Digraph.union,
      Finset.mem_union] at hfarc
    obtain ⟨hfe, hfR | hfG⟩ := hfarc
    · obtain ⟨Q, hQ, hfQ⟩ := mem_linkGraph_arcs.1 hfR
      exact ⟨Q, hQ, f, (mem_listGraph_arcs.1 hfQ).1, hf, hfe, hf1, hf2⟩
    · exact absurd (hG f hfG) (by omega)
  choose! φ hφR f hfQ hfQ' hfe hf1 hf2 using hcross
  have hmaps : Set.MapsTo φ (L : Set (List V3)) (R.erase Qe : Set (List V3)) := by
    intro Q' hQ'
    refine Finset.mem_erase.2 ⟨fun h => hfe Q' hQ' ?_, hφR Q' hQ'⟩
    have hfQe := hfQ Q' hQ'; rw [h] at hfQe
    exact cross_unique e.2.1 Qe (hdec Qe hQe) _ hfQe e heQe' (hf1 Q' hQ') (hf2 Q' hQ')
      ((hdec Qe hQe).arc heQe') le_rfl
  have hinj : Set.InjOn φ (L : Set (List V3)) := by
    intro Q₁ h₁ Q₂ h₂ h
    have hQ := hdec _ (hφR Q₁ h₁)
    have hf2' := hfQ Q₂ h₂; rw [← h] at hf2'
    have heq := cross_unique e.2.1 _ hQ _ (hfQ Q₁ h₁) _ hf2' (hf1 Q₁ h₁) (hf2 Q₁ h₁) (hf1 Q₂ h₂)
      (hf2 Q₂ h₂)
    exact IsLinkage.eq_of_mem hL.1 h₁ h₂ (fst_mem_of_mem_listArcs (hfQ' Q₁ h₁))
      (heq ▸ fst_mem_of_mem_listArcs (hfQ' Q₂ h₂))
  have hle := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_erase_of_mem hQe, hcard] at hle
  have : 0 < R.card := Finset.card_pos.2 ⟨Qe, hQe⟩
  omega


/-! ## Threshold sets: cuts, `Bef`, `X`, simple rows -/

theorem auxSeq_cons (a : V3) (Q : List V3) :
    auxSeq (a :: Q) = (a, false) :: (a, true) :: auxSeq Q := rfl

theorem length_auxSeq_cons (a : V3) (Q : List V3) :
    (auxSeq (a :: Q)).length = (auxSeq Q).length + 2 := by
  rw [auxSeq_cons]; simp

theorem fst_mem_of_mem_auxSeq {Q : List V3} {x : V3 × Bool} (h : x ∈ auxSeq Q) : x.1 ∈ Q := by
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact hy

/-- A row is simple at a set `Ω` that contains both copies of the vertices with a property `P` and no
other copies, if `P` is closed under going back along the row. -/
theorem isSimpleAt_of {Ω : Finset (V3 × Bool)} {P : V3 → Prop} (hΩ : ∀ v b, (v, b) ∈ Ω ↔ P v) :
    ∀ Q : List V3, Q.Pairwise (fun x y => P y → P x) → IsSimpleAt Q Ω
  | [], _ => ⟨0, le_rfl, fun i h => by simp [auxSeq] at h⟩
  | a :: Q, hQ => by
    obtain ⟨hha, hQ'⟩ := List.pairwise_cons.1 hQ
    obtain ⟨L, hL, hLi⟩ := isSimpleAt_of hΩ Q hQ'
    by_cases hPa : P a
    · refine ⟨L + 2, by rw [length_auxSeq_cons]; omega, fun i hi => ?_⟩
      rcases i with _ | _ | k
      · show (a, false) ∈ Ω ↔ _; rw [hΩ]; simp [hPa]
      · show (a, true) ∈ Ω ↔ _; rw [hΩ]; simp [hPa]
      · rw [length_auxSeq_cons] at hi
        show (auxSeq Q)[k] ∈ Ω ↔ _
        rw [hLi k (by omega)]; omega
    · refine ⟨0, Nat.zero_le _, fun i hi => ?_⟩
      simp only [Nat.not_lt_zero, iff_false]
      intro hmem
      have hm := List.getElem_mem hi
      generalize (auxSeq (a :: Q))[i] = x at hmem hm
      obtain ⟨v, b⟩ := x
      have hv : v ∈ a :: Q := fst_mem_of_mem_auxSeq hm
      rw [hΩ] at hmem
      rcases List.mem_cons.1 hv with h | hv
      · exact hPa (h ▸ hmem)
      · exact hPa (hha v hv hmem)

section Threshold

variable {R : Finset (List V3)} {G : Digraph V3}

/-- The threshold set `{v^-, v^+ | v ∈ V(Γ), f(v) ≥ c}` of the residual digraph of `𝓡` and `G`
(`Γ = D(𝓡 ∪ G)`), for the index `f(v) = v.1`. -/
def cutGe (R : Finset (List V3)) (G : Digraph V3) (c : ℕ) : Finset (V3 × Bool) :=
  ((linkUnion R G).verts.filter (fun v => c ≤ v.1)) ×ˢ Finset.univ

theorem mem_cutGe {c : ℕ} {v : V3} {b : Bool} :
    (v, b) ∈ cutGe R G c ↔ v ∈ (linkUnion R G).verts ∧ c ≤ v.1 := by
  simp [cutGe]

theorem cutGe_subset (c : ℕ) : cutGe R G c ⊆ (residual R G).verts := by
  rintro ⟨v, b⟩ h
  rw [mem_cutGe] at h
  exact Finset.mem_product.2 ⟨h.1, Finset.mem_univ _⟩

theorem cutGe_anti {c c' : ℕ} (h : c ≤ c') : cutGe R G c' ⊆ cutGe R G c := by
  rintro ⟨v, b⟩ hv
  rw [mem_cutGe] at hv ⊢
  exact ⟨hv.1, h.trans hv.2⟩

/-- Threshold sets are cuts when the arcs of `G` do not decrease the index and the arcs of the rows
decrease it. -/
theorem isCut_cutGe (hG : ∀ e ∈ G.arcs, e.1.1 ≤ e.2.1)
    (hR : ∀ e ∈ (linkGraph R).arcs, e.2.1 < e.1.1) (c : ℕ) : IsCut R G (cutGe R G c) := by
  refine ⟨cutGe_subset c, fun a ha hl => ?_⟩
  obtain ⟨h1, h2⟩ := hl
  simp only [Paper.Defs.residual, resN1, resN2, resN3, resN4, Finset.mem_union, Finset.mem_image] at ha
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

theorem befSet_cutGe (c : ℕ) :
    befSet R G (cutGe R G c) = (linkUnion R G).verts.filter (fun v => c ≤ v.1) := by
  ext v; simp [befSet, mem_cutGe]

theorem xSet_cutGe (c : ℕ) : xSet R G (cutGe R G c) = ∅ := by
  ext v; simp only [xSet, Finset.mem_filter, mem_cutGe, Finset.notMem_empty, iff_false]
  tauto

theorem isSimpleAt_cutGe (c : ℕ) {Q : List V3} (hQ : DecIdx Q)
    (hQΓ : ∀ v ∈ Q, v ∈ (linkUnion R G).verts) : IsSimpleAt Q (cutGe R G c) := by
  refine isSimpleAt_of (P := fun v => v ∈ (linkUnion R G).verts ∧ c ≤ v.1)
    (fun v b => mem_cutGe) Q ?_
  exact List.Pairwise.imp_of_mem (fun {x y} hx _ hxy hy => ⟨hQΓ x hx, by
    have := hy.2; omega⟩) hQ

end Threshold


/-! ## The parameters of the instance (`w = 1`, `ℓ = 2`, `L = 3`) -/

/-- `r₂(1,2) = 2^{139} 3^8 L^{20} = 2^{139} 3^{28}`: the number of rows. -/
irreducible_def rN : ℕ := 2 ^ 139 * 3 ^ 28

/-- `w₂'(1,2) = 2^{211} 3^{11} L^{30} = 2^{211} 3^{41}`: the number of forward paths. -/
irreducible_def hN : ℕ := 2 ^ 211 * 3 ^ 41

/-- The width of the base path: `w₂'` slots for the forward paths and `r₂` slots for the rows. -/
irreducible_def WN : ℕ := hN + rN

/-- `b = 4r₂ + 4m₁` at `(1,2)`. -/
irreducible_def bN : ℕ := 4 * rN + 4 * 9437184

/-- `s = (2r₂+1)ℓ + 4` at `(1,2)`. -/
irreducible_def sN : ℕ := (2 * rN + 1) * 2 + 4

/-- The period `bg + s` of the layout (`g = h₀L = 27648`). -/
irreducible_def perN : ℕ := bN * 27648 + sN

/-- The length `ℓ' = ℓ₂'(1,2) = (P+2)(bg+s)` of the base path (`P = 768`). -/
irreducible_def LpN : ℕ := 770 * perN

/-- `omega` after replacing the large constants by variables (`omega` does not treat them as atoms
reliably). -/
macro "omegaN" : tactic => `(tactic| (
  generalize perN = _P at *
  generalize bN = _B at *
  generalize sN = _S at *
  generalize LpN = _L at *
  generalize rN = _R at *
  generalize hN = _H at *
  generalize WN = _W at *
  omega))

theorem perN_ge : 27648 ≤ perN := by
  rw [perN_def, bN_def]; nlinarith [Nat.zero_le rN]

theorem rN_ge : 110592 ≤ rN := by rw [rN_def]; norm_num

theorem hN_ge : 110592 ≤ hN := by rw [hN_def]; norm_num

theorem closingDelta_one_two : closingDelta 1 2 = 1 / 442368 := by
  norm_num [closingDelta, closingN1, closingL]

theorem densA_one_two : densA 3 3 (1 / 442368) = 1769472 := by
  rw [densA]; norm_num

theorem closingR2_one_two : closingR2 1 2 = rN := by
  rw [rN_def]
  norm_num [closingR2, closingNStar, closingDelta_one_two, closingW0, closingL, densNStar, densH1,
    densNu, densEps, densK, densA_one_two]

theorem closingW2_one_two : closingW2 1 2 = hN := by
  rw [hN_def]
  norm_num [closingW2, closingR2, closingNStar, closingGamma, closingDelta_one_two, closingW0,
    closingL, densNStar, densH1, densNu, densEps, densK, densGamma, densA_one_two]

theorem closingEll2_one_two : closingEll2 1 2 = LpN := by
  have hP : closingP 1 2 = 768 := by norm_num [closingP, closingK2, closingL]
  have hG : closingG 1 2 = 27648 := by norm_num [closingG, closingH0, closingL]
  have hM : closingM1 1 2 = 9437184 := by norm_num [closingM1, closingL]
  have h : LpN = 770 * ((4 * rN + 4 * 9437184) * 27648 + ((2 * rN + 1) * 2 + 4)) := by
    rw [LpN_def, perN_def, bN_def, sN_def]
  unfold closingEll2 closingB closingS
  rw [closingR2_one_two, hP, hG, hM, h]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  ring

/-! ## Rows and forward paths -/

/-- The indices visited by every row after its start: the first six bands of the window `W^∘` (the
first window of `T_{P+1}`, `P + 1 = 769`), one cluster of the first window of the middle stretch `T₁`,
the first six bands of `W₀` (the first window of `T₀`), and the cluster `0`. -/
def rowIdx : List ℕ :=
  [769 * perN + 16, 769 * perN + 13, 769 * perN + 10, 769 * perN + 7, 769 * perN + 4,
    769 * perN + 1, perN + 1, 16, 13, 10, 7, 4, 1, 0]

/-- The row of slot `j`: from `(ℓ', j, B)` back through the indices `rowIdx` (side `A`). -/
def rowN (j : ℕ) : List V3 := (LpN, j, true) :: rowIdx.map (fun c => (c, j, false))

theorem rowIdx_pairwise : rowIdx.Pairwise (· > ·) := by
  have := perN_ge
  rw [← List.isChain_iff_pairwise]
  simp only [rowIdx, List.isChain_cons_cons, List.isChain_singleton, and_true, gt_iff_lt]
  omega

theorem rowIdx_lt {c : ℕ} (hc : c ∈ rowIdx) : c < LpN := by
  have := perN_ge
  simp only [rowIdx, List.mem_cons, List.not_mem_nil, or_false] at hc
  rw [LpN_def]; omega

theorem rowN_dec (j : ℕ) : DecIdx (rowN j) := by
  unfold DecIdx rowN
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨fun x hx => ?_, rowIdx_pairwise⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact rowIdx_lt hc

theorem mem_rowN {j : ℕ} {v : V3} :
    v ∈ rowN j ↔ v = (LpN, j, true) ∨ ∃ c ∈ rowIdx, v = (c, j, false) := by
  simp [rowN, eq_comm]

theorem rowN_le {j : ℕ} {v : V3} (hv : v ∈ rowN j) : v.1 ≤ LpN ∧ v.2.1 = j := by
  rcases mem_rowN.1 hv with rfl | ⟨c, hc, rfl⟩
  · exact ⟨le_rfl, rfl⟩
  · exact ⟨(rowIdx_lt hc).le, rfl⟩

theorem rowN_head (j : ℕ) : StartsAt (rowN j) (LpN, j, true) := rfl

theorem rowN_last (j : ℕ) : EndsAt (rowN j) (0, j, false) := rfl

theorem rowN_injective : Function.Injective rowN := by
  intro j j' h; simp only [rowN, List.cons.injEq, Prod.mk.injEq] at h; exact h.1.2.1

/-- The rows: one for each slot `j ∈ [w₂', w₂' + r₂)`. -/
def R0N : Finset (List V3) := (Finset.Ico hN WN).image rowN

theorem card_R0N : R0N.card = rN := by
  rw [R0N, Finset.card_image_of_injective _ rowN_injective, Nat.card_Ico, WN_def]; omega

theorem mem_R0N {Q : List V3} : Q ∈ R0N ↔ ∃ j, hN ≤ j ∧ j < WN ∧ rowN j = Q := by
  simp [R0N, and_assoc]

/-- The forward path of slot `j` through the clusters `0, …, n-1`. -/
def fwdL : ℕ → ℕ → List V3
  | 0, _ => []
  | n + 1, j => fwdL n j ++ [(n, j, false), (n, j, true)]

theorem mem_fwdL {n j : ℕ} {v : V3} : v ∈ fwdL n j ↔ v.1 < n ∧ v.2.1 = j := by
  induction n with
  | zero => simp [fwdL]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := v
    simp only [fwdL, List.mem_append, ih, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false]
    cases c <;> simp <;> omega

theorem fwdL_getLast (n j : ℕ) : EndsAt (fwdL (n + 1) j) (n, j, true) := by
  simp [EndsAt, fwdL]

theorem fwdL_head (n j : ℕ) : StartsAt (fwdL (n + 1) j) (0, j, false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fwdL]
    exact (startsAt_append_of_ne_nil (fun h => by simp [StartsAt, h] at ih)).2 ih

theorem fwdL_injective (n : ℕ) : Function.Injective (fwdL (n + 1)) := by
  intro j j' h
  have h1 := fwdL_head n j; rw [h] at h1
  have h2 := fwdL_head n j'
  simp only [StartsAt] at h1 h2; rw [h1] at h2; simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.2.1

/-! ## The digraphs -/

/-- The union `D₀` of the base path (its clusters `0, …, ℓ'`). -/
def D0N : Digraph V3 := (baseD WN 0).part 0 LpN

/-- The digraph `D`: the base path and the rows. -/
def DN : Digraph V3 := D0N.union (linkGraph R0N)

theorem mem_D0N_verts {v : V3} : v ∈ D0N.verts ↔ v.1 ≤ LpN ∧ v.2.1 < WN := by
  rw [D0N, mem_part_verts]; omega

theorem D0N_arc_mono {e : V3 × V3} (he : e ∈ D0N.arcs) : e.1.1 ≤ e.2.1 := part_arc_mono he

theorem WN_pos : 1 ≤ WN := by have := hN_ge; rw [WN_def]; omega

theorem rowN_mem_D0N {j : ℕ} (hj : j < WN) {v : V3} (hv : v ∈ rowN j) : v ∈ D0N.verts := by
  rw [mem_D0N_verts]; have := rowN_le hv; exact ⟨this.1, this.2 ▸ hj⟩

/-- A list without repetitions that belongs to a family is a path of the union of the family. -/
theorem isPath_linkGraph_self {R : Finset (List V3)} {Q : List V3} (hQ : Q ∈ R) (hne : Q ≠ [])
    (hnd : Q.Nodup) : IsPath (linkGraph R) Q := by
  refine ⟨isWalk_iff_listArcs.2 ⟨hne, fun v hv => mem_linkVerts.2 ⟨Q, hQ, hv⟩, fun e he => ?_⟩, hnd⟩
  refine mem_linkGraph_arcs.2 ⟨Q, hQ, mem_listGraph_arcs.2 ⟨he, ?_⟩⟩
  have := List.Nodup.sublist (mem_listArcs.1 he).sublist hnd
  simpa using this

theorem rowN_arc {e : V3 × V3} (he : e ∈ (linkGraph R0N).arcs) :
    e.2.1 < e.1.1 ∧ e.1.1 ≤ LpN := by
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  obtain ⟨j, -, -, rfl⟩ := mem_R0N.1 hQ
  have he' := (mem_listGraph_arcs.1 heQ).1
  exact ⟨(rowN_dec j).arc he', (rowN_le (fst_mem_of_mem_listArcs he')).1⟩

theorem R0N_disjoint : (R0N : Set (List V3)).Pairwise
    (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) := by
  intro Q hQ Q' hQ' hne
  obtain ⟨j, -, -, rfl⟩ := mem_R0N.1 hQ
  obtain ⟨j', -, -, rfl⟩ := mem_R0N.1 hQ'
  rw [Finset.disjoint_left]; intro v hv hv'
  rw [List.mem_toFinset] at hv hv'
  exact hne (by rw [← (rowN_le hv).2, (rowN_le hv').2])

theorem isLinkage_R0N : IsLinkage (linkGraph R0N) R0N := by
  refine ⟨fun Q hQ => ?_, R0N_disjoint⟩
  obtain ⟨j, -, -, rfl⟩ := mem_R0N.1 hQ
  exact isPath_linkGraph_self hQ (by simp [rowN]) (rowN_dec j).nodup

theorem starts_R0N {x : V3} (hx : x ∈ starts R0N) : x.1 = LpN := by
  obtain ⟨Q, hQ, hx⟩ := mem_starts.1 hx
  obtain ⟨j, -, -, rfl⟩ := mem_R0N.1 hQ
  rw [StartsAt.unique hx (rowN_head j)]

theorem ends_R0N {y : V3} (hy : y ∈ ends R0N) : y.1 = 0 := by
  obtain ⟨Q, hQ, hy⟩ := mem_ends.1 hy
  obtain ⟨j, -, -, rfl⟩ := mem_R0N.1 hQ
  rw [EndsAt.unique hy (rowN_last j)]

theorem isMinimalWrt_R0N {G : Digraph V3} (hG : ∀ e ∈ G.arcs, e.1.1 ≤ e.2.1) :
    IsMinimalWrt G R0N := by
  refine isMinimalWrt_of_index hG (fun Q hQ => ?_) (fun x hx e he => ?_) (fun y hy e he => ?_)
  · obtain ⟨j, -, -, rfl⟩ := mem_R0N.1 hQ; exact rowN_dec j
  · rw [starts_R0N hx]; have := rowN_arc he; omega
  · rw [ends_R0N hy]; exact Nat.zero_le _

/-- The forward paths: one for each slot `j < w₂'`, through all clusters `0, …, ℓ'`. -/
def FN : Finset (List V3) := (Finset.range hN).image (fwdL (LpN + 1))

theorem card_FN : FN.card = hN := by
  rw [FN, Finset.card_image_of_injective _ (fwdL_injective _), Finset.card_range]

theorem isPath_fwdL {j : ℕ} (hj : j < WN) : ∀ n ≤ LpN, IsPath D0N (fwdL (n + 1) j)
  | 0, _ => by
    show IsPath D0N [(0, j, false), (0, j, true)]
    rw [isPath_pair, D0N, mem_part_arcs]
    exact Or.inl ⟨0, le_rfl, Nat.zero_le _, by rw [mem_clV]; exact ⟨rfl, hj⟩,
      by rw [mem_clV]; exact ⟨rfl, hj⟩, by simp⟩
  | n + 1, hn => by
    rw [fwdL]
    refine IsPath.append (isPath_fwdL hj n (by omega)) ?_ (fwdL_getLast n j) rfl ?_ ?_
    · rw [isPath_pair, D0N, mem_part_arcs]
      exact Or.inl ⟨n + 1, by omega, hn, by rw [mem_clV]; exact ⟨rfl, hj⟩,
        by rw [mem_clV]; exact ⟨rfl, hj⟩, by simp⟩
    · rw [D0N, mem_part_arcs]
      exact Or.inr ⟨n, Nat.zero_le _, by omega, j, hj, by simp⟩
    · intro v hv hv'
      rw [mem_fwdL] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
      rcases hv' with rfl | rfl <;> simp at hv

theorem mem_FN {Q : List V3} : Q ∈ FN ↔ ∃ j < hN, fwdL (LpN + 1) j = Q := by
  simp [FN]

theorem isXYLinkage_FN : IsXYLinkage D0N (clA WN 0) (clB WN LpN) FN := by
  have hhW : hN ≤ WN := by rw [WN_def]; omega
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_FN.1 hQ
    exact isPath_fwdL (by omega) LpN le_rfl
  · obtain ⟨j, -, rfl⟩ := mem_FN.1 hQ
    obtain ⟨j', -, rfl⟩ := mem_FN.1 hQ'
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [List.mem_toFinset, mem_fwdL] at hv hv'
    exact hne (by rw [← hv.2, hv'.2])
  · obtain ⟨j, hj, rfl⟩ := mem_FN.1 hQ
    refine ⟨⟨_, ?_, fwdL_head LpN j⟩, ⟨_, ?_, fwdL_getLast LpN j⟩⟩
    · rw [mem_clA]; exact ⟨rfl, show j < WN by omega, rfl⟩
    · rw [mem_clB]; exact ⟨rfl, show j < WN by omega, rfl⟩

theorem FN_arc_mono {e : V3 × V3} (he : e ∈ (linkGraph FN).arcs) : e.1.1 ≤ e.2.1 := by
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  exact D0N_arc_mono (IsPath.mem_arcs (isXYLinkage_FN.1.1 Q hQ) (mem_listGraph_arcs.1 heQ).1)

theorem isXYLinkage_R0N : IsXYLinkage DN (clB WN LpN) (clA WN 0) R0N := by
  refine ⟨IsLinkage.mono (isSubgraph_union_right _ _) isLinkage_R0N, fun Q hQ => ?_⟩
  obtain ⟨j, hj1, hj2, rfl⟩ := mem_R0N.1 hQ
  refine ⟨⟨_, ?_, rowN_head j⟩, ⟨_, ?_, rowN_last j⟩⟩
  · rw [mem_clB]; exact ⟨rfl, hj2, rfl⟩
  · rw [mem_clA]; exact ⟨rfl, hj2, rfl⟩

/-! ## The setting and its refinements -/

/-- The setting `Stage2Setting` for `w = 1`, `ℓ = 2`: the base path of width `w₂' + r₂` and length
`ℓ' = ℓ₂'`, and `𝓚 = 𝓡₀` the `r₂` rows. -/
def σN : Stage2Setting V3 where
  D := DN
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
  K := R0N
  hK := isXYLinkage_R0N
  hKcard := by rw [closingR2_one_two, card_R0N]
  R0 := R0N
  hR0 := subset_rfl
  hR0card := by rw [card_R0N, closingR2_one_two]

/-- The normalized setting: the base path is already in normal form. -/
def τN : Stage2Normal V3 where
  toStage2Setting := σN
  nf := baseD WN 0
  hnf := σN.hbase
  hnf_normal := isNormalForm_baseD _ _ _ _
  hnf_A := rfl
  hnf_B := rfl
  hnf_sub := isSubgraph_refl _

/-- The forward paths. -/
def ρN : Stage2Forward V3 where
  toStage2Normal := τN
  F := FN
  hF := isXYLinkage_FN
  hFcard := by rw [card_FN]; exact closingW2_one_two.symm

/-- The rows: `𝓡 = 𝓡₀`, which is `D₀`-minimal and `𝓕`-minimal. -/
def rowsN : Stage2Rows V3 where
  toStage2Forward := ρN
  R := R0N
  hR := ⟨IsLinkage.mono (isSubgraph_union_left _ _) isLinkage_R0N, ⟨rfl, rfl, rfl⟩,
    isMinimalWrt_R0N (fun _ he => D0N_arc_mono he)⟩
  hRF := isMinimalWrt_R0N (fun _ he => FN_arc_mono he)

/-! ## The layout of the instance -/

theorem σN_r : σN.r = rN := card_R0N

theorem σN_b : σN.b = bN := by
  show 4 * σN.r + 4 * closingM1 1 2 = bN
  rw [σN_r, bN_def]; norm_num [closingM1, closingL]

theorem σN_s : σN.s = sN := by
  show (2 * σN.r + 1) * 2 + 4 = sN
  rw [σN_r, sN_def]

/-- The layout of the instance: `ℓ = 2`, `h₀ = 9216`, `b = bN`, `s = sN`, `P = 768`. -/
def layN : LayoutParams := ⟨2, 9216, bN, sN, 768⟩

theorem σN_layout : σN.layout = layN := by
  show (⟨2, closingH0 1 2, σN.b, σN.s, closingP 1 2⟩ : LayoutParams) = layN
  rw [σN_b, σN_s]
  have h1 : closingH0 1 2 = 9216 := by norm_num [closingH0, closingL]
  have h2 : closingP 1 2 = 768 := by norm_num [closingP, closingK2, closingL]
  rw [h1, h2]; rfl

theorem layN_g : layN.g = 27648 := rfl

theorem layN_period : layN.period = perN := by
  simp only [LayoutParams.period, LayoutParams.g, layN, Nat.reduceAdd, Nat.reduceMul]
  rw [perN_def]

theorem layN_window (t k : ℕ) :
    layN.window t k = (t * perN + k * 27648 + 1, t * perN + (k + 1) * 27648) := by
  show (t * layN.period + k * layN.g + 1, t * layN.period + (k + 1) * layN.g) = _
  rw [layN_period, layN_g]

theorem layN_spacer (t : ℕ) :
    layN.spacer t = (t * perN + bN * 27648 + 1, (t + 1) * perN) := by
  show (t * layN.period + bN * layN.g + 1, (t + 1) * layN.period) = _
  rw [layN_period, layN_g]

theorem layN_band (t k p : ℕ) :
    layN.band t k p =
      (t * perN + k * 27648 + (p - 1) * 3 + 1, t * perN + k * 27648 + (p - 1) * 3 + 2) := by
  show (t * layN.period + k * layN.g + (p - 1) * (2 + 1) + 1,
    t * layN.period + k * layN.g + (p - 1) * (2 + 1) + 2) = _
  rw [layN_period, layN_g]

theorem σN_cP : σN.cP = 768 := by
  show closingP 1 2 = 768; norm_num [closingP, closingK2, closingL]

theorem σN_cH0 : σN.cH0 = 9216 := by
  show closingH0 1 2 = 9216; norm_num [closingH0, closingL]

theorem σN_w0 : σN.w0 = 3 := rfl

theorem σN_cK2 : σN.cK2 = 192 := by
  show closingK2 1 2 = 192; norm_num [closingK2, closingL]

theorem σN_cM1 : σN.cM1 = 9437184 := by
  show closingM1 1 2 = 9437184; norm_num [closingM1, closingL]

theorem σN_cN1 : σN.cN1 = 110592 := by
  show closingN1 1 2 = 110592; norm_num [closingN1, closingL]

theorem perN_eq : perN = bN * 27648 + sN := perN_def

theorem sN_ge : 6 ≤ sN := by rw [sN_def]; omega

theorem bN_ge : 4 * 9437184 ≤ bN := by rw [bN_def]; omega

theorem LpN_eq : LpN = 770 * perN := LpN_def

/-! ## The chain of cuts and the slices -/

/-- `Γ = D(𝓡 ∪ D₀)` of the instance. -/
abbrev ΓN : Digraph V3 := linkUnion R0N D0N

theorem mem_ΓN_verts {v : V3} : v ∈ ΓN.verts ↔ v.1 ≤ LpN ∧ v.2.1 < WN := by
  rw [← mem_D0N_verts]
  constructor
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨Q, hQ, hv⟩ := mem_linkVerts.1 h
      obtain ⟨j, -, hj, rfl⟩ := mem_R0N.1 hQ
      exact rowN_mem_D0N hj hv
    · exact h
  · exact fun h => Finset.mem_union_right _ h

theorem isCut_cutGeN (c : ℕ) : IsCut R0N D0N (cutGe R0N D0N c) :=
  isCut_cutGe (fun _ he => D0N_arc_mono he) (fun _ he => (rowN_arc he).1) c

/-- The chain of cuts: `Ω_i = {v^± : f(v) ≥ ℓ' + 1 - i}`, `0 ≤ i ≤ ℓ' + 1`. -/
def cutsN : Stage2Cuts V3 where
  toStage2Rows := rowsN
  M := LpN + 1
  Ω := fun i => cutGe R0N D0N (LpN + 1 - i)
  hchain := by
    refine ⟨?_, ?_, fun i _ => cutGe_anti (by omega), fun i _ => isCut_cutGeN _⟩
    · ext ⟨v, b⟩
      simp only [Nat.sub_zero, mem_cutGe, Finset.notMem_empty, iff_false, not_and, not_le]
      intro hv; rw [mem_ΓN_verts] at hv; omega
    · ext ⟨v, b⟩
      simp only [Nat.sub_self, mem_cutGe, Nat.zero_le, and_true]
      simp only [Paper.Defs.residual, Finset.mem_product, Finset.mem_univ, and_true]
      exact Iff.rfl
  hsep := by
    intro e he _
    have h := rowN_arc he
    refine ⟨LpN + 1 - e.1.1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [mem_cutGe]
      refine ⟨Finset.mem_union_left _ ((linkGraph R0N).arcs_sub e he).1, by omega⟩
    · rw [mem_cutGe]; omega

/-- The index `m_t = min J_t` of the slice `Ω^{(t)}`. -/
def mN (t : ℕ) : ℕ := t * perN + bN * 27648 + 1

/-- The slices: `Ω^{(t)} = {v^± : f(v) ≥ m_t + 1}`. -/
def slN (t : ℕ) : Finset (V3 × Bool) := cutGe R0N D0N (mN t + 1)

theorem befN (c : ℕ) :
    rowsN.Bef (cutGe R0N D0N c) = ΓN.verts.filter (fun v => c ≤ v.1) := befSet_cutGe c

theorem mem_befN {c : ℕ} {v : V3} :
    v ∈ rowsN.Bef (cutGe R0N D0N c) ↔ v.1 ≤ LpN ∧ v.2.1 < WN ∧ c ≤ v.1 := by
  rw [befN, Finset.mem_filter, mem_ΓN_verts, and_assoc]

theorem isSlice_cutGeN (m : ℕ) : rowsN.IsSlice (cutGe R0N D0N (m + 1)) m := by
  refine ⟨⟨cutGe_subset _, fun a ha => (isCut_cutGeN _).2 a ?_⟩, ?_, ?_, ?_⟩
  · simp only [Paper.Defs.residual, Finset.mem_union]; exact Or.inr ha
  · show (xSet R0N D0N _).card ≤ _; rw [xSet_cutGe]; simp
  · refine le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le _)
    rw [Finset.filter_eq_empty_iff]
    rintro i - ⟨hi, v, hv, hvb⟩
    have hv' := mem_clV.1 hv; rw [mem_befN] at hvb; omega
  · refine le_of_eq_of_le (Finset.card_eq_zero.2 ?_) (Nat.zero_le _)
    rw [Finset.filter_eq_empty_iff]
    rintro i hi ⟨hmi, v, hv, hvb⟩
    have hv' := mem_clV.1 hv; rw [Finset.mem_range] at hi
    change i < LpN + 1 at hi
    exact hvb (mem_befN.2 ⟨by simp at hv'; omega, hv'.2, by simp at hv'; omega⟩)

theorem nonSimple_cutGeN (c : ℕ) : rowsN.nonSimple (cutGe R0N D0N c) = ∅ := by
  ext Q
  simp only [Stage2Rows.nonSimple, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hQ hns
  obtain ⟨j, -, hj, rfl⟩ := mem_R0N.1 hQ
  exact hns (isSimpleAt_cutGe c (rowN_dec j)
    (fun v hv => Finset.mem_union_right _ (rowN_mem_D0N hj hv)))

/-- The slices of `eq:stage2-nested`. -/
def slicesN : Stage2Slices V3 where
  toStage2Cuts := cutsN
  sl := slN
  m := mN
  hsl := by
    have hlay : cutsN.layout = layN := σN_layout
    refine ⟨fun t _ => isSlice_cutGeN _, fun t _ => cutGe_anti ?_, fun t _ => ?_, fun t _ => ?_⟩
    · have : (t + 1) * perN = t * perN + perN := by ring
      unfold mN; omega
    · rw [hlay, layN_spacer, ivSet, Finset.mem_Icc]
      have := sN_ge; have : (t + 1) * perN = t * perN + perN := by ring
      have := perN_eq; unfold mN; omega
    · show (rowsN.nonSimple (cutGe R0N D0N (mN t + 1))).card < 3
      rw [nonSimple_cutGeN]; simp

/-! ## Good windows and the slab -/

theorem mem_partN {I : ℕ × ℕ} {v : V3} :
    v ∈ τN.partV I ↔ I.1 ≤ v.1 ∧ v.1 ≤ I.2 ∧ v.2.1 < WN := by
  show v ∈ ((baseD WN 0).part I.1 I.2).verts ↔ _
  rw [mem_part_verts]; simp

theorem slicesN_partV (I : ℕ × ℕ) : slicesN.partV I = τN.partV I := rfl

theorem slicesN_Bef (t : ℕ) : slicesN.Bef (slicesN.sl t) = rowsN.Bef (cutGe R0N D0N (mN t + 1)) :=
  rfl

theorem slicesN_layout : slicesN.layout = layN := σN_layout

theorem slicesN_cP : slicesN.cP = 768 := σN_cP

theorem slicesN_b : slicesN.b = bN := σN_b

theorem mul_perN_le {j : ℕ} (hj : j ≤ 769) : j * perN ≤ 769 * perN := Nat.mul_le_mul_right _ hj

theorem pred_mul_perN {j : ℕ} (hj : 1 ≤ j) : (j - 1) * perN + perN = j * perN := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

/-- In the instance, every window of the layout is good. -/
theorem goodN {j k : ℕ} (hj : j ≤ 769) (hk : k < bN) : slicesN.IsGoodWindow j k := by
  have h1 := mul_perN_le hj
  have hper := perN_eq; have hs := sN_ge; have hL := LpN_eq
  refine ⟨by rw [slicesN_cP]; omega, by rw [slicesN_b]; exact hk, fun hj1 => ?_, fun _ => ?_⟩
  · have h2 := pred_mul_perN hj1
    intro v hv
    rw [slicesN_partV, slicesN_layout, layN_window, mem_partN] at hv
    rw [slicesN_Bef, mem_befN]
    unfold mN
    simp only at hv ⊢
    have : (k + 1) * 27648 ≤ bN * 27648 := Nat.mul_le_mul_right _ hk
    refine ⟨?_, hv.2.2, ?_⟩
    · generalize j * perN = B at *; generalize (j - 1) * perN = A at *; omegaN
    · generalize j * perN = B at *; generalize (j - 1) * perN = A at *; omegaN
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [slicesN_partV, slicesN_layout, layN_window, mem_partN] at hv
    rw [slicesN_Bef, mem_befN] at hv'
    have : (k + 1) * 27648 ≤ bN * 27648 := Nat.mul_le_mul_right _ hk
    unfold mN at hv'; simp only at hv hv'
    generalize j * perN = B at *; omegaN

theorem bN_pos : 0 < bN := by have := bN_ge; omega

/-- The full setting of the slab: the good windows `W₀` and `W^∘` are the first windows of `T₀` and
`T_{P+1}`. -/
def slabN : Stage2Slab V3 where
  toStage2Slices := slicesN
  k0 := 0
  kc := 0
  hk0 := goodN (by omega) bN_pos
  hkc := by
    show slicesN.IsGoodWindow (closingP 1 2 + 1) 0
    rw [show closingP 1 2 = 768 by norm_num [closingP, closingK2, closingL]]
    exact goodN le_rfl bN_pos

theorem slabN_cP : slabN.cP = 768 := σN_cP

theorem slabN_layout : slabN.layout = layN := σN_layout

theorem slabN_sl (t : ℕ) : slabN.sl t = cutGe R0N D0N (mN t + 1) := rfl

theorem slabN_R : slabN.R = R0N := rfl

theorem slabN_F : slabN.F = FN := rfl

theorem slabN_Bef (c : ℕ) : slabN.Bef (cutGe R0N D0N c) = rowsN.Bef (cutGe R0N D0N c) := rfl

theorem mem_slabN {v : V3} :
    v ∈ slabN.slab ↔ v.1 ≤ LpN ∧ v.2.1 < WN ∧ mN 0 + 1 ≤ v.1 ∧ v.1 < mN 768 + 1 := by
  show v ∈ slabN.Bef (slabN.sl 0) \ slabN.Bef (slabN.sl slabN.cP) ↔ _
  rw [slabN_cP, slabN_sl, slabN_sl, Finset.mem_sdiff, slabN_Bef, slabN_Bef, mem_befN, mem_befN]
  omega

/-- The index `f` of the instance: the cluster coordinate. -/
theorem nfIndexN {v : V3} (hv : v ∈ D0N.verts) : τN.f v = v.1 := by
  rw [mem_D0N_verts] at hv
  show nfIndex (baseD WN 0) LpN v = v.1
  have hex : ∃ i, i ≤ LpN ∧ v ∈ ((baseD WN 0).S i).verts :=
    ⟨v.1, hv.1, by show v ∈ clV WN (v.1 + 0); rw [mem_clV]; exact ⟨rfl, hv.2⟩⟩
  unfold nfIndex
  split
  · rw [Nat.find_eq_iff]
    refine ⟨⟨hv.1, by show v ∈ clV WN (v.1 + 0); rw [mem_clV]; exact ⟨rfl, hv.2⟩⟩, fun m hm h => ?_⟩
    have := mem_clV.1 h.2; simp at this; omega
  · exact absurd hex ‹_›

theorem liesInN {v : V3} {I : ℕ × ℕ} : τN.LiesIn v I ↔ (v.1 ≤ LpN ∧ v.2.1 < WN) ∧ I.1 ≤ v.1 ∧ v.1 ≤ I.2 := by
  show v ∈ D0N.verts ∧ τN.f v ∈ ivSet I ↔ _
  constructor
  · rintro ⟨hv, hf⟩
    rw [nfIndexN hv, ivSet, Finset.mem_Icc] at hf
    exact ⟨mem_D0N_verts.1 hv, hf⟩
  · rintro ⟨hv, hI⟩
    have hv' := mem_D0N_verts.2 hv
    rw [nfIndexN hv', ivSet, Finset.mem_Icc]
    exact ⟨hv', hI⟩

/-! ## Good rows, retained forward paths, slab subpaths -/

theorem slabN_band0 (p : ℕ) : slabN.B0 p = ((p - 1) * 3 + 1, (p - 1) * 3 + 2) := by
  rw [Stage2Slab.B0, slabN_layout]
  show layN.band 0 0 p = _
  rw [layN_band]; simp

theorem slabN_bandc (p : ℕ) :
    slabN.Bc p = (769 * perN + (p - 1) * 3 + 1, 769 * perN + (p - 1) * 3 + 2) := by
  rw [Stage2Slab.Bc, slabN_layout, slabN_cP]
  show layN.band (768 + 1) 0 p = _
  rw [layN_band]; simp

theorem slabN_liesIn {v : V3} {I : ℕ × ℕ} :
    slabN.LiesIn v I ↔ (v.1 ≤ LpN ∧ v.2.1 < WN) ∧ I.1 ≤ v.1 ∧ v.1 ≤ I.2 := liesInN

theorem rowN_simple {j : ℕ} (hj : j < WN) (c : ℕ) : IsSimpleAt (rowN j) (cutGe R0N D0N c) :=
  isSimpleAt_cutGe c (rowN_dec j) (fun _ hv => Finset.mem_union_right _ (rowN_mem_D0N hj hv))

theorem LpN_gt : 769 * perN + 16 < LpN := by
  have := perN_ge; rw [LpN_eq]; omega

/-- Every row is good. -/
theorem rowN_isGood {j : ℕ} (hj : j < WN) : slabN.IsGoodRow (rowN j) := by
  have hper := perN_ge; have hL := LpN_gt
  refine ⟨fun t _ => rowN_simple hj _, fun p hp => ⟨?_, ?_⟩, ?_⟩
  · have hp' : p ∈ Finset.Icc 1 6 := hp
    refine ⟨((p - 1) * 3 + 1, j, false), ?_, ?_⟩
    · rw [mem_rowN]; right; refine ⟨_, ?_, rfl⟩
      rw [Finset.mem_Icc] at hp'
      rcases hp' with ⟨h1, h2⟩
      interval_cases p <;> simp [rowIdx]
    · rw [slabN_liesIn, slabN_band0]; rw [Finset.mem_Icc] at hp'
      refine ⟨⟨?_, hj⟩, le_rfl, by omega⟩; simp only; omega
  · have hp' : p ∈ Finset.Icc 1 6 := hp
    refine ⟨(769 * perN + (p - 1) * 3 + 1, j, false), ?_, ?_⟩
    · rw [mem_rowN]; right; refine ⟨_, ?_, rfl⟩
      rw [Finset.mem_Icc] at hp'
      rcases hp' with ⟨h1, h2⟩
      interval_cases p <;> simp [rowIdx]
    · rw [slabN_liesIn, slabN_bandc]; rw [Finset.mem_Icc] at hp'
      refine ⟨⟨?_, hj⟩, le_rfl, by omega⟩; simp only; omega
  · refine ⟨(perN + 1, j, false), ?_, ?_⟩
    · rw [mem_rowN]; right; exact ⟨_, by simp [rowIdx], rfl⟩
    · rw [mem_slabN]; simp only
      have := perN_eq; have := sN_ge; unfold mN
      refine ⟨by omega, hj, ?_, ?_⟩ <;> omegaN

theorem goodRowsN : slabN.goodRows = R0N := by
  ext Q
  simp only [Stage2Slab.goodRows, Finset.mem_filter, slabN_R, and_iff_left_iff_imp]
  intro hQ
  obtain ⟨j, -, hj, rfl⟩ := mem_R0N.1 hQ
  exact rowN_isGood hj

theorem rowN_mem_goodRows {j : ℕ} (h1 : hN ≤ j) (h2 : j < WN) : rowN j ∈ slabN.goodRows := by
  rw [goodRowsN, mem_R0N]; exact ⟨j, h1, h2, rfl⟩

theorem xs_slabN (t : ℕ) : slabN.Xs (slabN.sl t) = ∅ := xSet_cutGe _

theorem FretN : slabN.Fret = FN := by
  ext F
  simp only [Stage2Slab.Fret, Finset.mem_filter, slabN_F, and_iff_left_iff_imp]
  intro _
  show Disjoint _ (slabN.Xs (slabN.sl 0) ∪ slabN.Xs (slabN.sl slabN.cP))
  rw [xs_slabN, xs_slabN]; simp

theorem fwdL_mem_Fret {j : ℕ} (hj : j < hN) : fwdL (LpN + 1) j ∈ slabN.Fret := by
  rw [FretN, mem_FN]; exact ⟨j, hj, rfl⟩

theorem mem_slabSub {Q : List V3} {v : V3} : v ∈ slabN.slabSub Q ↔ v ∈ Q ∧ v ∈ slabN.slab := by
  simp [Stage2Slab.slabSub]

/-- The vertex of the forward path of slot `j` in the first cluster of `T₁`, which lies in the slab. -/
theorem fwd_slab_vertex (j : ℕ) (hj : j < WN) :
    (perN + 1, j, false) ∈ slabN.slabSub (fwdL (LpN + 1) j) := by
  rw [mem_slabSub, mem_fwdL, mem_slabN]
  have := perN_ge; have := LpN_gt; have := perN_eq; have := sN_ge
  unfold mN
  refine ⟨⟨?_, rfl⟩, ?_, hj, ?_, ?_⟩ <;> simp only <;> omegaN

theorem slabSub_fwd_slot {j : ℕ} {v : V3} (hv : v ∈ slabN.slabSub (fwdL (LpN + 1) j)) : v.2.1 = j :=
  (mem_fwdL.1 (mem_slabSub.1 hv).1).2

theorem slabSub_fwd_injective {j j' : ℕ} (hj : j < WN)
    (h : slabN.slabSub (fwdL (LpN + 1) j) = slabN.slabSub (fwdL (LpN + 1) j')) : j = j' := by
  have := fwd_slab_vertex j hj; rw [h] at this; exact (slabSub_fwd_slot this).symm.symm ▸ rfl

theorem VcalN : slabN.Vcal = FN.image (fun F => slabN.slabSub F) := by
  rw [Stage2Slab.Vcal, FretN]

theorem card_VcalN : slabN.Vcal.card = hN := by
  rw [VcalN, FN, Finset.image_image, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj j' _ h
  have hjW : j < WN := by rw [WN_def]; have := Finset.mem_range.1 hj; omega
  exact slabSub_fwd_injective hjW h

end Paper.Checks.S2b
