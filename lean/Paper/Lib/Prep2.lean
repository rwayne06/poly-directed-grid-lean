import Paper.Defs.Prep
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Helpers for the proofs of Sections 8.2-8.4 (`sec:prep-conn`, `sec:prep-open`, `sec:prep-closed`)

General facts used by the proofs in `Paper.Proofs.Prep2`: lists (order, infixes, immediate
predecessors, subpaths of an infix), walks along a sequence of nodes, cycles given as lists, finite sets
of pairwise disjoint sets, products of finite sets, Mathlib subgraphs (connectivity, edge counts),
product measures (events determined by coordinates), and the unfolding of the definitions
`prepEventLabels`, `prepEventSet`, `earCycleGraph`, `cutCycle`. No claim of the paper is stated here:
the two helpers that concatenate walks (`walk_concat₃`, `exists_walk_along`) take the claim
`sec_prelim_digraphs.concat_wd` as their first argument.
-/

namespace Paper.Lib.Prep2

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Event labels -/

theorem mem_prepEventLabels_none {n : ℕ} {J : Finset (Fin n × Fin n)} {i j : Fin n} (h : i < j) :
    (i, j, none) ∈ prepEventLabels n J := by
  unfold prepEventLabels
  apply Finset.mem_union_left
  exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem mem_prepEventLabels_some {n : ℕ} {J : Finset (Fin n × Fin n)} {i j k : Fin n}
    (h : (i, j) ∈ J) (hki : k ≠ i) (hkj : k ≠ j) :
    (i, j, some k) ∈ prepEventLabels n J := by
  unfold prepEventLabels
  apply Finset.mem_union_right
  exact Finset.mem_image.2 ⟨((i, j), k), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨h, Finset.mem_univ _⟩, hki, hkj⟩, rfl⟩

/-- The two kinds of labels of `prepEventLabels`. -/
theorem mem_prepEventLabels_cases {n : ℕ} {J : Finset (Fin n × Fin n)} {E : Fin n × Fin n × Option (Fin n)}
    (h : E ∈ prepEventLabels n J) :
    (∃ i j : Fin n, i < j ∧ E = (i, j, none)) ∨
      ∃ i j k : Fin n, (i, j) ∈ J ∧ k ≠ i ∧ k ≠ j ∧ E = (i, j, some k) := by
  unfold prepEventLabels at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 h
    exact Or.inl ⟨ij.1, ij.2, (Finset.mem_filter.1 hij).2, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hx1, hk1, hk2⟩ := Finset.mem_filter.1 hx
    exact Or.inr ⟨x.1.1, x.1.2, x.2, (Finset.mem_product.1 hx1).1, hk1, hk2, rfl⟩

/-- A selection that lies in no event of `prepEventLabels` (in particular in no collision) is
injective. -/
theorem injective_of_noEvent {n r : ℕ} {J : Finset (Fin n × Fin n)} {S' : Finset (Fin r)}
    {H : Fin r → Fin r → Finset (Fin r)} {π : Fin n → S'}
    (hπ : ∀ E ∈ prepEventLabels n J, π ∉ prepEventSet S' H E) : Function.Injective π := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hπ _ (mem_prepEventLabels_none (J := J) h) hij
  · exact hπ _ (mem_prepEventLabels_none (J := J) h) hij.symm


/-! ### Lists -/

/-- In a list without repetitions `l₁ ++ l₂ ++ l₃`, the first and the last part are disjoint. -/
theorem disjoint_toFinset_of_nodup_append₃ {l₁ l₂ l₃ : List V} (h : (l₁ ++ l₂ ++ l₃).Nodup) :
    Disjoint l₁.toFinset l₃.toFinset := by
  rw [List.append_assoc] at h
  have h1 := List.disjoint_of_nodup_append h
  rw [List.disjoint_toFinset_iff_disjoint]
  intro a ha hb
  exact h1 ha (List.mem_append_right _ hb)

omit [DecidableEq V] in
/-- In a list without repetitions `l₁ ++ l₂`, every entry of `l₁` precedes every entry of `l₂`. -/
theorem precedes_append {l₁ l₂ : List V} (h : (l₁ ++ l₂).Nodup) {x y : V} (hx : x ∈ l₁)
    (hy : y ∈ l₂) : Precedes (l₁ ++ l₂) x y := by
  have hd := List.disjoint_of_nodup_append h
  refine ⟨fun hxy => hd hx (hxy ▸ hy), ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  refine ⟨i, l₁.length + j, by omega, ?_, ?_⟩
  · rw [List.getElem?_append_left hi]; exact List.getElem?_eq_getElem hi
  · rw [List.getElem?_append_right (by omega)]
    simp [hj]

omit [DecidableEq V] in
/-- In a list without repetitions `l₁ ++ l₂ ++ l₃`, every entry of `l₁` precedes every entry of
`l₃`. -/
theorem precedes_append₃ {l₁ l₂ l₃ : List V} (h : (l₁ ++ l₂ ++ l₃).Nodup) {x y : V} (hx : x ∈ l₁)
    (hy : y ∈ l₃) : Precedes (l₁ ++ l₂ ++ l₃) x y :=
  precedes_append h (List.mem_append_left _ hx) hy

/-! ### Finite families of pairwise disjoint lists -/

/-- In a family of pairwise disjoint lists, at most `|Y|` members meet a set `Y`. -/
theorem card_filter_not_disjoint_le {E : Finset (List V)}
    (hE : (E : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset)) (Y : Finset V) :
    (E.filter (fun e => ¬ Disjoint e.toFinset Y)).card ≤ Y.card := by
  set EY := E.filter (fun e => ¬ Disjoint e.toFinset Y)
  have h1 : EY.card ≤ ∑ e ∈ EY, (e.toFinset ∩ Y).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro e he
    have := (Finset.mem_filter.1 he).2
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨a, ha, haY⟩ := this
    exact Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨ha, haY⟩⟩
  have h2 : ∑ e ∈ EY, (e.toFinset ∩ Y).card = (EY.biUnion (fun e => e.toFinset ∩ Y)).card := by
    rw [Finset.card_biUnion]
    intro e he e' he' hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (hE (Finset.mem_filter.1 he).1 (Finset.mem_filter.1 he').1 hne))
  have h3 : (EY.biUnion (fun e => e.toFinset ∩ Y)).card ≤ Y.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨e, -, hae⟩ := Finset.mem_biUnion.1 ha
    exact (Finset.mem_inter.1 hae).2
  omega

/-- Indexed version: if the sets `f i`, `i ∈ s`, are pairwise disjoint, at most `|Y|` of them meet
`Y`. -/
theorem card_filter_not_disjoint_le_of_pairwise {ι : Type} {s : Finset ι} {f : ι → Finset V}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) (Y : Finset V) :
    (s.filter (fun i => ¬ Disjoint (f i) Y)).card ≤ Y.card := by
  classical
  set sY := s.filter (fun i => ¬ Disjoint (f i) Y)
  have h1 : sY.card ≤ ∑ i ∈ sY, (f i ∩ Y).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i hi
    have := (Finset.mem_filter.1 hi).2
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨a, ha, haY⟩ := this
    exact Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨ha, haY⟩⟩
  have h2 : ∑ i ∈ sY, (f i ∩ Y).card = (sY.biUnion (fun i => f i ∩ Y)).card := by
    rw [Finset.card_biUnion]
    intro i hi j hj hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (hf i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hne))
  have h3 : (sY.biUnion (fun i => f i ∩ Y)).card ≤ Y.card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨e, -, hae⟩ := Finset.mem_biUnion.1 ha
    exact (Finset.mem_inter.1 hae).2
  omega

/-! ### Connected subgraphs of simple graphs -/

/-- In a connected subgraph `H` (Mathlib's `Subgraph.Connected`), any two vertices are joined by a
list without repetitions whose consecutive entries are adjacent in `H` (the support of a path). -/
theorem exists_list_of_connected {W : Type} {G : SimpleGraph W} {H : G.Subgraph} (hH : H.Connected)
    {a b : W} (ha : a ∈ H.verts) (hb : b ∈ H.verts) :
    ∃ x : List W, x.head? = some a ∧ x.getLast? = some b ∧ x.Nodup ∧ x.IsChain H.Adj ∧
      ∀ y ∈ x, y ∈ H.verts := by
  classical
  obtain ⟨p⟩ := hH.coe ⟨a, ha⟩ ⟨b, hb⟩
  set q := p.toPath with hq
  refine ⟨q.1.support.map Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.head_support]; rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.getLast_support]; rfl
  · exact q.2.support_nodup.map Subtype.val_injective
  · rw [List.isChain_map]
    exact (SimpleGraph.Walk.isChain_adj_support q.1).imp (fun x y h => h)
  · intro y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact z.2

/-! ### Walks along a sequence of nodes -/

omit [DecidableEq V] in
/-- Concatenation of three walks (two applications of the claim `sec_prelim_digraphs.concat_wd`,
taken as the argument `hC`). -/
theorem walk_concat₃ (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {F : Digraph V} {W₁ W₂ W₃ : List V} {s t s' : V}
    (h₁ : IsWalk F W₁) (h₂ : IsWalk F W₂) (h₃ : IsWalk F W₃) (hs : StartsAt W₁ s) (ht : EndsAt W₁ t)
    (ht' : StartsAt W₂ t) (hs' : EndsAt W₂ s') (hs'' : StartsAt W₃ s') {e : V} (he : EndsAt W₃ e) :
    IsWalk F (concat (concat W₁ W₂) W₃) ∧ StartsAt (concat (concat W₁ W₂) W₃) s ∧
      EndsAt (concat (concat W₁ W₂) W₃) e := by
  have h12 := Paper.Lib.IsWalk.concat hC h₁ h₂ ht ht'
  have e12 := Paper.Lib.EndsAt.concat hC h₁ h₂ ht ht' hs'
  exact ⟨Paper.Lib.IsWalk.concat hC h12 h₃ e12 hs'', Paper.Lib.StartsAt.concat hC h12 h₃ e12 hs''
    (Paper.Lib.StartsAt.concat hC h₁ h₂ ht ht' hs), Paper.Lib.EndsAt.concat hC h12 h₃ e12 hs'' he⟩

omit [DecidableEq V] in
/-- Building a walk along a list of nodes `x = x₀, …, x_p` (`p ≥ 1`): if every consecutive pair
`a b` of `x` is joined by a walk from a vertex `s` with `Sp a s` to a vertex `t` with `Tp b t`, and for
every inner node `b` (with neighbours `a`, `c` in `x`) every `t` with `Tp b t` is joined by a walk to every
`s` with `Sp b s`, then there is a walk from a vertex `s` with `Sp x₀ s` to a vertex `t` with
`Tp x_p t`. The walks are concatenated with the claim `sec_prelim_digraphs.concat_wd`, taken as the
argument `hC`. -/
theorem exists_walk_along (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {α : Type} {F : Digraph V} (Sp Tp : α → V → Prop) (rest : List α) :
    ∀ (a b : α),
    (∀ c d, [c, d] <:+: a :: b :: rest →
      ∃ s t W, Sp c s ∧ Tp d t ∧ IsWalk F W ∧ StartsAt W s ∧ EndsAt W t) →
    (∀ c d f, [c, d, f] <:+: a :: b :: rest → ∀ t s, Tp d t → Sp d s →
      ∃ W, IsWalk F W ∧ StartsAt W t ∧ EndsAt W s) →
    ∃ s t W z, Sp a s ∧ (a :: b :: rest).getLast? = some z ∧ Tp z t ∧ IsWalk F W ∧ StartsAt W s ∧
      EndsAt W t := by
  induction rest with
  | nil =>
    intro a b hE _
    obtain ⟨s, t, W, hs, ht, hW, hWs, hWt⟩ := hE a b (List.infix_refl _)
    exact ⟨s, t, W, b, hs, rfl, ht, hW, hWs, hWt⟩
  | cons c rest ih =>
    intro a b hE hN
    have hsub : (b :: c :: rest) <:+: a :: b :: c :: rest := List.infix_cons (List.infix_refl _)
    obtain ⟨s', t', W', z, hs', hz, ht', hW', hW's, hW't⟩ := ih b c
      (fun c' d' h => hE c' d' (h.trans hsub)) (fun c' d' f' h => hN c' d' f' (h.trans hsub))
    obtain ⟨s, t, W₁, hs, ht, hW₁, hW₁s, hW₁t⟩ := hE a b ⟨[], c :: rest, rfl⟩
    obtain ⟨W₂, hW₂, hW₂s, hW₂t⟩ := hN a b c ⟨[], rest, rfl⟩ t s' ht hs'
    obtain ⟨h1, h2, h3⟩ := walk_concat₃ hC hW₁ hW₂ hW' hW₁s hW₁t hW₂s hW₂t hW's hW't
    refine ⟨s, t', _, z, hs, ?_, ht', h1, h2, h3⟩
    rw [List.getLast?_cons_cons]; exact hz

/-- The middle entry of an infix `[a, b, c]` of `x` is an inner entry of `x`. -/
theorem mem_inner_of_infix₃ {α : Type} {x : List α} {a b c : α} (h : [a, b, c] <:+: x) :
    b ∈ (x.drop 1).dropLast := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  cases l₁ with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero]
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    exact List.mem_cons_self
  | cons h t =>
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    apply List.mem_append_right
    rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil (by simp)]
    simp

omit [DecidableEq V] in
/-- The first entry of an infix `[a, b]` of `x` is the head of `x` or an inner entry of `x`. -/
theorem head_or_inner_of_infix₂ {α : Type} {x : List α} {a b : α} (h : [a, b] <:+: x) :
    x.head? = some a ∨ a ∈ (x.drop 1).dropLast := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  cases l₁ with
  | nil => left; simp
  | cons h t =>
    right
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    apply List.mem_append_right
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    simp

omit [DecidableEq V] in
/-- The second entry of an infix `[a, b]` of `x` is the last entry of `x` or an inner entry of `x`. -/
theorem last_or_inner_of_infix₂ {α : Type} {x : List α} {a b : α} (h : [a, b] <:+: x) :
    x.getLast? = some b ∨ b ∈ (x.drop 1).dropLast := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  cases l₂ with
  | nil => left; simp
  | cons c t => right; exact mem_inner_of_infix₃ (a := a) (c := c) ⟨l₁, t, by simp⟩

/-! ### Subpaths of an infix -/

/-- For an infix `W` of a list `P` without repetitions and vertices `y, x` of `W`, the subpath
`P[y,x]` equals `W[y,x]`. -/
theorem subpath_of_infix {P W : List V} (hW : W <:+: P) (hP : P.Nodup) {y x : V} (hy : y ∈ W)
    (hx : x ∈ W) : subpath P y x = subpath W y x := by
  obtain ⟨l₁, l₂, rfl⟩ := hW
  have hd := List.disjoint_of_nodup_append (List.Nodup.of_append_left hP)
  have hy1 : y ∉ l₁ := fun h => hd h hy
  have hx1 : x ∉ l₁ := fun h => hd h hx
  have hiy : (l₁ ++ W ++ l₂).idxOf y = l₁.length + W.idxOf y := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hy1, List.idxOf_append_of_mem hy]
  have hix : (l₁ ++ W ++ l₂).idxOf x = l₁.length + W.idxOf x := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hx1, List.idxOf_append_of_mem hx]
  have hylt := List.idxOf_lt_length_of_mem hy
  have hxlt := List.idxOf_lt_length_of_mem hx
  unfold subpath
  rw [hiy, hix, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append, show l₁.length + W.idxOf y - l₁.length = W.idxOf y by omega,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  congr 1
  omega

/-- The subgraph formed by `Q₁ · Q₂` is the union of the subgraphs formed by `Q₁` and `Q₂`. -/
theorem listGraph_concat {Q₁ Q₂ : List V} {x : V} (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) :
    listGraph (concat Q₁ Q₂) = (listGraph Q₁).union (listGraph Q₂) := by
  apply Paper.Lib.Digraph.ext'
  · ext v
    simp only [Paper.Lib.listGraph_verts, Paper.Lib.Digraph.union_verts, Finset.mem_union,
      List.mem_toFinset]
    exact Paper.Lib.mem_concat h₁ h₂
  · ext a
    simp only [Paper.Lib.Digraph.union_arcs, Finset.mem_union, Paper.Lib.mem_listGraph_arcs,
      Paper.Lib.mem_listArcs_concat h₁ h₂]
    tauto

/-- In a list without repetitions `A ++ X ++ B`, the subpath from a vertex of `A` to a vertex of `B`
contains `X` as an infix. -/
theorem infix_subpath_append₃ {A X B : List V} (h : (A ++ X ++ B).Nodup) {y x : V} (hy : y ∈ A)
    (hx : x ∈ B) : X <:+: subpath (A ++ X ++ B) y x := by
  have hd1 := List.disjoint_of_nodup_append h
  have hd2 := List.disjoint_of_nodup_append (List.Nodup.of_append_left h)
  have hxA : x ∉ A := fun h' => hd1 (List.mem_append_left _ h') hx
  have hxX : x ∉ X := fun h' => hd1 (List.mem_append_right _ h') hx
  have hiy : (A ++ X ++ B).idxOf y = A.idxOf y := by
    rw [List.append_assoc, List.idxOf_append_of_mem hy]
  have hix : (A ++ X ++ B).idxOf x = A.length + X.length + B.idxOf x := by
    rw [List.idxOf_append_of_notMem (by simp [hxA, hxX]), List.length_append]
  have hylt := List.idxOf_lt_length_of_mem hy
  unfold subpath
  rw [hiy, hix, List.append_assoc, List.drop_append_of_le_length hylt.le]
  refine ⟨A.drop (A.idxOf y), B.take (B.idxOf x + 1), ?_⟩
  rw [show A.length + X.length + B.idxOf x + 1 - A.idxOf y =
      (A.drop (A.idxOf y)).length + (X.length + (B.idxOf x + 1)) by simp; omega,
    List.take_length_add_append, List.take_length_add_append, List.append_assoc]

/-! ### Cycles -/

/-- A list `C` without repetitions, with at least two entries and first entry `y`, such that
`C ++ [y]` is a walk, is a cycle, and its subgraph is the one formed by `C ++ [y]`. -/
theorem isCycle_of_walk_append {D : Digraph V} {C : List V} {y : V} (hC : StartsAt C y)
    (h2 : 2 ≤ C.length) (hn : C.Nodup) (hw : IsWalk D (C ++ [y])) :
    IsCycle D C ∧ cycleGraph C = listGraph (C ++ [y]) := by
  have hne : C ≠ [] := Paper.Lib.StartsAt.ne_nil hC
  have htake : C.take 1 = [y] := by rw [Paper.Lib.StartsAt.eq_cons hC]; simp
  refine ⟨⟨h2, ⟨Paper.Lib.IsWalk.infix hw (List.prefix_append _ _).isInfix hne, hn⟩, ?_⟩,
    by unfold cycleGraph; rw [htake]⟩
  obtain ⟨a, ha⟩ := Paper.Lib.exists_endsAt hne
  refine ⟨a, y, ha, hC, Paper.Lib.IsWalk.mem_arcs hw ?_⟩
  rw [Paper.Lib.mem_listArcs_iff_infix, Paper.Lib.EndsAt.eq_dropLast_append ha]
  exact ⟨C.dropLast, [], by simp⟩

/-- Unfolding `earCycleGraph` for a list with first entry `x` and last entry `y`. -/
theorem earCycleGraph_eq {P e : List V} {x y : V} (hx : StartsAt e x) (hy : EndsAt e y) :
    earCycleGraph P e = (listGraph (subpath P y x)).union (listGraph e) := by
  have hx' : e.head? = some x := hx
  have hy' : e.getLast? = some y := hy
  unfold earCycleGraph; rw [hx', hy']

/-- Unfolding `cutCycle` for a list with first entry `x` and last entry `y`. -/
theorem cutCycle_eq {P e : List V} {x y : V} (hx : StartsAt e x) (hy : EndsAt e y) :
    cutCycle P e = concat e (subpath P y x).dropLast := by
  have hx' : e.head? = some x := hx
  have hy' : e.getLast? = some y := hy
  unfold cutCycle; rw [hx', hy']; rfl

/-! ### Immediate predecessors -/

omit [DecidableEq V] in
/-- In a list without repetitions, the entry immediately before a given entry is unique. -/
theorem eq_of_infix_pair {P : List V} (hP : P.Nodup) {y y' x : V} (h : [y, x] <:+: P)
    (h' : [y', x] <:+: P) : y = y' := by
  obtain ⟨s, t, rfl⟩ := h
  obtain ⟨s', t', h'⟩ := h'
  have e1 : (s ++ [y, x] ++ t)[s.length + 1]'(by simp) = x := by simp
  have e2 : (s ++ [y, x] ++ t)[s'.length + 1]'(by rw [← h']; simp) = x := by
    simp only [← h']; simp
  have hlen : s.length = s'.length := by
    have := (List.Nodup.getElem_inj_iff hP).1 (e1.trans e2.symm)
    omega
  have e3 : (s ++ [y, x] ++ t)[s.length]'(by simp) = y := by simp
  have e4 : (s ++ [y, x] ++ t)[s'.length]'(by rw [← h']; simp) = y' := by
    simp only [← h']; simp
  rw [← e3, ← e4]
  simp only [hlen]

omit [DecidableEq V] in
/-- An entry of a list other than its first entry has an immediate predecessor. -/
theorem exists_infix_pair_of_not_startsAt {W : List V} {x : V} (hx : x ∈ W) (hs : ¬ StartsAt W x) :
    ∃ y, [y, x] <:+: W := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.1 hx
  have hsne : s ≠ [] := by
    rintro rfl; exact hs (by simp [StartsAt])
  refine ⟨s.getLast hsne, s.dropLast, t, ?_⟩
  conv_rhs => rw [← List.dropLast_append_getLast hsne]
  simp

omit [DecidableEq V] in
/-- An infix of `a :: (M ++ [c])` that contains neither `a` nor `c` is an infix of `M`. -/
theorem infix_of_infix_cons_append {X M : List V} {a c : V} (h : X <:+: a :: (M ++ [c]))
    (ha : a ∉ X) (hc : c ∉ X) : X <:+: M := by
  rcases X with _ | ⟨x0, X'⟩
  · exact List.nil_infix
  obtain ⟨l₁, l₂, h⟩ := h
  rcases l₁ with _ | ⟨b, l₁'⟩
  · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  · simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨-, h⟩ := h
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₂', z, rfl⟩
    · simp only [List.append_nil] at h
      have := congrArg List.getLast? h
      simp only [List.getLast?_append, Option.some_or,
        List.getLast?_cons] at this
      exfalso; apply hc
      have h2 : (x0 :: X').getLast? = some c := by
        rw [List.getLast?_cons]; simpa using this
      exact List.mem_of_getLast? h2
    · simp only [List.concat_eq_append, ← List.append_assoc] at h
      obtain ⟨h', -⟩ := List.append_inj' h rfl
      exact ⟨l₁', l₂', h'⟩

/-! ### Counting in products of finite sets -/

/-- In a product `piFinset t` of finite sets, the choices with prescribed values `x ∈ t b` and
`y ∈ t c` at two distinct coordinates `b ≠ c` are counted by a product that does not depend on `x`,
`y`. -/
theorem card_piFinset_filter_two {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (t : ι → Finset α) {b c : ι} (hbc : b ≠ c) {x y : α} (hx : x ∈ t b) (hy : y ∈ t c) :
    ((Fintype.piFinset t).filter (fun ω => ω b = x ∧ ω c = y)).card =
      ∏ a, (if a = c then 1 else if a = b then 1 else (t a).card) := by
  have heq : (Fintype.piFinset t).filter (fun ω => ω b = x ∧ ω c = y) =
      Fintype.piFinset (Function.update (Function.update t b {x}) c {y}) := by
    ext ω
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, rfl, rfl⟩ a
      by_cases hac : a = c
      · subst hac; simp
      · by_cases hab : a = b
        · subst hab; simp [hac]
        · simp [hac, hab, h a]
    · intro h
      have hc := h c
      have hb := h b
      simp only [Function.update_self, Finset.mem_singleton] at hc
      simp only [Function.update_of_ne hbc, Function.update_self, Finset.mem_singleton] at hb
      refine ⟨fun a => ?_, hb, hc⟩
      by_cases hac : a = c
      · subst hac; rw [hc]; exact hy
      · by_cases hab : a = b
        · subst hab; rw [hb]; exact hx
        · have := h a
          simpa [Function.update_of_ne hac, Function.update_of_ne hab] using this
  rw [heq, Fintype.card_piFinset]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  by_cases hac : a = c
  · subst hac; simp
  · by_cases hab : a = b
    · subst hab; simp [hac]
    · simp [hac, hab]

/-! ### Products of functions supported on few points -/

/-- A product over a finite type of a function that is `1` outside two points. -/
theorem prod_ite_two {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] {i j : ι} (hij : i ≠ j)
    (x y : M) : ∏ a, (if a = i then x else if a = j then y else 1) = x * y := by
  rw [show (fun a => if a = i then x else if a = j then y else 1) =
      fun a => (if a = i then x else 1) * (if a = j then y else 1) by
    funext a; by_cases h1 : a = i
    · subst h1; simp [hij]
    · simp [h1]]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

/-- A product over a finite type of a function that is `1` outside three points. -/
theorem prod_ite_three {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] {i j k : ι}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (x y z : M) :
    ∏ a, (if a = i then x else if a = j then y else if a = k then z else 1) = x * y * z := by
  rw [show (fun a => if a = i then x else if a = j then y else if a = k then z else 1) =
      fun a => (if a = i then x else if a = j then y else 1) * (if a = k then z else 1) by
    funext a; by_cases h1 : a = i
    · subst h1; simp [hki.symm]
    · by_cases h2 : a = j
      · subst h2; simp [h1, hkj.symm]
      · simp [h1, h2]]
  rw [Finset.prod_mul_distrib, prod_ite_two hij, Finset.prod_ite_eq']
  simp

/-! ### Events determined by coordinates -/

open MeasureTheory in

/-- A set of functions `Fin n → β` (with `β` finite and with measurable singletons) that is
determined by the coordinates in `K` is measurable for the σ-algebra generated by these
coordinates. -/
theorem measurableSet_iSup_comap_of_determined {n : ℕ} {β : Type} [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] (K : Set (Fin n)) (A : Set (Fin n → β))
    (hdet : ∀ π π' : Fin n → β, (∀ k ∈ K, π k = π' k) → (π ∈ A ↔ π' ∈ A)) :
    MeasurableSet[⨆ k ∈ K, MeasurableSpace.comap (fun π : Fin n → β => π k) inferInstance] A := by
  classical
  have hA : A = ⋃ π₀ ∈ A, ⋂ k ∈ K, {π : Fin n → β | π k = π₀ k} := by
    ext π
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h => ⟨π, h, fun _ _ => rfl⟩, fun ⟨π₀, h0, h⟩ => (hdet π₀ π (fun k hk => (h k hk).symm)).1 h0⟩
  rw [hA]
  refine Set.Finite.measurableSet_biUnion (Set.toFinite A) (fun π₀ _ => ?_)
  refine Set.Finite.measurableSet_biInter (Set.toFinite K) (fun k hk => ?_)
  have : MeasurableSet[MeasurableSpace.comap (fun π : Fin n → β => π k) inferInstance]
      {π : Fin n → β | π k = π₀ k} :=
    ⟨{π₀ k}, measurableSet_singleton _, rfl⟩
  exact (le_iSup₂ (f := fun k (_ : k ∈ K) =>
    MeasurableSpace.comap (fun π : Fin n → β => π k) inferInstance) k hk) _ this

/-! ### Subgraphs of subgraphs -/

section CoeSubgraph

variable {W : Type} {G : SimpleGraph W}

/-- A subgraph `H` and the graph `H.coe` on its vertex set have the same number of edges. -/
theorem ncard_edgeSet_coe (H : G.Subgraph) : H.coe.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map Subtype.val '' H.coe.edgeSet = H.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      constructor
      · rintro ⟨f, hf, hfe⟩
        induction f using Sym2.ind with
        | h a b =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hfe
          rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hf
          · exact H.adj_symm hf
      · intro h
        exact ⟨s(⟨u, H.edge_vert h⟩, ⟨v, H.edge_vert (H.adj_symm h)⟩), h, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- A `q`-connected subgraph of `H.coe` is `q`-connected as a subgraph of the ambient graph. -/
theorem isQConnected_coeSubgraph [Finite W] {H : G.Subgraph} {H' : H.coe.Subgraph} {q : ℕ}
    (h : IsQConnected H' q) : IsQConnected (SimpleGraph.Subgraph.coeSubgraph H') q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Subgraph.verts_coeSubgraph, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact h1
  · intro X hX hXc
    set X' : Set H.verts := Subtype.val ⁻¹' X ∩ H'.verts with hX'
    have hX'sub : X' ⊆ H'.verts := Set.inter_subset_right
    have hX'c : X'.ncard < q := by
      refine lt_of_le_of_lt ?_ hXc
      rw [← Set.ncard_image_of_injective X' Subtype.val_injective]
      exact Set.ncard_le_ncard (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact hy.1)
        (Set.toFinite X)
    have hc := (h2 X' hX'sub hX'c).coeSubgraph
    convert hc using 1
    ext v w
    · simp only [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_coeSubgraph,
        Set.mem_sdiff, Set.mem_image, hX', Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hvX⟩
        exact ⟨x, ⟨hx, fun h => hvX h.1⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxX⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun h => hxX ⟨h, hx⟩⟩
    · rw [SimpleGraph.Subgraph.deleteVerts_adj, SimpleGraph.Subgraph.coeSubgraph_adj,
        SimpleGraph.Subgraph.coeSubgraph_adj]
      simp only [SimpleGraph.Subgraph.verts_coeSubgraph, Set.mem_image, SimpleGraph.Subgraph.deleteVerts_adj,
        hX', Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨-, hv, -, hw, hv', hw', hadj⟩
        exact ⟨hv', hw', H'.edge_vert hadj, fun h => hv h.1, H'.edge_vert (H'.adj_symm hadj),
          fun h => hw h.1, hadj⟩
      · rintro ⟨hv', hw', hv1, hv2, hw1, hw2, hadj⟩
        exact ⟨⟨⟨v, hv'⟩, hv1, rfl⟩, fun h => hv2 ⟨h, hv1⟩, ⟨⟨w, hw'⟩, hw1, rfl⟩,
          fun h => hw2 ⟨h, hw1⟩, hv', hw', hadj⟩

end CoeSubgraph

end Paper.Lib.Prep2
