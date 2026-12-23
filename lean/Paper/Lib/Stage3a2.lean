import Paper.Defs.Stage3
import Paper.Defs.PrelimWL
import Paper.Lib.Linkages
import Mathlib.Tactic

/-!
# Helper lemmas for the proofs of Section 13, first part

General facts about lists, paths, prefixes and suffixes of paths, the last and first vertex of a set
along a path, and the intersection of digraphs, used by `Paper.Proofs.Stage3a2`. None of them states
a claim of the paper.

Lemmas whose content includes a claim take that claim as an argument and are derived from it:
`listPrefixTo_spec`, `listSuffixFrom_spec` (`Q[st(Q),x]` and `Q[y,en(Q)]` are paths) take
`sec_prelim_digraphs.subpath_wd`; `mem_shiftWalk` takes `sec_prelim_digraphs.subpath_wd` and
`sec_prelim_digraphs.concat_wd`; `chain_spec` (a chain of paths is a path) takes
`sec_prelim_digraphs.concat_wd`; `part_isSubgraph_of_isWLPath` (the parts lie in `D`) takes
`sec_prelim_digraphs.path_subgraph`; `filter_starts_spec`, `filter_ends_spec` (counting the paths of a
sublinkage by their starts or ends) take `sec_prelim_digraphs.linkage_card`. The first and last vertices
of a concatenation `Q₁ · Q₂` are part of the claim `sec_prelim_digraphs.concat_wd`: `concat_endpoints`,
`endsAt_append_tail` and `concatFrom_spec` (ends and digraph of an iterated concatenation) take that
claim and derive them from it.
-/

namespace Paper.Lib.Stage3a2

open Paper.Defs Paper.Lib

variable {V : Type} [DecidableEq V]

/-! ### Intersections of digraphs -/

/-- The intersection of digraphs is commutative. -/
theorem inter_comm (F G : Digraph V) : F.inter G = G.inter F :=
  Digraph.ext' (Finset.inter_comm _ _) (Finset.inter_comm _ _)

/-- A path (as a digraph) has a vertex. -/
theorem IsPathDigraph.exists_mem {H : Digraph V} (h : IsPathDigraph H) : ∃ v, v ∈ H.verts := by
  obtain ⟨Y, hY, _, rfl⟩ := h
  obtain ⟨y, Y', rfl⟩ := List.exists_cons_of_ne_nil hY
  exact ⟨y, by simp [listGraph]⟩

/-- If `X ∩ Q` (for the digraph of a list `Q`) is a path, then `X` has a vertex on `Q`. -/
theorem IsPathDigraph.exists_mem_inter {X : Digraph V} {Q : List V}
    (h : IsPathDigraph (X.inter (listGraph Q))) : ∃ v ∈ X.verts, v ∈ Q := by
  obtain ⟨v, hv⟩ := IsPathDigraph.exists_mem h
  simp only [Digraph.inter, listGraph, Finset.mem_inter, List.mem_toFinset] at hv
  exact ⟨v, hv.1, hv.2⟩

/-! ### The last and the first vertex of a set along a list -/

theorem precedes_of_idxOf_lt {Q : List V} {x y : V} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : Q.idxOf x < Q.idxOf y) : Precedes Q x y := by
  refine ⟨fun hxy => by subst hxy; exact lt_irrefl _ h, Q.idxOf x, Q.idxOf y, h, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hx), List.getElem_idxOf]
  · rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 hy), List.getElem_idxOf]

theorem eq_of_idxOf_eq {Q : List V} {x y : V} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : Q.idxOf x = Q.idxOf y) : x = y := by
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hx)
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hy)
  simp only [h] at h1
  exact h1.symm.trans h2

/-- A set with a vertex on a list has a last vertex along the list. -/
theorem exists_isLastAlong {Q : List V} {X : Finset V} (h : ∃ x ∈ X, x ∈ Q) :
    ∃ u, IsLastAlong Q X u := by
  classical
  have hne : (X.filter (· ∈ Q)).Nonempty := by
    obtain ⟨x, hx, hxQ⟩ := h; exact ⟨x, Finset.mem_filter.2 ⟨hx, hxQ⟩⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ (fun x => Q.idxOf x) hne
  rw [Finset.mem_filter] at hu
  refine ⟨u, hu.1, hu.2, fun x hx hxQ => ?_⟩
  have hle := hmax x (Finset.mem_filter.2 ⟨hx, hxQ⟩)
  rcases Nat.lt_or_ge (Q.idxOf x) (Q.idxOf u) with hlt | hge
  · exact Or.inr (precedes_of_idxOf_lt hxQ hu.2 hlt)
  · exact Or.inl (eq_of_idxOf_eq hxQ hu.2 (le_antisymm hle hge))

/-- A set with a vertex on a list has a first vertex along the list. -/
theorem exists_isFirstAlong {Q : List V} {X : Finset V} (h : ∃ x ∈ X, x ∈ Q) :
    ∃ v, IsFirstAlong Q X v := by
  classical
  have hne : (X.filter (· ∈ Q)).Nonempty := by
    obtain ⟨x, hx, hxQ⟩ := h; exact ⟨x, Finset.mem_filter.2 ⟨hx, hxQ⟩⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (fun x => Q.idxOf x) hne
  rw [Finset.mem_filter] at hv
  refine ⟨v, hv.1, hv.2, fun x hx hxQ => ?_⟩
  have hle := hmin x (Finset.mem_filter.2 ⟨hx, hxQ⟩)
  rcases Nat.lt_or_ge (Q.idxOf v) (Q.idxOf x) with hlt | hge
  · exact Or.inr (precedes_of_idxOf_lt hv.2 hxQ hlt)
  · exact Or.inl (eq_of_idxOf_eq hxQ hv.2 (le_antisymm hge hle))

omit [DecidableEq V] in
theorem startsAt_headD {W : List V} (h : W ≠ []) (d : V) : StartsAt W (W.headD d) := by
  obtain ⟨a, W', rfl⟩ := List.exists_cons_of_ne_nil h; rfl

omit [DecidableEq V] in
theorem endsAt_getLastD {W : List V} (h : W ≠ []) (d : V) : EndsAt W (W.getLastD d) := by
  unfold EndsAt
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; rfl

omit [DecidableEq V] in
/-- Tagging the entries of a list with consecutive natural numbers gives a list without repetitions. -/
theorem nodup_zipIdx (l : List V) (n : ℕ) : (l.zipIdx n).Nodup := by
  have h : ((l.zipIdx n).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range' _
  exact List.Nodup.of_map _ h

/-- The first and last vertices of `Q₁ · Q₂ = Q₁ ++ tail Q₂` (`en(Q₁) = st(Q₂)`) are `st(Q₁)` and `en(Q₂)`,
derived from the claim `sec_prelim_digraphs.concat_wd` (taken as the argument `hC`). The claim is stated
for walks of a digraph; it is applied to the lists `Q₁`, `Q₂` with each entry tagged by its position in
`Q₁ · Q₂` (entries of type `V × ℕ`), which are walks without repeated vertices of the digraph formed by
their consecutive pairs, and the conclusion is transported back by forgetting the tags. So the lemma
holds for all lists, and every proof that uses it has `concat_wd` among its hypotheses. (The same
lemma as `Paper.Lib.Stage3a1.concat_endpoints`.) -/
theorem concat_endpoints (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {Q₁ Q₂ : List V} {x : V}
    (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) :
    (∀ a, StartsAt Q₁ a → StartsAt (Q₁ ++ Q₂.tail) a) ∧
      ∀ b, EndsAt Q₂ b → EndsAt (Q₁ ++ Q₂.tail) b := by
  have hne₁ : Q₁ ≠ [] := EndsAt.ne_nil h₁
  have hne₂ : Q₂ ≠ [] := StartsAt.ne_nil h₂
  set n := Q₁.length - 1 with hn
  set T₁ := Q₁.zipIdx 0 with hT₁
  set T₂ := Q₂.zipIdx n with hT₂
  have hT₁e : EndsAt T₁ (x, n) := by
    have hQ := EndsAt.eq_dropLast_append h₁
    have hlen : Q₁.dropLast.length = n := by rw [List.length_dropLast]
    rw [hT₁, hQ, List.zipIdx_append, hlen]
    simp [EndsAt]
  have hT₂s : StartsAt T₂ (x, n) := by
    rw [hT₂, StartsAt.eq_cons h₂, List.zipIdx_cons]; rfl
  set G : Digraph (V × ℕ) := (listGraph T₁).union (listGraph T₂) with hG
  have hw₁ : IsWalk G T₁ := IsWalk.mono (isSubgraph_union_left _ _)
    (isPath_listGraph_of_nodup (by simpa [hT₁] using hne₁) (nodup_zipIdx _ _)).1
  have hw₂ : IsWalk G T₂ := IsWalk.mono (isSubgraph_union_right _ _)
    (isPath_listGraph_of_nodup (by simpa [hT₂] using hne₂) (nodup_zipIdx _ _)).1
  obtain ⟨-, hs, he⟩ := hC (V × ℕ) G T₁ T₂ (x, n) hw₁ hw₂ hT₁e hT₂s
  have hmap : (concat T₁ T₂).map Prod.fst = Q₁ ++ Q₂.tail := by
    rw [concat_eq, List.map_append, List.map_tail, hT₁, hT₂, List.zipIdx_map_fst,
      List.zipIdx_map_fst]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', ha'⟩ := exists_startsAt (show T₁ ≠ [] by simpa [hT₁] using hne₁)
    have hfa : a'.1 = a := by
      have : (T₁.map Prod.fst).head? = some a'.1 := by rw [List.head?_map, ha']; rfl
      rw [hT₁, List.zipIdx_map_fst] at this
      exact Option.some_injective _ (this.symm.trans ha)
    have := hs a' ha'
    unfold StartsAt at this ⊢
    rw [← hmap, List.head?_map, this, ← hfa]; rfl
  · obtain ⟨b', hb'⟩ := exists_endsAt (show T₂ ≠ [] by simpa [hT₂] using hne₂)
    have hfb : b'.1 = b := by
      have : (T₂.map Prod.fst).getLast? = some b'.1 := by rw [List.getLast?_map, hb']; rfl
      rw [hT₂, List.zipIdx_map_fst] at this
      exact Option.some_injective _ (this.symm.trans hb)
    have := he b' hb'
    unfold EndsAt at this ⊢
    rw [← hmap, List.getLast?_map, this, ← hfb]; rfl

/-- If `Q₁` ends at `x` and `Q₂` runs from `x` to `y`, then `Q₁ ++ tail Q₂` (`= Q₁ · Q₂`) ends at `y`
(derived from the claim `sec_prelim_digraphs.concat_wd`, see `concat_endpoints`). -/
theorem endsAt_append_tail (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {Q₁ Q₂ : List V}
    {x y : V} (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) (h₃ : EndsAt Q₂ y) : EndsAt (Q₁ ++ Q₂.tail) y :=
  (concat_endpoints hC h₁ h₂).2 y h₃

/-! ### Prefixes and suffixes of paths -/

section PrefSuf

variable {D : Digraph V} {Q : List V} {x y : V}

theorem listPrefixTo_eq_subpath {s : V} (hs : StartsAt Q s) (x : V) :
    listPrefixTo Q x = subpath Q s x := (subpath_eq_take hs x).symm

theorem listSuffixFrom_eq_subpath (hQ : Q.Nodup) {t : V} (ht : EndsAt Q t) (hy : y ∈ Q) :
    listSuffixFrom Q y = subpath Q y t := (subpath_eq_drop hQ ht hy).symm

/-- `Q[st(Q), x]` is a path from `st(Q)` to `x` with vertices on `Q` (derived from the claim
`sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem listPrefixTo_spec (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : IsPath D Q)
    (hx : x ∈ Q) :
    IsPath D (listPrefixTo Q x) ∧ (∀ s, StartsAt Q s → StartsAt (listPrefixTo Q x) s) ∧
      EndsAt (listPrefixTo Q x) x ∧ ∀ z ∈ listPrefixTo Q x, z ∈ Q := by
  obtain ⟨s, hs⟩ := exists_startsAt (IsPath.ne_nil hQ)
  have hsx : s = x ∨ Precedes Q s x := by
    by_cases h : s = x
    · exact Or.inl h
    · exact Or.inr (StartsAt.precedes hs hx h)
  rw [listPrefixTo_eq_subpath hs]
  refine ⟨IsPath.subpath hC hQ (StartsAt.mem hs) hsx, fun s' hs' => ?_, endsAt_subpath' hC hQ.2
    (StartsAt.mem hs) hsx, fun z hz => mem_of_mem_subpath hz⟩
  rw [StartsAt.unique hs' hs]
  exact startsAt_subpath' hC hQ.2 (StartsAt.mem hs) hsx

/-- `Q[y, en(Q)]` is a path from `y` to `en(Q)` with vertices on `Q` (derived from the claim
`sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem listSuffixFrom_spec (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) (hQ : IsPath D Q)
    (hy : y ∈ Q) :
    IsPath D (listSuffixFrom Q y) ∧ StartsAt (listSuffixFrom Q y) y ∧
      (∀ t, EndsAt Q t → EndsAt (listSuffixFrom Q y) t) ∧ ∀ z ∈ listSuffixFrom Q y, z ∈ Q := by
  obtain ⟨t, ht⟩ := exists_endsAt (IsPath.ne_nil hQ)
  have hyt : y = t ∨ Precedes Q y t := by
    by_cases h : y = t
    · exact Or.inl h
    · exact Or.inr (EndsAt.precedes ht hy h)
  rw [listSuffixFrom_eq_subpath hQ.2 ht hy]
  refine ⟨IsPath.subpath hC hQ hy hyt, startsAt_subpath' hC hQ.2 hy hyt, fun t' ht' => ?_,
    fun z hz => mem_of_mem_subpath hz⟩
  rw [EndsAt.unique ht' ht]
  exact endsAt_subpath' hC hQ.2 hy hyt

end PrefSuf

/-! ### Lists of first and last vertices -/

omit [DecidableEq V] in
/-- The `filterMap` of `List.range h` by a function that is defined on all of it. -/
theorem filterMap_range_eq_map {f : ℕ → Option V} {g : ℕ → V} {h : ℕ}
    (hfg : ∀ i < h, f i = some (g i)) : (List.range h).filterMap f = (List.range h).map g := by
  rw [← List.filterMap_eq_map]
  apply List.filterMap_congr
  intro i hi
  exact hfg i (List.mem_range.1 hi)

/-! ### Lists -/

/-- Position of an element in a reversed list without repetition. -/
theorem idxOf_reverse_of_nodup {l : List V} (hl : l.Nodup) {x : V}
    (hx : x ∈ l) : l.reverse.idxOf x = l.length - 1 - l.idxOf x := by
  have h1 : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  have hr : l.reverse.Nodup := List.nodup_reverse.2 hl
  have hxr : x ∈ l.reverse := List.mem_reverse.2 hx
  have h2 : l.reverse.idxOf x < l.reverse.length := List.idxOf_lt_length_iff.2 hxr
  rw [List.length_reverse] at h2
  have key : l.reverse[l.length - 1 - l.idxOf x]'(by rw [List.length_reverse]; omega) = x := by
    rw [List.getElem_reverse]
    have : l.length - 1 - (l.length - 1 - l.idxOf x) = l.idxOf x := by omega
    simp only [this, List.getElem_idxOf]
  conv_lhs => rw [← key]
  rw [List.Nodup.idxOf_getElem hr]

theorem idxOf_reverse_lt_iff {l : List V} (hl : l.Nodup) {a b : V} (ha : a ∈ l) (hb : b ∈ l) :
    l.reverse.idxOf a < l.reverse.idxOf b ↔ l.idxOf b < l.idxOf a := by
  rw [idxOf_reverse_of_nodup hl ha, idxOf_reverse_of_nodup hl hb]
  have := List.idxOf_lt_length_iff.2 ha
  have := List.idxOf_lt_length_iff.2 hb
  omega

theorem idxOf_injOn {l : List V} {a b : V} (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a = l.idxOf b) :
    a = b := eq_of_idxOf_eq ha hb h

/-! ### Forward-shift walks -/

/-- The vertices of a forward-shift walk lie on `Y_c`, on `Z[u,v]` or on `Y_d` (the three pieces are
paths by the claim `sec_prelim_digraphs.subpath_wd`, argument `hS`, and the end of the first
concatenation is given by the claim `sec_prelim_digraphs.concat_wd`, argument `hC`). -/
theorem mem_shiftWalk (hS : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {F : Digraph V} {Yc Z Yd : List V} {u v x : V}
    (hYc : IsPath F Yc) (hYd : IsPath F Yd) (hZ : IsPath F Z) (huY : u ∈ Yc) (hvY : v ∈ Yd)
    (hpre : Precedes Z u v) (hx : x ∈ shiftWalk Yc Z Yd u v) :
    x ∈ Yc ∨ x ∈ subpath Z u v ∨ x ∈ Yd := by
  obtain ⟨hP1p, -, hP1e, hP1m⟩ := listPrefixTo_spec hS hYc huY
  obtain ⟨-, hP3s, -, hP3m⟩ := listSuffixFrom_spec hS hYd hvY
  have hP2p := IsPath.subpath hS hZ (Precedes.mem_left hpre) (Or.inr hpre)
  have hP2s := startsAt_subpath' hS hZ.2 (Precedes.mem_left hpre) (Or.inr hpre)
  have hP2e := endsAt_subpath' hS hZ.2 (Precedes.mem_left hpre) (Or.inr hpre)
  unfold shiftWalk at hx
  rcases (mem_concat (EndsAt.concat hC hP1p.1 hP2p.1 hP1e hP2s hP2e) hP3s).1 hx with hx | hx
  · rcases (mem_concat hP1e hP2s).1 hx with hx | hx
    · exact Or.inl (hP1m x hx)
    · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (hP3m x hx))

/-! ### Enumerations of finite sets -/

omit [DecidableEq V] in
theorem getD_of_lt {l : List V} {n : ℕ} (d : V) (h : n < l.length) : l.getD n d = l[n] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

omit [DecidableEq V] in
/-- Enumerating a finite set by the positions `1, …, |s|` of the list `s.toList`. -/
theorem enum_spec (s : Finset V) (d : V) :
    Set.BijOn (fun k => s.toList.getD (k - 1) d) (Finset.Icc 1 s.card : Set ℕ) (s : Set V) := by
  have hlen : s.toList.length = s.card := Finset.length_toList s
  refine ⟨fun k hk => ?_, fun k hk k' hk' he => ?_, fun x hx => ?_⟩
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hk
    simp only [Finset.mem_coe]
    rw [getD_of_lt d (by omega)]
    exact Finset.mem_toList.1 (List.getElem_mem _)
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hk hk'
    simp only at he
    rw [getD_of_lt d (by omega), getD_of_lt d (by omega)] at he
    have := (List.Nodup.getElem_inj_iff (Finset.nodup_toList s)).1 he
    omega
  · have hx' : x ∈ s.toList := Finset.mem_toList.2 hx
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx'
    refine ⟨i + 1, ?_, ?_⟩
    · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
    · simp only [Nat.add_sub_cancel]; rw [getD_of_lt d hi, hix]

/-! ### Paths in subgraphs and concatenations -/

/-- A path of `D` whose digraph lies in `F` is a path of `F`. -/
theorem IsPath.of_listGraph_isSubgraph {D F : Digraph V} {Q : List V} (hQ : IsPath D Q)
    (hF : (listGraph Q).IsSubgraph F) : IsPath F Q := by
  refine ⟨isWalk_iff_listArcs.2 ⟨IsPath.ne_nil hQ, fun v hv => hF.1 (List.mem_toFinset.2 hv),
    fun e he => hF.2 ?_⟩, hQ.2⟩
  exact mem_listGraph_arcs.2 ⟨he, IsWalk.fst_ne_snd hQ.1 he⟩

/-- The digraph of `Q₁ · Q₂` lies in every digraph containing those of `Q₁` and `Q₂`. -/
theorem listGraph_concat_isSubgraph {Q₁ Q₂ : List V} {x : V} {F : Digraph V} (h₁ : EndsAt Q₁ x)
    (h₂ : StartsAt Q₂ x) (hF₁ : (listGraph Q₁).IsSubgraph F) (hF₂ : (listGraph Q₂).IsSubgraph F) :
    (listGraph (concat Q₁ Q₂)).IsSubgraph F := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rcases (mem_concat h₁ h₂).1 (List.mem_toFinset.1 hv) with hv | hv
    · exact hF₁.1 (List.mem_toFinset.2 hv)
    · exact hF₂.1 (List.mem_toFinset.2 hv)
  · obtain ⟨he, hne⟩ := mem_listGraph_arcs.1 he
    rcases (mem_listArcs_concat h₁ h₂).1 he with he | he
    · exact hF₁.2 (mem_listGraph_arcs.2 ⟨he, hne⟩)
    · exact hF₂.2 (mem_listGraph_arcs.2 ⟨he, hne⟩)

/-- Ends and digraph of the concatenation `concatFrom piece c n` of matching pieces (the first and last
vertices, also used for the digraph, are derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem concatFrom_spec (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) (piece : ℕ → List V)
    (c : ℕ) : ∀ n : ℕ,
    (∀ k < n, ∃ x, EndsAt (piece (c + k)) x ∧ StartsAt (piece (c + k + 1)) x) →
    (∀ x, StartsAt (piece c) x → StartsAt (concatFrom piece c n) x) ∧
    (∀ y, EndsAt (piece (c + n)) y → EndsAt (concatFrom piece c n) y) ∧
    (∀ F : Digraph V, (∀ k ≤ n, (listGraph (piece (c + k))).IsSubgraph F) →
      (listGraph (concatFrom piece c n)).IsSubgraph F)
  | 0, _ => ⟨fun x hx => hx, fun y hy => hy, fun F hF => hF 0 le_rfl⟩
  | n + 1, hm => by
    obtain ⟨ih1, ih2, ih3⟩ := concatFrom_spec hC piece c n (fun k hk => hm k (by omega))
    obtain ⟨x, hx1, hx2⟩ := hm n (by omega)
    refine ⟨fun a ha => ?_, fun y hy => ?_, fun F hF => ?_⟩
    · exact (concat_endpoints hC (ih2 x hx1) hx2).1 a (ih1 a ha)
    · exact endsAt_append_tail hC (ih2 x hx1) hx2 hy
    · exact listGraph_concat_isSubgraph (ih2 x hx1) hx2 (ih3 F (fun k hk => hF k (by omega)))
        (hF (n + 1) le_rfl)

/-! ### Block intervals -/

omit [DecidableEq V] in
/-- Between two blocks `ν < ν'` there is a gap of at least one cluster: `β_ν + 2 ≤ α_{ν'}`. -/
theorem blocks_gap {ℓ τ : ℕ} {α β : ℕ → ℕ} (hb : IsBlockIntervals ℓ τ α β) :
    ∀ ν ν', 1 ≤ ν → ν < ν' → ν' ≤ τ → β ν + 2 ≤ α ν' := by
  intro ν ν' h1 h2 h3
  obtain ⟨d, rfl⟩ : ∃ d, ν' = ν + 1 + d := ⟨ν' - ν - 1, by omega⟩
  induction d with
  | zero => rw [hb.2.2.2.2 ν h1 (by omega)]
  | succ d ih =>
    have h := ih (by omega) (by omega)
    have hab := hb.2.1 (ν + 1 + d) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have := hb.2.2.2.2 (ν + 1 + d) (by omega) (by omega)
    rw [show ν + 1 + (d + 1) = ν + 1 + d + 1 by ring, this]
    omega

omit [DecidableEq V] in
/-- Every block lies in `[0, ℓ]`. -/
theorem blocks_le {ℓ τ : ℕ} {α β : ℕ → ℕ} (hb : IsBlockIntervals ℓ τ α β) :
    ∀ ν, 1 ≤ ν → ν ≤ τ → α ν ≤ β ν ∧ β ν ≤ ℓ := by
  intro ν h1 h2
  refine ⟨hb.2.1 ν (Finset.mem_Icc.2 ⟨h1, h2⟩), ?_⟩
  rcases Nat.lt_or_ge ν τ with h | h
  · have := blocks_gap hb ν τ h1 h le_rfl
    have := hb.2.1 τ (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have := hb.2.2.2.1
    omega
  · have : ν = τ := by omega
    subst this; exact hb.2.2.2.1.le

/-! ### Parts of a path of well-linked sets -/

theorem part_mono (p : WLData V) {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  unfold WLData.part
  refine union_isSubgraph (IsSubgraph.trans (biUnion_mono p.S ?_) (isSubgraph_union_left _ _))
    (IsSubgraph.trans (linkGraph_mono ?_) (isSubgraph_union_right _ _))
  · intro g hg; rw [Finset.mem_Icc] at hg ⊢; omega
  · apply Finset.biUnion_subset_biUnion_of_subset_left
    intro g hg; rw [Finset.mem_Ico] at hg ⊢; omega

theorem S_isSubgraph_part (p : WLData V) {i j g : ℕ} (h1 : i ≤ g) (h2 : g ≤ j) :
    (p.S g).IsSubgraph (p.part i j) :=
  IsSubgraph.trans (isSubgraph_biUnion (Finset.mem_Icc.2 ⟨h1, h2⟩)) (isSubgraph_union_left _ _)

theorem P_isSubgraph_part (p : WLData V) {i j g : ℕ} {Q : List V} (h1 : i ≤ g) (h2 : g < j)
    (hQ : Q ∈ p.P g) : (listGraph Q).IsSubgraph (p.part i j) :=
  IsSubgraph.trans (listGraph_isSubgraph_linkGraph
    (Finset.mem_biUnion.2 ⟨g, Finset.mem_Ico.2 ⟨h1, h2⟩, hQ⟩)) (isSubgraph_union_right _ _)

/-- The parts of a path of well-linked sets in `D` are subgraphs of `D` (the paths of the linkages are
subgraphs of `D` by the claim `sec_prelim_digraphs.path_subgraph`, taken as the argument `hC`). -/
theorem part_isSubgraph_of_isWLPath (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    {D : Digraph V} {p : WLData V} {w a b i j : ℕ}
    (hp : IsWLPath D p w a b) (h1 : a ≤ i) (h2 : j ≤ b) : (p.part i j).IsSubgraph D := by
  unfold WLData.part
  refine union_isSubgraph (biUnion_isSubgraph (fun g hg => ?_)) (biUnion_isSubgraph (fun Q hQ => ?_))
  · rw [Finset.mem_Icc] at hg
    exact hp.2.2.1 g (by omega) (by omega)
  · obtain ⟨g, hg, hQ⟩ := Finset.mem_biUnion.1 hQ
    rw [Finset.mem_Ico] at hg
    exact IsPath.listGraph_isSubgraph hC
      (IsXYLinkage.isPath (hp.2.2.2.2.2.2 g (by omega) (by omega)).1 hQ)

/-! ### Sublinkages of full linkages -/

/-- The paths of a linkage `𝓟` with `st(𝓟) = X₀` that start in `X ⊆ X₀`: their starts are `X`,
their number is `|X|`, and their ends are `|X|` vertices of `Y₀` (the counts use the claim
`sec_prelim_digraphs.linkage_card`, taken as the argument `hC`). -/
theorem filter_starts_spec (hC : Paper.Statements.sec_prelim_digraphs.linkage_card) {D : Digraph V} {X₀ Y₀ X : Finset V} {P M : Finset (List V)}
    (hP : IsXYLinkage D X₀ Y₀ P) (hs : starts P = X₀) (hX : X ⊆ X₀)
    (hM : ∀ Q, Q ∈ M ↔ Q ∈ P ∧ ∃ x ∈ X, StartsAt Q x) :
    M ⊆ P ∧ starts M = X ∧ M.card = X.card ∧ (ends M).card = X.card ∧ ends M ⊆ Y₀ := by
  have hMP : M ⊆ P := fun Q hQ => ((hM Q).1 hQ).1
  have hML : IsLinkage D M := IsLinkage.subset hP.1 hMP
  have hsM : starts M = X := by
    ext x
    rw [mem_starts]
    constructor
    · rintro ⟨Q, hQ, hx⟩
      obtain ⟨-, y, hy, hQy⟩ := (hM Q).1 hQ
      rw [StartsAt.unique hx hQy]; exact hy
    · intro hx
      have : x ∈ starts P := by rw [hs]; exact hX hx
      obtain ⟨Q, hQ, hQx⟩ := mem_starts.1 this
      exact ⟨Q, (hM Q).2 ⟨hQ, x, hx, hQx⟩, hQx⟩
  have hcM : M.card = X.card := by rw [← hsM, IsLinkage.card_starts hC hML]
  refine ⟨hMP, hsM, hcM, by rw [IsLinkage.card_ends hC hML, hcM], ?_⟩
  exact (ends_mono hMP).trans (IsXYLinkage.ends_subset hP)

/-- The paths of a linkage `𝓟` with `en(𝓟) = Y₀` that end in `Y ⊆ Y₀` (see `filter_starts_spec`; the
counts use the claim `sec_prelim_digraphs.linkage_card`, taken as the argument `hC`). -/
theorem filter_ends_spec (hC : Paper.Statements.sec_prelim_digraphs.linkage_card) {D : Digraph V} {X₀ Y₀ Y : Finset V} {P M : Finset (List V)}
    (hP : IsXYLinkage D X₀ Y₀ P) (he : ends P = Y₀) (hY : Y ⊆ Y₀)
    (hM : ∀ Q, Q ∈ M ↔ Q ∈ P ∧ ∃ y ∈ Y, EndsAt Q y) :
    M ⊆ P ∧ ends M = Y ∧ M.card = Y.card ∧ (starts M).card = Y.card ∧ starts M ⊆ X₀ := by
  have hMP : M ⊆ P := fun Q hQ => ((hM Q).1 hQ).1
  have hML : IsLinkage D M := IsLinkage.subset hP.1 hMP
  have heM : ends M = Y := by
    ext y
    rw [mem_ends]
    constructor
    · rintro ⟨Q, hQ, hy⟩
      obtain ⟨-, x, hx, hQx⟩ := (hM Q).1 hQ
      rw [EndsAt.unique hy hQx]; exact hx
    · intro hy
      have : y ∈ ends P := by rw [he]; exact hY hy
      obtain ⟨Q, hQ, hQy⟩ := mem_ends.1 this
      exact ⟨Q, (hM Q).2 ⟨hQ, y, hy, hQy⟩, hQy⟩
  have hcM : M.card = Y.card := by rw [← heM, IsLinkage.card_ends hC hML]
  refine ⟨hMP, heM, hcM, by rw [IsLinkage.card_starts hC hML, hcM], ?_⟩
  exact (starts_mono hMP).trans (IsXYLinkage.starts_subset hP)

theorem starts_trivial (X : Finset V) : starts (X.image (fun x => [x])) = X := by
  ext x; simp [mem_starts, StartsAt]

theorem ends_trivial (X : Finset V) : ends (X.image (fun x => [x])) = X := by
  ext x; simp [mem_ends, EndsAt]

theorem listGraph_singleton_isSubgraph {F : Digraph V} {v : V} (hv : v ∈ F.verts) :
    (listGraph [v]).IsSubgraph F := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · simp only [listGraph, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_singleton] at hx
    rw [hx]; exact hv
  · simp [listGraph, listArcs] at he

/-! ### The lists of first and last vertices of disjoint paths -/

/-- The list `[st(Y_1), …, st(Y_h)]` of pairwise disjoint non-empty lists: no repetition, length `h`,
and its entries are the first vertices. -/
theorem pathStartsList_spec {Y : ℕ → List V} {h : ℕ} (hne : ∀ x ∈ Finset.Icc 1 h, Y x ≠ [])
    (hdisj : ∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' →
      Disjoint (Y x).toFinset (Y x').toFinset) :
    (pathStartsList Y h).Nodup ∧ (pathStartsList Y h).length = h ∧
      ∀ v, v ∈ pathStartsList Y h ↔ ∃ x ∈ Finset.Icc 1 h, StartsAt (Y x) v := by
  have hI : ∀ i < h, i + 1 ∈ Finset.Icc 1 h := fun i hi => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hmem : ∀ v, v ∈ pathStartsList Y h ↔ ∃ x ∈ Finset.Icc 1 h, StartsAt (Y x) v := by
    intro v
    unfold pathStartsList
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, hv⟩
      exact ⟨i + 1, hI i (List.mem_range.1 hi), hv⟩
    · rintro ⟨x, hx, hv⟩
      rw [Finset.mem_Icc] at hx
      exact ⟨x - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hx.1]; exact hv⟩
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact ⟨by simp [pathStartsList], by simp [pathStartsList], hmem⟩
  obtain ⟨v0, -⟩ := exists_startsAt (hne 1 (Finset.mem_Icc.2 ⟨le_rfl, hpos⟩))
  let g : ℕ → V := fun i => (Y (i + 1)).headD v0
  have hg : ∀ i < h, StartsAt (Y (i + 1)) (g i) := by
    intro i hi
    obtain ⟨y, Y', hY'⟩ := List.exists_cons_of_ne_nil (hne _ (hI i hi))
    simp [g, hY', StartsAt]
  have hmap : pathStartsList Y h = (List.range h).map g := filterMap_range_eq_map hg
  refine ⟨?_, by rw [hmap]; simp, hmem⟩
  rw [hmap]
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  by_contra hne'
  exact Finset.disjoint_left.1 (hdisj (i + 1) (hI i hi) (j + 1) (hI j hj) (by omega))
    (List.mem_toFinset.2 (StartsAt.mem (hg i hi)))
    (List.mem_toFinset.2 (hij ▸ StartsAt.mem (hg j hj)))

/-- The list `[en(Y_1), …, en(Y_h)]` of pairwise disjoint non-empty lists (see
`pathStartsList_spec`). -/
theorem pathEndsList_spec {Y : ℕ → List V} {h : ℕ} (hne : ∀ x ∈ Finset.Icc 1 h, Y x ≠ [])
    (hdisj : ∀ x ∈ Finset.Icc 1 h, ∀ x' ∈ Finset.Icc 1 h, x ≠ x' →
      Disjoint (Y x).toFinset (Y x').toFinset) :
    (pathEndsList Y h).Nodup ∧ (pathEndsList Y h).length = h ∧
      ∀ v, v ∈ pathEndsList Y h ↔ ∃ x ∈ Finset.Icc 1 h, EndsAt (Y x) v := by
  have hI : ∀ i < h, i + 1 ∈ Finset.Icc 1 h := fun i hi => Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hmem : ∀ v, v ∈ pathEndsList Y h ↔ ∃ x ∈ Finset.Icc 1 h, EndsAt (Y x) v := by
    intro v
    unfold pathEndsList
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨i, hi, hv⟩
      exact ⟨i + 1, hI i (List.mem_range.1 hi), hv⟩
    · rintro ⟨x, hx, hv⟩
      rw [Finset.mem_Icc] at hx
      exact ⟨x - 1, List.mem_range.2 (by omega), by rw [Nat.sub_add_cancel hx.1]; exact hv⟩
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact ⟨by simp [pathEndsList], by simp [pathEndsList], hmem⟩
  obtain ⟨v0, -⟩ := exists_startsAt (hne 1 (Finset.mem_Icc.2 ⟨le_rfl, hpos⟩))
  let g : ℕ → V := fun i => (Y (i + 1)).getLastD v0
  have hg : ∀ i < h, EndsAt (Y (i + 1)) (g i) := by
    intro i hi
    simp only [g, EndsAt]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (hne _ (hI i hi))]; rfl
  have hmap : pathEndsList Y h = (List.range h).map g := filterMap_range_eq_map hg
  refine ⟨?_, by rw [hmap]; simp, hmem⟩
  rw [hmap]
  refine List.Nodup.map_on (fun i hi j hj hij => ?_) List.nodup_range
  rw [List.mem_range] at hi hj
  by_contra hne'
  exact Finset.disjoint_left.1 (hdisj (i + 1) (hI i hi) (j + 1) (hI j hj) (by omega))
    (List.mem_toFinset.2 (EndsAt.mem (hg i hi)))
    (List.mem_toFinset.2 (hij ▸ EndsAt.mem (hg j hj)))

/-! ### Renumbering clusters from `1` -/

/-- The data of a path of well-linked sets renumbered so that index `1` refers to the original index
`a` (index `i ≥ 1` refers to `i - 1 + a`). -/
def reindex (p : WLData V) (a : ℕ) : WLData V :=
  ⟨fun i => p.S (i - 1 + a), fun i => p.A (i - 1 + a), fun i => p.B (i - 1 + a),
    fun i => p.P (i - 1 + a)⟩

omit [DecidableEq V] in
theorem reindex_shift (p : WLData V) (a : ℕ) : (reindex p a).shift 1 = p.shift a := by
  simp [reindex, WLData.shift]

/-! ### Sorted enumerations -/

/-- A finite set on which a natural-number key is injective can be enumerated as `t 0, t 1, …` in
the increasing order of the key. -/
theorem exists_sorted_enum {α : Type} [Inhabited α] (s : Finset α) (key : α → ℕ)
    (hinj : Set.InjOn key s) :
    ∃ t : ℕ → α, (∀ k < s.card, t k ∈ s) ∧ (∀ a ∈ s, ∃ k < s.card, t k = a) ∧
      ∀ k k', k < k' → k' < s.card → key (t k) < key (t k') := by
  classical
  set K := s.image key with hK
  have hKc : K.card = s.card := Finset.card_image_of_injOn hinj
  have hKmem : ∀ k ∈ K, ∃ a ∈ s, key a = k := fun k hk => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk; exact ⟨a, ha, rfl⟩
  let pick : ℕ → α := fun k => if hk : k ∈ K then Classical.choose (hKmem k hk) else default
  have hpick : ∀ k ∈ K, pick k ∈ s ∧ key (pick k) = k := by
    intro k hk
    simp only [pick, dif_pos hk]
    exact Classical.choose_spec (hKmem k hk)
  let t : ℕ → α := fun k => if hk : k < K.card then pick (K.orderEmbOfFin rfl ⟨k, hk⟩) else default
  have ht : ∀ k (hk : k < K.card), t k ∈ s ∧ key (t k) = K.orderEmbOfFin rfl ⟨k, hk⟩ := by
    intro k hk
    simp only [t, dif_pos hk]
    exact hpick _ (Finset.orderEmbOfFin_mem K rfl _)
  refine ⟨t, fun k hk => (ht k (by omega)).1, fun a ha => ?_, fun k k' hkk hk' => ?_⟩
  · have hk : key a ∈ (K : Set ℕ) := Finset.mem_coe.2 (Finset.mem_image_of_mem key ha)
    rw [← Finset.range_orderEmbOfFin K rfl] at hk
    obtain ⟨j, hj⟩ := Set.mem_range.1 hk
    refine ⟨j.1, by omega, ?_⟩
    obtain ⟨h1, h2⟩ := ht j.1 j.2
    exact hinj h1 ha (by rw [h2]; exact hj)
  · rw [(ht k (by omega)).2, (ht k' (by omega)).2]
    exact (K.orderEmbOfFin rfl).strictMono (show (⟨k, _⟩ : Fin K.card) < ⟨k', _⟩ from hkk)

/-- `Q[u,v]` between two lists: the row segment `segBetween U J J'` is `U[en(J), st(J')]`. -/
theorem segBetween_eq {U J J' : List V} {s t : V} (hs : EndsAt J s) (ht : StartsAt J' t) :
    segBetween U J J' = subpath U s t := by
  unfold segBetween
  rw [show J.getLast? = some s from hs, show J'.head? = some t from ht]

/-! ### Chains of paths -/

omit [DecidableEq V] in
/-- A vertex of the first list precedes a different vertex of the second list in their
concatenation. -/
theorem precedes_append {l₁ l₂ : List V} {a b : V} (ha : a ∈ l₁) (hb : b ∈ l₂) (hab : a ≠ b) :
    Precedes (l₁ ++ l₂) a b := by
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hb
  refine ⟨hab, i, l₁.length + j, by omega, ?_, ?_⟩
  · rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, hia]
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hj, hjb]

/-- A chain `piece c · piece (c+1) ⋯ piece (c+n)` of paths, in which consecutive pieces meet only
in their common end vertex and pieces that are not consecutive are disjoint, is a path; its vertices
and arcs are those of the pieces, and a vertex of an earlier piece precedes every other vertex of a
later piece (the concatenations are walks by the claim `sec_prelim_digraphs.concat_wd`, taken as the
argument `hC`). -/
theorem chain_spec (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {D : Digraph V}
    (piece : ℕ → List V) (c : ℕ) : ∀ n : ℕ,
    (∀ k ≤ n, IsPath D (piece (c + k))) →
    (∀ k < n, ∃ x, EndsAt (piece (c + k)) x ∧ StartsAt (piece (c + k + 1)) x) →
    (∀ k < n, ∀ v ∈ piece (c + k), v ∈ piece (c + k + 1) → EndsAt (piece (c + k)) v) →
    (∀ k l, k + 2 ≤ l → l ≤ n → Disjoint (piece (c + k)).toFinset (piece (c + l)).toFinset) →
    IsPath D (concatFrom piece c n) ∧
    (∀ v, v ∈ concatFrom piece c n ↔ ∃ k ≤ n, v ∈ piece (c + k)) ∧
    (∀ e, e ∈ listArcs (concatFrom piece c n) ↔ ∃ k ≤ n, e ∈ listArcs (piece (c + k))) ∧
    (∀ k l, k < l → l ≤ n → ∀ a ∈ piece (c + k), ∀ b ∈ piece (c + l), a ≠ b →
      Precedes (concatFrom piece c n) a b)
  | 0, hp, _, _, _ => by
    refine ⟨hp 0 le_rfl, fun v => ?_, fun e => ?_, fun k l hkl hl => by omega⟩
    · exact ⟨fun hv => ⟨0, le_rfl, hv⟩, fun ⟨k, hk, hv⟩ => by
        rw [show k = 0 by omega] at hv; exact hv⟩
    · exact ⟨fun he => ⟨0, le_rfl, he⟩, fun ⟨k, hk, he⟩ => by
        rw [show k = 0 by omega] at he; exact he⟩
  | n + 1, hp, hm, hcons, hfar => by
    obtain ⟨ihp, ihm, iha, iho⟩ := chain_spec hC piece c n (fun k hk => hp k (by omega))
      (fun k hk => hm k (by omega)) (fun k hk => hcons k (by omega))
      (fun k l hkl hl => hfar k l hkl (by omega))
    obtain ⟨-, hend, -⟩ := concatFrom_spec hC piece c n (fun k hk => hm k (by omega))
    obtain ⟨x, hx1, hx2⟩ := hm n (by omega)
    have hWx : EndsAt (concatFrom piece c n) x := hend x hx1
    have hP := hp (n + 1) le_rfl
    have hc : c + n + 1 = c + (n + 1) := by ring
    rw [← hc] at hP
    have hdef : concatFrom piece c (n + 1) = concat (concatFrom piece c n) (piece (c + n + 1)) := rfl
    rw [hdef]
    refine ⟨IsPath.concat hC ihp hP hWx hx2 (fun v hv1 hv2 => ?_), fun v => ?_, fun e => ?_,
      fun k l hkl hl a ha b hb hab => ?_⟩
    · obtain ⟨k, hk, hvk⟩ := (ihm v).1 hv1
      rcases Nat.lt_or_ge k n with hlt | hge
      · exact absurd (List.mem_toFinset.2 hv2) (Finset.disjoint_left.1
          (hfar k (n + 1) (by omega) le_rfl) (List.mem_toFinset.2 hvk) |> fun h => by
            rw [hc]; exact h)
      · have hkn : k = n := by omega
        subst hkn
        exact EndsAt.unique (hcons k (by omega) v hvk hv2) hx1
    · rw [mem_concat hWx hx2, ihm]
      constructor
      · rintro (⟨k, hk, hv⟩ | hv)
        · exact ⟨k, by omega, hv⟩
        · exact ⟨n + 1, le_rfl, by rw [← hc]; exact hv⟩
      · rintro ⟨k, hk, hv⟩
        rcases Nat.lt_or_ge k (n + 1) with hlt | hge
        · exact Or.inl ⟨k, by omega, hv⟩
        · rw [show k = n + 1 by omega, ← hc] at hv; exact Or.inr hv
    · rw [mem_listArcs_concat hWx hx2, iha]
      constructor
      · rintro (⟨k, hk, he⟩ | he)
        · exact ⟨k, by omega, he⟩
        · exact ⟨n + 1, le_rfl, by rw [← hc]; exact he⟩
      · rintro ⟨k, hk, he⟩
        rcases Nat.lt_or_ge k (n + 1) with hlt | hge
        · exact Or.inl ⟨k, by omega, he⟩
        · rw [show k = n + 1 by omega, ← hc] at he; exact Or.inr he
    · have hpre : concatFrom piece c n <:+: concat (concatFrom piece c n) (piece (c + n + 1)) :=
        (List.prefix_append _ _).isInfix
      rcases Nat.lt_or_ge l (n + 1) with hlt | hge
      · exact Precedes.of_infix hpre (iho k l hkl (by omega) a ha b hb hab)
      · have hl' : l = n + 1 := by omega
        subst hl'
        rw [← hc] at hb
        have haW : a ∈ concatFrom piece c n := (ihm a).2 ⟨k, by omega, ha⟩
        by_cases hbx : b = x
        · subst hbx
          exact Precedes.of_infix hpre (EndsAt.precedes hWx haW hab)
        · rw [StartsAt.eq_cons hx2, List.mem_cons] at hb
          rcases hb with hb | hb
          · exact absurd hb hbx
          · rw [concat_eq]
            rw [StartsAt.eq_cons hx2, List.tail_cons]
            exact precedes_append haW hb hab

/-! ### The columns of `lem:s3-assembly` as chains -/

/-- The pieces `J_1, U^y_2, J_2, U^y_3, …` of a column: odd positions `2x-1` hold `J_x`, even
positions `2x` hold the row segment `U_{x+1}[en(J_x), st(J_{x+1})]`. -/
def colPiece (U J : ℕ → List V) (k : ℕ) : List V :=
  if k % 2 = 1 then J ((k + 1) / 2) else segBetween (U (k / 2 + 1)) (J (k / 2)) (J (k / 2 + 1))

theorem assemblyColumnAux_eq (U J : ℕ → List V) :
    ∀ n, 1 ≤ n → assemblyColumnAux U J n = concatFrom (colPiece U J) 1 (2 * n - 2)
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [assemblyColumnAux, concatFrom, colPiece]
  | n + 2, _ => by
    rw [assemblyColumnAux, assemblyColumnAux_eq U J (n + 1) (by omega)]
    have e : 2 * (n + 2) - 2 = 2 * (n + 1) - 2 + 1 + 1 := by omega
    rw [e]
    show _ = concat (concat (concatFrom (colPiece U J) 1 (2 * (n + 1) - 2))
      (colPiece U J (1 + (2 * (n + 1) - 2) + 1))) (colPiece U J (1 + (2 * (n + 1) - 2 + 1) + 1))
    have e1 : 1 + (2 * (n + 1) - 2) + 1 = 2 * (n + 1) := by omega
    have e2 : 1 + (2 * (n + 1) - 2 + 1) + 1 = 2 * (n + 1) + 1 := by omega
    rw [e1, e2]
    congr 2
    · simp only [colPiece]
      rw [if_neg (by omega)]
      congr 2 <;> omega
    · simp only [colPiece]
      rw [if_pos (by omega)]
      congr 1; omega

/-! ### The pieces of the rows of `lem:s3-assembly` -/

/-- The piece of row `z` in the cluster `S_g`: the buffer path `Bp i z` in `R_i = S_{2i}` and the mark
`μ i z` in `C_i = S_{2i-1}`. -/
def rowPieceL (Bp μ : ℕ → ℕ → List V) (g z : ℕ) : List V :=
  if g % 2 = 0 then Bp (g / 2) z else μ ((g + 1) / 2) z

/-- The piece of row `z` in the joining linkage `𝓟_g`: the incoming path `mi i (μ i z)` of `C_i` for
`g = 2i-2` and the outgoing path `pl i (μ i z)` for `g = 2i-1`. -/
def rowPieceM (mi pl : ℕ → List V → List V) (μ : ℕ → ℕ → List V) (g z : ℕ) : List V :=
  if g % 2 = 0 then mi (g / 2 + 1) (μ (g / 2 + 1) z) else pl ((g + 1) / 2) (μ ((g + 1) / 2) z)

/-- The pieces of row `z` in the order of the path: position `2g+1` holds the piece in `S_g`,
position `2g+2` the piece in `𝓟_g`. -/
def rowPiece (Bp μ : ℕ → ℕ → List V) (mi pl : ℕ → List V → List V) (z c : ℕ) : List V :=
  if c % 2 = 1 then rowPieceL Bp μ ((c - 1) / 2) z else rowPieceM mi pl μ (c / 2 - 1) z

omit [DecidableEq V] in
theorem rowPieceL_even (Bp μ : ℕ → ℕ → List V) (i z : ℕ) : rowPieceL Bp μ (2 * i) z = Bp i z := by
  simp only [rowPieceL]; rw [if_pos (by omega)]; congr 1; omega

omit [DecidableEq V] in
theorem rowPieceL_odd (Bp μ : ℕ → ℕ → List V) (i z : ℕ) (hi : 1 ≤ i) :
    rowPieceL Bp μ (2 * i - 1) z = μ i z := by
  simp only [rowPieceL]; rw [if_neg (by omega)]; congr 1; omega

omit [DecidableEq V] in
theorem rowPieceM_even (mi pl : ℕ → List V → List V) (μ : ℕ → ℕ → List V) (i z : ℕ) (hi : 1 ≤ i) :
    rowPieceM mi pl μ (2 * i - 2) z = mi i (μ i z) := by
  simp only [rowPieceM]; rw [if_pos (by omega)]
  rw [show (2 * i - 2) / 2 + 1 = i by omega]

omit [DecidableEq V] in
theorem rowPieceM_odd (mi pl : ℕ → List V → List V) (μ : ℕ → ℕ → List V) (i z : ℕ) (hi : 1 ≤ i) :
    rowPieceM mi pl μ (2 * i - 1) z = pl i (μ i z) := by
  simp only [rowPieceM]; rw [if_neg (by omega)]
  rw [show (2 * i - 1 + 1) / 2 = i by omega]

omit [DecidableEq V] in
theorem rowPiece_odd (Bp μ : ℕ → ℕ → List V) (mi pl : ℕ → List V → List V) (z g : ℕ) :
    rowPiece Bp μ mi pl z (2 * g + 1) = rowPieceL Bp μ g z := by
  simp only [rowPiece]; rw [if_pos (by omega)]; congr 1; omega

omit [DecidableEq V] in
theorem rowPiece_even (Bp μ : ℕ → ℕ → List V) (mi pl : ℕ → List V → List V) (z g : ℕ) :
    rowPiece Bp μ mi pl z (2 * g + 2) = rowPieceM mi pl μ g z := by
  simp only [rowPiece]; rw [if_neg (by omega)]; congr 1; omega

/-- The starts of the image of a family of lists. -/
theorem starts_image {s : Finset ℕ} {f : ℕ → List V} {a : ℕ → V} (h : ∀ z ∈ s, StartsAt (f z) (a z)) :
    starts (s.image f) = s.image a := by
  ext x
  simp only [mem_starts, Finset.mem_image]
  constructor
  · rintro ⟨Q, ⟨z, hz, rfl⟩, hx⟩; exact ⟨z, hz, StartsAt.unique (h z hz) hx⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨f z, ⟨z, hz, rfl⟩, h z hz⟩

/-- The ends of the image of a family of lists. -/
theorem ends_image {s : Finset ℕ} {f : ℕ → List V} {a : ℕ → V} (h : ∀ z ∈ s, EndsAt (f z) (a z)) :
    ends (s.image f) = s.image a := by
  ext x
  simp only [mem_ends, Finset.mem_image]
  constructor
  · rintro ⟨Q, ⟨z, hz, rfl⟩, hx⟩; exact ⟨z, hz, EndsAt.unique (h z hz) hx⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨f z, ⟨z, hz, rfl⟩, h z hz⟩

/-- A family of pairwise disjoint non-empty lists indexed by `s` is a linkage with `|s|` paths. -/
theorem image_linkage {D : Digraph V} {s : Finset ℕ} {f : ℕ → List V} (hp : ∀ z ∈ s, IsPath D (f z))
    (hd : ∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → Disjoint (f z).toFinset (f z').toFinset) :
    IsLinkage D (s.image f) ∧ (s.image f).card = s.card := by
  have hinj : Set.InjOn f s := by
    intro z hz z' hz' he
    by_contra hne
    obtain ⟨x, hx⟩ := exists_startsAt (IsPath.ne_nil (hp z hz))
    exact Finset.disjoint_left.1 (hd z hz z' hz' hne) (List.mem_toFinset.2 (StartsAt.mem hx))
      (List.mem_toFinset.2 (he ▸ StartsAt.mem hx))
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, Finset.card_image_of_injOn hinj⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hQ; exact hp z hz
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact hd z hz z' hz' (fun h => hne (by rw [h]))

/-! ### Lists of consecutive pairs -/

omit [DecidableEq V] in
/-- `es = listArcs vs` when `es` lists the consecutive pairs of `vs`. -/
theorem listArcs_eq_of_consecutive {vs : List V} {es : List (V × V)}
    (hlen : es.length + 1 = vs.length)
    (hes : ∀ (i : ℕ) (e : V × V), es[i]? = some e → vs[i]? = some e.1 ∧ vs[i + 1]? = some e.2) :
    es = listArcs vs := by
  apply List.ext_getElem?
  intro i
  unfold listArcs
  rcases h : es[i]? with _ | e
  · have : es.length ≤ i := List.getElem?_eq_none_iff.1 h
    symm
    rw [List.getElem?_eq_none_iff, List.length_zip, List.length_tail]
    omega
  · obtain ⟨h1, h2⟩ := hes i e h
    symm
    rw [List.getElem?_zip_eq_some]
    exact ⟨h1, by rw [List.getElem?_tail]; exact h2⟩

end Paper.Lib.Stage3a2
