import Paper.Defs.Stage2
import Paper.Lib.Linkages

/-!
# Helpers for the proofs of Section 12, first half

General facts about lists, finite sets, paths, linkages and the definitions of `Paper.Defs.Stage2`
(the index `nfIndex`, its extreme values, parts of paths of well-linked sets) used by
`Paper.Proofs.Stage2a2`. No statement of this file is a claim of the paper:
`part_isSubgraph_of_isWLPath` uses `sec_prelim_digraphs.path_subgraph` and takes it as its first
argument, so that every proof that uses it has this claim among its hypotheses. The suffix
`densSuffixFrom R z` is the subpath `R[z, en(R)]` of the paper (`Paper.Defs.densSuffixFrom`); that it is a
path from `z` to `en(R)` is the well-definedness of subpaths, so `startsAt_densSuffixFrom`,
`endsAt_densSuffixFrom` and `isPath_densSuffixFrom` take `sec_prelim_digraphs.subpath_wd` as their first
argument and are derived from it (as `Paper.Lib.Geo.suffix_props` and
`Paper.Lib.Stage3a2.listSuffixFrom_spec` are for the same object).
-/

namespace Paper.Lib.Stage2a2

open Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Lists -/

omit [DecidableEq V] in
/-- Consecutive entries of a list, by positions. -/
theorem mem_listArcs_iff_getElem? {W : List V} {a b : V} :
    (a, b) ∈ listArcs W ↔ ∃ k, W[k]? = some a ∧ W[k + 1]? = some b := by
  unfold listArcs
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨k, hk⟩
    rw [List.getElem?_zip_eq_some, List.getElem?_tail] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [List.getElem?_zip_eq_some, List.getElem?_tail]; exact hk⟩

omit [DecidableEq V] in
/-- An entry that is not the first one has a predecessor. -/
theorem exists_pred_of_mem {Q : List V} {v : V} (hv : v ∈ Q) (h : ¬ StartsAt Q v) :
    ∃ u, (u, v) ∈ listArcs Q := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hv
  rcases k with _ | k
  · exact absurd (by rw [StartsAt, List.head?_eq_getElem?]; exact hk) h
  · have hlt : k < Q.length := by
      have := (List.getElem?_eq_some_iff.1 hk).1; omega
    exact ⟨Q[k], mem_listArcs_iff_getElem?.2 ⟨k, List.getElem?_eq_getElem hlt, hk⟩⟩

omit [DecidableEq V] in
/-- An entry that is not the last one has a successor. -/
theorem exists_succ_of_mem {Q : List V} {v : V} (hv : v ∈ Q) (h : ¬ EndsAt Q v) :
    ∃ u, (v, u) ∈ listArcs Q := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hv
  have hlt : k < Q.length := (List.getElem?_eq_some_iff.1 hk).1
  by_cases hk1 : k + 1 < Q.length
  · exact ⟨Q[k + 1], mem_listArcs_iff_getElem?.2 ⟨k, hk, List.getElem?_eq_getElem hk1⟩⟩
  · exfalso
    apply h
    have : k = Q.length - 1 := by omega
    rw [EndsAt, List.getLast?_eq_getElem?, ← this]
    exact hk

/-! ### Chains of sets -/

/-- A chain `Ω 0 ⊆ Ω 1 ⊆ ⋯ ⊆ Ω M` is monotone on `[0, M]`. -/
theorem chain_mono {α : Type} {Ω : ℕ → Finset α} {M : ℕ} (h : ∀ i < M, Ω i ⊆ Ω (i + 1)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ M) : Ω a ⊆ Ω b := by
  induction b, hab using Nat.le_induction with
  | base => exact subset_rfl
  | succ n hn ih => exact (ih (by omega)).trans (h n (by omega))

/-! ### The index `nfIndex` and its extreme values -/

/-- The index is at most `len`. -/
theorem nfIndex_le (p : WLData V) (len : ℕ) (v : V) : nfIndex p len v ≤ len := by
  unfold nfIndex
  split_ifs with h
  · obtain ⟨i, hi, hv⟩ := id h
    exact le_trans (Nat.find_min' h ⟨hi, hv⟩) hi
  · exact Nat.zero_le _

/-- A vertex of a cluster `S_i`, `i ≤ len`, lies in the cluster of its index, which is at most `i`. -/
theorem nfIndex_spec {p : WLData V} {len i : ℕ} {v : V} (hi : i ≤ len) (hv : v ∈ (p.S i).verts) :
    v ∈ (p.S (nfIndex p len v)).verts ∧ nfIndex p len v ≤ i := by
  have h : ∃ i, i ≤ len ∧ v ∈ (p.S i).verts := ⟨i, hi, hv⟩
  unfold nfIndex
  rw [dite_eq_left h]
  exact ⟨(Nat.find_spec h).2, Nat.find_min' h ⟨hi, hv⟩⟩

/-- `min f(X)` is at most the index of every vertex of `X`. -/
theorem nfMinIdx_le {p : WLData V} {len : ℕ} {X : Finset V} {x : V} (hx : x ∈ X) :
    nfMinIdx p len X ≤ nfIndex p len x := by
  unfold nfMinIdx
  rw [dite_eq_left ⟨x, hx⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)

/-- `min f(X)` is attained on a non-empty `X`. -/
theorem exists_eq_nfMinIdx {p : WLData V} {len : ℕ} {X : Finset V} (hX : X.Nonempty) :
    ∃ x ∈ X, nfIndex p len x = nfMinIdx p len X := by
  unfold nfMinIdx
  rw [dite_eq_left hX]
  exact Finset.mem_image.1 (Finset.min'_mem _ _)

/-- `max f(X)` is at least the index of every vertex of `X`. -/
theorem le_nfMaxIdx {p : WLData V} {len : ℕ} {X : Finset V} {x : V} (hx : x ∈ X) :
    nfIndex p len x ≤ nfMaxIdx p len X := by
  unfold nfMaxIdx
  rw [dite_eq_left ⟨x, hx⟩]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)

/-- `max f(X)` is attained on a non-empty `X`. -/
theorem exists_eq_nfMaxIdx {p : WLData V} {len : ℕ} {X : Finset V} (hX : X.Nonempty) :
    ∃ x ∈ X, nfIndex p len x = nfMaxIdx p len X := by
  unfold nfMaxIdx
  rw [dite_eq_left hX]
  exact Finset.mem_image.1 (Finset.max'_mem _ _)

/-- `max f(X) ≤ len`. -/
theorem nfMaxIdx_le {p : WLData V} {len : ℕ} (X : Finset V) : nfMaxIdx p len X ≤ len := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [nfMaxIdx]
  · obtain ⟨x, -, hx⟩ := exists_eq_nfMaxIdx (p := p) (len := len) hX
    rw [← hx]; exact nfIndex_le p len x

/-- `min f(X) ≤ max f(X)` for a non-empty `X`. -/
theorem nfMinIdx_le_nfMaxIdx {p : WLData V} {len : ℕ} {X : Finset V} (hX : X.Nonempty) :
    nfMinIdx p len X ≤ nfMaxIdx p len X := by
  obtain ⟨x, hx⟩ := hX
  exact le_trans (nfMinIdx_le hx) (le_nfMaxIdx hx)

/-! ### Parts of paths of well-linked sets -/

/-- A cluster `S_k` with `i ≤ k ≤ j` is a subgraph of the part `D_{i,j}`. -/
theorem S_isSubgraph_part {p : WLData V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) :
    (p.S k).IsSubgraph (p.part i j) := by
  refine Paper.Lib.IsSubgraph.trans ?_ (Paper.Lib.isSubgraph_union_left _ _)
  exact Paper.Lib.isSubgraph_biUnion (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- A path of a joining linkage `𝓟_k` with `i ≤ k < j` is a subgraph of the part `D_{i,j}`. -/
theorem P_isSubgraph_part {p : WLData V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k < j) {Q : List V}
    (hQ : Q ∈ p.P k) : (listGraph Q).IsSubgraph (p.part i j) := by
  refine Paper.Lib.IsSubgraph.trans ?_ (Paper.Lib.isSubgraph_union_right _ _)
  exact Paper.Lib.listGraph_isSubgraph_linkGraph
    (Finset.mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨h1, h2⟩, hQ⟩)

/-- Parts are monotone in their interval. -/
theorem part_mono {p : WLData V} {i j i' j' : ℕ} (h1 : i' ≤ i) (h2 : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  refine Paper.Lib.union_isSubgraph ?_ ?_
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.biUnion_mono _ ?_) (Paper.Lib.isSubgraph_union_left _ _)
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.linkGraph_mono ?_) (Paper.Lib.isSubgraph_union_right _ _)
    intro Q hQ
    obtain ⟨k, hk, hQ⟩ := Finset.mem_biUnion.1 hQ
    rw [Finset.mem_Ico] at hk
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hQ⟩

/-! ### Linkages and small vertex sets -/

/-- A linkage with more paths than the vertices of a set `X` has a path disjoint from `X`. -/
theorem exists_mem_disjoint_of_card_lt {D : Digraph V} {L : Finset (List V)} {X : Finset V}
    (hL : IsLinkage D L) (h : X.card < L.card) : ∃ P ∈ L, P.toFinset ∩ X = ∅ := by
  by_contra hcon
  push Not at hcon
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · obtain ⟨P, hP⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h)
    simpa using hcon P hP
  · classical
    let g : List V → V := fun P => if hP : (P.toFinset ∩ X).Nonempty then hP.choose else x₀
    have hg : ∀ P ∈ L, g P ∈ P.toFinset ∩ X := by
      intro P hP
      have hne : (P.toFinset ∩ X).Nonempty := hcon P hP
      simp only [g, dite_eq_left hne]
      exact hne.choose_spec
    have hle : L.card ≤ X.card := by
      apply Finset.card_le_card_of_injOn g
      · intro P hP
        exact (Finset.mem_inter.1 (hg P hP)).2
      · intro P hP P' hP' heq
        have h1 := List.mem_toFinset.1 (Finset.mem_inter.1 (hg P hP)).1
        have h2 := List.mem_toFinset.1 (Finset.mem_inter.1 (hg P' hP')).1
        rw [heq] at h1
        exact Paper.Lib.IsLinkage.eq_of_mem hL hP hP' h1 h2
    omega

/-! ### Auxiliary sequences -/

omit [DecidableEq V] in
/-- `seq(a :: Q) = a⁻, a⁺, seq(Q)`. -/
theorem auxSeq_cons (a : V) (Q : List V) : auxSeq (a :: Q) = auxNeg a :: auxPos a :: auxSeq Q := by
  simp [auxSeq, List.flatMap_cons]

omit [DecidableEq V] in
/-- The entry at position `2j` of `seq(Q)` is the negative copy of the entry `j` of `Q`. -/
theorem getElem?_auxSeq_even (Q : List V) (j : ℕ) : (auxSeq Q)[2 * j]? = Q[j]?.map auxNeg := by
  induction Q generalizing j with
  | nil => simp [auxSeq]
  | cons a Q ih =>
    rw [auxSeq_cons]
    rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
      simp [ih]

omit [DecidableEq V] in
/-- The entry at position `2j+1` of `seq(Q)` is the positive copy of the entry `j` of `Q`. -/
theorem getElem?_auxSeq_odd (Q : List V) (j : ℕ) : (auxSeq Q)[2 * j + 1]? = Q[j]?.map auxPos := by
  induction Q generalizing j with
  | nil => simp [auxSeq]
  | cons a Q ih =>
    rw [auxSeq_cons]
    rcases j with _ | j
    · simp
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring]
      simp [ih]

omit [DecidableEq V] in
/-- The entry at position `k` of `seq(Q)` is a copy of the vertex at position `⌊k/2⌋` of `Q`: the
negative copy at even positions, the positive copy at odd positions. -/
theorem getElem?_auxSeq_eq_some {Q : List V} {k : ℕ} {x : V × Bool} (h : (auxSeq Q)[k]? = some x) :
    ∃ j, Q[j]? = some x.1 ∧ ((k = 2 * j ∧ x.2 = false) ∨ (k = 2 * j + 1 ∧ x.2 = true)) := by
  obtain ⟨j, hj | hj⟩ : ∃ j, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  · subst hj
    rw [getElem?_auxSeq_even] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨j, hy, Or.inl ⟨rfl, rfl⟩⟩
  · subst hj
    rw [getElem?_auxSeq_odd] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨j, hy, Or.inr ⟨rfl, rfl⟩⟩

omit [DecidableEq V] in
/-- The entries of `seq(Q)` are the copies of the vertices of `Q`. -/
theorem mem_auxSeq {Q : List V} {x : V × Bool} : x ∈ auxSeq Q ↔ x.1 ∈ Q := by
  obtain ⟨v, b⟩ := x
  simp only [auxSeq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h | h⟩ <;> simp only [Prod.mk.injEq] at h <;> (rw [h.1]; exact ha)
  · intro hv
    cases b
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩

/-! ### Initial segments -/

/-- A downward closed property of the positions `p < n` holds exactly on an initial segment. -/
theorem exists_initial_of_downward {n : ℕ} (P : ℕ → Prop)
    (hP : ∀ p p', p' ≤ p → p < n → P p → P p') : ∃ L ≤ n, ∀ p < n, P p ↔ p < L := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨L, hL, hLP⟩ := ih (fun p p' h1 h2 h3 => hP p p' h1 (by omega) h3)
    by_cases hn : P n
    · refine ⟨n + 1, le_rfl, fun p hp => ⟨fun _ => hp, fun _ => hP n p (by omega) (by omega) hn⟩⟩
    · refine ⟨L, by omega, fun p hp => ?_⟩
      rcases Nat.lt_or_ge p n with h | h
      · exact hLP p h
      · have : p = n := by omega
        subst this
        have : ¬ p < L := by
          intro hpL
          -- `L ≤ p` since `L ≤ n`
          omega
        exact ⟨fun h' => absurd h' hn, fun h' => absurd h' this⟩

/-- Every set of at least `2k+1` natural numbers has `k+1` elements with pairwise gaps at least `2`. -/
theorem exists_spaced_subset (k : ℕ) (I : Finset ℕ) (h : 2 * k + 1 ≤ I.card) :
    ∃ J ⊆ I, J.card = k + 1 ∧ ∀ a ∈ J, ∀ b ∈ J, a ≠ b → 2 ≤ |(a : ℤ) - (b : ℤ)| := by
  induction k generalizing I with
  | zero =>
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < I.card)
    refine ⟨{a}, Finset.singleton_subset_iff.2 ha, rfl, ?_⟩
    intro x hx y hy hxy
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hxy
  | succ k ih =>
    have hne : I.Nonempty := Finset.card_pos.1 (by omega)
    set M := I.max' hne with hM
    set I' := I.filter (fun x => x + 2 ≤ M) with hI'
    have hcard : 2 * k + 1 ≤ I'.card := by
      have hsub : I ⊆ I' ∪ {M, M - 1} := by
        intro x hx
        have hxM : x ≤ M := I.le_max' x hx
        by_cases h2 : x + 2 ≤ M
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h2⟩)
        · refine Finset.mem_union_right _ ?_
          rw [Finset.mem_insert, Finset.mem_singleton]
          omega
      have := Finset.card_le_card hsub
      have := Finset.card_union_le I' {M, M - 1}
      have := Finset.card_le_two (a := M) (b := M - 1)
      omega
    obtain ⟨J, hJ, hJc, hJs⟩ := ih I' hcard
    have hMJ : M ∉ J := fun hm => by
      have := (Finset.mem_filter.1 (hJ hm)).2
      omega
    refine ⟨insert M J, ?_, ?_, ?_⟩
    · exact Finset.insert_subset (I.max'_mem hne) (hJ.trans (Finset.filter_subset _ _))
    · rw [Finset.card_insert_of_notMem hMJ, hJc]
    · have hlt : ∀ x ∈ J, x + 2 ≤ M := fun x hx => (Finset.mem_filter.1 (hJ hx)).2
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · have := hlt b hb
        rw [abs_of_nonneg (by omega)]; omega
      · have := hlt a ha
        rw [abs_of_nonpos (by omega)]; omega
      · exact hJs a ha b hb hab

/-! ### Paths of well-linked sets: subgraph of the ambient digraph, dependence on the data -/

/-- The union of a path of well-linked sets in `D` is a subgraph of `D`. The joining paths are
subgraphs of `D` by `sec_prelim_digraphs.path_subgraph`, which is therefore an argument. -/
theorem part_isSubgraph_of_isWLPath (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    {D : Digraph V} {p : WLData V} {w a b : ℕ}
    (hp : IsWLPath D p w a b) : (p.part a b).IsSubgraph D := by
  refine Paper.Lib.union_isSubgraph ?_ ?_
  · refine Paper.Lib.biUnion_isSubgraph ?_
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact hp.2.2.1 i hi.1 hi.2
  · refine Paper.Lib.linkGraph_isSubgraph hC ?_
    intro Q hQ
    obtain ⟨i, hi, hQ⟩ := Finset.mem_biUnion.1 hQ
    rw [Finset.mem_Ico] at hi
    exact (hp.2.2.2.2.2.2 i hi.1 hi.2).1.1.1 Q hQ

/-- `IsWLPath D p w a b` depends only on the clusters, the interfaces and the linkages `𝓟_i` with
`a ≤ i < b`. -/
theorem IsWLPath.congr {D : Digraph V} {p q : WLData V} {w a b : ℕ} (hS : p.S = q.S) (hA : p.A = q.A)
    (hB : p.B = q.B) (hP : ∀ i, a ≤ i → i < b → p.P i = q.P i) (hp : IsWLPath D p w a b) :
    IsWLPath D q w a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  rw [hS, hA, hB] at *
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_⟩
  · intro i j hi hib hj hjb hij
    rw [← hP i hi hib, ← hP j hj hjb]
    exact h6 i j hi hib hj hjb hij
  · intro i hi hib
    rw [← hP i hi hib]
    exact h7 i hi hib

/-- `IsWLPath.congr` in both directions. -/
theorem isWLPath_congr {D : Digraph V} {p q : WLData V} {w a b : ℕ} (hS : p.S = q.S) (hA : p.A = q.A)
    (hB : p.B = q.B) (hP : ∀ i, a ≤ i → i < b → p.P i = q.P i) :
    IsWLPath D p w a b ↔ IsWLPath D q w a b :=
  ⟨IsWLPath.congr hS hA hB hP,
    IsWLPath.congr hS.symm hA.symm hB.symm (fun i h1 h2 => (hP i h1 h2).symm)⟩

/-- The union `D_{a,b}` depends only on the clusters and the linkages `𝓟_i` with `a ≤ i < b`. -/
theorem part_congr {p q : WLData V} {a b : ℕ} (hS : p.S = q.S)
    (hP : ∀ i, a ≤ i → i < b → p.P i = q.P i) : p.part a b = q.part a b := by
  unfold WLData.part
  rw [hS]
  congr 2
  refine Finset.biUnion_congr rfl ?_
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact hP i hi.1 hi.2

/-! ### Positions in lists without repetition, suffixes, chosen paths of a family -/

omit [DecidableEq V] in
/-- In a list without repetition, a vertex occurs at one position only. -/
theorem nodup_getElem?_inj {L : List V} (h : L.Nodup) {i j : ℕ} {v : V} (hi : L[i]? = some v)
    (hj : L[j]? = some v) : i = j := by
  have hi' := List.getElem?_eq_some_iff.1 hi
  have hj' := List.getElem?_eq_some_iff.1 hj
  obtain ⟨hil, hiv⟩ := hi'
  obtain ⟨hjl, hjv⟩ := hj'
  exact (List.Nodup.getElem_inj_iff h).1 (hiv.trans hjv.symm)

/-- `densSuffixFrom R z` is the subpath `R[z, en(R)]`, for a list `R` without repetition that ends at `y`
and contains `z` (an identity of lists), and `z = y` or `z` precedes `y` on `R`. -/
theorem densSuffixFrom_eq_subpath {R : List V} {z y : V} (hR : R.Nodup) (hz : z ∈ R) (hy : EndsAt R y) :
    densSuffixFrom R z = subpath R z y ∧ (z = y ∨ Precedes R z y) := by
  refine ⟨(Paper.Lib.subpath_eq_drop hR hy hz).symm, ?_⟩
  by_cases h : z = y
  · exact Or.inl h
  · exact Or.inr (Paper.Lib.EndsAt.precedes hy hz h)

/-- The suffix `R[z, en(R)]` (as `densSuffixFrom`) of a list without repetition starts at `z` (derived
from the claim `sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem startsAt_densSuffixFrom (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {R : List V}
    {z : V} (hR : R.Nodup) (hz : z ∈ R) : StartsAt (densSuffixFrom R z) z := by
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (List.ne_nil_of_mem hz)
  obtain ⟨he, hzy⟩ := densSuffixFrom_eq_subpath hR hz hy
  rw [he]
  exact Paper.Lib.startsAt_subpath' hC hR hz hzy

/-- The suffix `R[z, en(R)]` of a list without repetition ends where `R` ends (derived from the claim
`sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem endsAt_densSuffixFrom (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {R : List V}
    {z y : V} (hR : R.Nodup) (hz : z ∈ R) (hy : EndsAt R y) :
    EndsAt (densSuffixFrom R z) y := by
  obtain ⟨he, hzy⟩ := densSuffixFrom_eq_subpath hR hz hy
  rw [he]
  exact Paper.Lib.endsAt_subpath' hC hR hz hzy

/-- The suffix `R[z, en(R)]` of a path is a path (derived from the claim
`sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem isPath_densSuffixFrom (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {R : List V} {z : V} (hR : IsPath D R) (hz : z ∈ R) : IsPath D (densSuffixFrom R z) := by
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (List.ne_nil_of_mem hz)
  obtain ⟨he, hzy⟩ := densSuffixFrom_eq_subpath hR.2 hz hy
  rw [he]
  exact Paper.Lib.IsPath.subpath hC hR hz hzy

/-- `linkPathFrom X o` is a member of `X` with first vertex `o`, if there is one. -/
theorem linkPathFrom_spec {X : Finset (List V)} {o : Option V} (h : ∃ Q ∈ X, Q.head? = o) :
    linkPathFrom X o ∈ X ∧ (linkPathFrom X o).head? = o := by
  unfold linkPathFrom
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- `linkPathTo X o` is a member of `X` with last vertex `o`, if there is one. -/
theorem linkPathTo_spec {X : Finset (List V)} {o : Option V} (h : ∃ Q ∈ X, Q.getLast? = o) :
    linkPathTo X o ∈ X ∧ (linkPathTo X o).getLast? = o := by
  unfold linkPathTo
  rw [dite_eq_left h]
  exact Classical.choose_spec h

omit [DecidableEq V] in
/-- An entry of `L₁` precedes a different entry of `L₂` on `L₁ ++ L₂`. -/
theorem precedes_append {L₁ L₂ : List V} {u v : V} (hu : u ∈ L₁) (hv : v ∈ L₂) (hne : u ≠ v) :
    Precedes (L₁ ++ L₂) u v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hv
  have hil : i < L₁.length := (List.getElem?_eq_some_iff.1 hi).1
  refine ⟨hne, i, L₁.length + j, by omega, ?_, ?_⟩
  · rw [List.getElem?_append_left hil]; exact hi
  · rw [List.getElem?_append_right (by omega)]; simpa using hj

end Paper.Lib.Stage2a2
