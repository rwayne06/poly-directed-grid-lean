import Paper.Statements.Stage3b
import Paper.Lib.Linkages
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# An explicit path and cycle of well-linked sets with complete bipartite clusters

Instances used by the non-vacuity checks of Section 13 (`Paper.Checks.Stage3bSetting`,
`Paper.Checks.Stage3b`). The vertex type is `ℕ × ℕ × ℕ`; the vertex `(i, 0, c)` is the vertex `a_{i,c}`
of the interface `A(S_i)` and `(i, 1, c)` is the vertex `b_{i,c}` of `B(S_i)`, for `c ∈ [N]`.

* `hS N i`: the cluster `S_i`, with all arcs `a_{i,c} b_{i,d}` (`c, d ∈ [N]`);
* `hP N n i`: the joining linkage `{b_{i,c} a_{i+1,c}}`, where the index `i + 1` is replaced by `0` for
  `i = n - 1` (the return linkage of a cycle of length `n`);
* `hData N n`, `hD N n`: the data and the union of the cycle of well-linked sets of width `N` and length
  `n`.

Main facts: `hData_isWLPath` (any consecutive clusters `S_a, …, S_b` with `b < n` form a path of
well-linked sets of width `N`), `hData_isWLCycle`, and `hS_realize` (every partial matching from `A(S_i)`
to `B(S_i)` is realized in `S_i` by single arcs).
-/

namespace Paper.Checks

open Paper.Defs

namespace S3bAux

/-! ### Lists given by a function on `range n` -/

section ListFacts

variable {V : Type}

theorem isWalk_map_range {D : Digraph V} {n : ℕ} {f : ℕ → V} (hn : n ≠ 0)
    (hv : ∀ k < n, f k ∈ D.verts) (ha : ∀ k, k + 1 < n → (f k, f (k + 1)) ∈ D.arcs) :
    IsWalk D ((List.range n).map f) := by
  refine ⟨by simpa using hn, ?_, ?_⟩
  · intro v hv'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv'
    exact hv k (List.mem_range.1 hk)
  · rw [List.isChain_map, List.isChain_range]
    intro k hk
    exact ha k (by omega)

theorem nodup_map_range {n : ℕ} {f : ℕ → V} (hf : ∀ a < n, ∀ b < n, f a = f b → a = b) :
    ((List.range n).map f).Nodup :=
  List.Nodup.map_on (fun a ha b hb h => hf a (List.mem_range.1 ha) b (List.mem_range.1 hb) h)
    List.nodup_range

theorem startsAt_map_range {n : ℕ} {f : ℕ → V} (hn : n ≠ 0) :
    StartsAt ((List.range n).map f) (f 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [StartsAt, List.range_succ_eq_map]

theorem endsAt_map_range {n : ℕ} {f : ℕ → V} (hn : n ≠ 0) :
    EndsAt ((List.range n).map f) (f (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [EndsAt, List.range_succ, List.getLast?_append]

theorem isPath_pair [DecidableEq V] {D : Digraph V} {u v : V} (h : (u, v) ∈ D.arcs) :
    IsPath D [u, v] := by
  refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (D.arcs_sub _ h).1
    · exact (D.arcs_sub _ h).2
  · simpa [List.isChain_pair] using h
  · simpa using D.loopless _ h

theorem listGraph_pair_arcs [DecidableEq V] {u v : V} (h : u ≠ v) :
    (listGraph [u, v]).arcs = {(u, v)} := by
  ext e
  simp [listGraph, listArcs, h]

theorem listGraph_pair_verts [DecidableEq V] (u v : V) : (listGraph [u, v]).verts = {u, v} := by
  ext x; simp [listGraph]

theorem innerVerts_pair [DecidableEq V] (u v : V) : innerVerts [u, v] = ∅ := by
  simp [innerVerts]

end ListFacts

/-! ### The clusters and the cycle -/

/-- The vertex type: `(i, t, c)` with cluster index `i`, side `t` (`0`: `A`, `1`: `B`) and label `c`. -/
abbrev SV : Type := ℕ × ℕ × ℕ

/-- The cluster `S_i` of width `N`: all arcs from `A(S_i) = {(i,0,c)}` to `B(S_i) = {(i,1,c)}`. -/
def hS (N i : ℕ) : Digraph SV where
  verts := (Finset.Icc 1 N).image (fun c => (i, 0, c)) ∪ (Finset.Icc 1 N).image (fun c => (i, 1, c))
  arcs := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image (fun cd => ((i, 0, cd.1), (i, 1, cd.2)))
  arcs_sub := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_product] at he
    obtain ⟨⟨c, d⟩, ⟨hc, hd⟩, rfl⟩ := he
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)⟩
  loopless := by
    intro e he
    simp only [Finset.mem_image] at he
    obtain ⟨⟨c, d⟩, _, rfl⟩ := he
    simp

theorem mem_hS_verts {N i a t c : ℕ} :
    (a, t, c) ∈ (hS N i).verts ↔ a = i ∧ t ≤ 1 ∧ 1 ≤ c ∧ c ≤ N := by
  simp only [hS, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro (⟨c', hc', rfl, rfl, rfl⟩ | ⟨c', hc', rfl, rfl, rfl⟩) <;> omega
  · rintro ⟨rfl, ht, hc⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ht with rfl | rfl
    · exact Or.inl ⟨c, hc, rfl, rfl, rfl⟩
    · exact Or.inr ⟨c, hc, rfl, rfl, rfl⟩

theorem mem_hS_arcs {N i a t c a' t' c' : ℕ} :
    ((a, t, c), (a', t', c')) ∈ (hS N i).arcs ↔
      a = i ∧ t = 0 ∧ a' = i ∧ t' = 1 ∧ 1 ≤ c ∧ c ≤ N ∧ 1 ≤ c' ∧ c' ≤ N := by
  simp only [hS, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨d, d', h⟩
    omega
  · intro h
    exact ⟨c, c', by omega⟩

/-- The interface `A(S_i) = {(i,0,c) | c ∈ [N]}`. -/
def hA (N i : ℕ) : Finset SV := (Finset.Icc 1 N).image (fun c => (i, 0, c))

/-- The interface `B(S_i) = {(i,1,c) | c ∈ [N]}`. -/
def hB (N i : ℕ) : Finset SV := (Finset.Icc 1 N).image (fun c => (i, 1, c))

theorem mem_hA {N i a t c : ℕ} : (a, t, c) ∈ hA N i ↔ a = i ∧ t = 0 ∧ 1 ≤ c ∧ c ≤ N := by
  simp only [hA, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc', rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hc'⟩
  · rintro ⟨rfl, rfl, hc⟩; exact ⟨c, hc, rfl, rfl, rfl⟩

theorem mem_hB {N i a t c : ℕ} : (a, t, c) ∈ hB N i ↔ a = i ∧ t = 1 ∧ 1 ≤ c ∧ c ≤ N := by
  simp only [hB, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc', rfl, rfl, rfl⟩; exact ⟨rfl, rfl, hc'⟩
  · rintro ⟨rfl, rfl, hc⟩; exact ⟨c, hc, rfl, rfl, rfl⟩

theorem card_hA (N i : ℕ) : (hA N i).card = N := by
  rw [hA, Finset.card_image_of_injective _ (fun c d h => by simpa using h)]
  simp

theorem card_hB (N i : ℕ) : (hB N i).card = N := by
  rw [hB, Finset.card_image_of_injective _ (fun c d h => by simpa using h)]
  simp

/-- The successor of a cluster index on the cycle of length `n`. -/
def hNext (n i : ℕ) : ℕ := if i + 1 = n then 0 else i + 1

theorem hNext_of_lt {n i : ℕ} (h : i + 1 < n) : hNext n i = i + 1 := by
  simp [hNext]; omega

/-- The joining linkage `𝓟_i = {b_{i,c} a_{i+1,c}}` (the return linkage for `i = n - 1`). -/
def hP (N n i : ℕ) : Finset (List SV) :=
  (Finset.Icc 1 N).image (fun c => [(i, 1, c), (hNext n i, 0, c)])

/-- The data of the cycle of well-linked sets of width `N` and length `n`. -/
def hData (N n : ℕ) : WLData SV := ⟨hS N, hA N, hB N, hP N n⟩

/-- The union of the cycle (`stage3CycleUnion`). -/
def hD (N n : ℕ) : Digraph SV := stage3CycleUnion (hData N n) n

theorem hS_isSubgraph_hD {N n i : ℕ} (hi : i < n) : (hS N i).IsSubgraph (hD N n) := by
  constructor
  · intro v hv
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hv⟩)
  · intro e he
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, he⟩)

theorem hP_path_mem {N n i c : ℕ} (hc : c ∈ Finset.Icc 1 N) :
    [(i, 1, c), (hNext n i, 0, c)] ∈ hP N n i :=
  Finset.mem_image_of_mem _ hc

theorem hP_isPath_hD {N n i c : ℕ} (hi : i < n) (hc : c ∈ Finset.Icc 1 N) :
    IsPath (hD N n) [(i, 1, c), (hNext n i, 0, c)] := by
  apply isPath_pair
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨[(i, 1, c), (hNext n i, 0, c)],
    Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, hP_path_mem hc⟩, ?_⟩)
  rw [listGraph_pair_arcs (by simp)]
  exact Finset.mem_singleton_self _

/-! ### Realizing matchings in a cluster by single arcs -/

/-- In the cluster `S_i`, every set `M` of pairs `(a_{i,c}, b_{i,d})` with distinct first entries and
distinct second entries is realized by the single-arc paths `[u, v]`, `(u, v) ∈ M`. -/
theorem hS_realize {N i : ℕ} {M : Finset (SV × SV)}
    (hM : ∀ e ∈ M, e.1 ∈ hA N i ∧ e.2 ∈ hB N i)
    (h1 : ∀ e ∈ M, ∀ e' ∈ M, e.1 = e'.1 → e = e') (h2 : ∀ e ∈ M, ∀ e' ∈ M, e.2 = e'.2 → e = e') :
    (∀ e ∈ M, IsPath (hS N i) [e.1, e.2]) ∧
      ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → Disjoint [e.1, e.2].toFinset [e'.1, e'.2].toFinset := by
  have hArc : ∀ e ∈ M, (e.1, e.2) ∈ (hS N i).arcs := by
    intro e he
    obtain ⟨⟨a, t, c⟩, ⟨a', t', c'⟩⟩ := e
    obtain ⟨hA', hB'⟩ := hM _ he
    rw [mem_hA] at hA'
    rw [mem_hB] at hB'
    rw [mem_hS_arcs]
    omega
  refine ⟨fun e he => isPath_pair (hArc e he), ?_⟩
  intro e he e' he' hne
  have n1 : e.1 ≠ e'.1 := fun h => hne (h1 e he e' he' h)
  have n2 : e.2 ≠ e'.2 := fun h => hne (h2 e he e' he' h)
  have n3 : e.1 ≠ e'.2 := by
    obtain ⟨⟨a, t, c⟩, _⟩ := e
    obtain ⟨_, ⟨a', t', c'⟩⟩ := e'
    have := (mem_hA.1 (hM _ he).1).2.1
    have := (mem_hB.1 (hM _ he').2).2.1
    simp only [ne_eq, Prod.mk.injEq]
    omega
  have n4 : e.2 ≠ e'.1 := by
    obtain ⟨_, ⟨a, t, c⟩⟩ := e
    obtain ⟨⟨a', t', c'⟩, _⟩ := e'
    have := (mem_hB.1 (hM _ he).2).2.1
    have := (mem_hA.1 (hM _ he').1).2.1
    simp only [ne_eq, Prod.mk.injEq]
    omega
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
    Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with h | h
  · exact n1 h
  · exact n3 h
  · exact n4 h
  · exact n2 h

/-- `A(S_i)` is well-linked to `B(S_i)` in `S_i`. -/
theorem hS_wellLinked (N i : ℕ) : WellLinkedTo (hS N i) (hA N i) (hB N i) := by
  intro X hX Y hY hXY
  let e := Finset.equivOfCardEq hXY
  let M : Finset (SV × SV) := X.attach.image (fun x => (x.1, (e x).1))
  have hM : ∀ p ∈ M, p.1 ∈ X ∧ p.2 ∈ Y ∧ ∃ x : ↥X, p = (x.1, (e x).1) := by
    intro p hp
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨x.2, (e x).2, x, rfl⟩
  have hinj1 : ∀ p ∈ M, ∀ p' ∈ M, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h
    obtain ⟨-, -, x, rfl⟩ := hM p hp
    obtain ⟨-, -, x', rfl⟩ := hM p' hp'
    have : x = x' := Subtype.ext h
    subst this; rfl
  have hinj2 : ∀ p ∈ M, ∀ p' ∈ M, p.2 = p'.2 → p = p' := by
    intro p hp p' hp' h
    obtain ⟨-, -, x, rfl⟩ := hM p hp
    obtain ⟨-, -, x', rfl⟩ := hM p' hp'
    have : x = x' := e.injective (Subtype.ext h)
    subst this; rfl
  obtain ⟨hpath, hdisj⟩ := hS_realize (N := N) (i := i) (M := M)
    (fun p hp => ⟨hX (hM p hp).1, hY (hM p hp).2.1⟩) hinj1 hinj2
  refine ⟨M.image (fun p => [p.1, p.2]), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hQ
    exact hpath p hp
  · intro Q hQ Q' hQ' hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact hdisj p hp p' hp' (fun h => hne (by rw [h]))
  · intro Q hQ
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨p.1, (hM p hp).1, rfl⟩, ⟨p.2, (hM p hp).2.1, rfl⟩⟩
  · rw [Finset.card_image_of_injOn, Finset.card_image_of_injective]
    · simp
    · intro x x' h
      exact Subtype.ext (Prod.mk.inj h).1
    · intro p _ p' _ h
      simp only [List.cons.injEq, and_true] at h
      exact Prod.ext h.1 h.2

/-! ### The path and the cycle of well-linked sets -/

/-- Any consecutive clusters `S_a, …, S_b` (`b < n`) of the cycle form a path of well-linked sets of width
`N` in `hD N n`. -/
theorem hData_isWLPath {N n a b : ℕ} (hN : 1 ≤ N) (hab : a ≤ b) (hbn : b < n) :
    IsWLPath (hD N n) (hData N n) N a b := by
  refine ⟨hN, hab, fun i _ hi => hS_isSubgraph_hD (by omega), ?_, ?_, ?_, ?_⟩
  · intro i j _ _ _ _ hij
    show Disjoint (hS N i).verts (hS N j).verts
    rw [Finset.disjoint_left]
    rintro ⟨x, t, c⟩ h h'
    rw [mem_hS_verts] at h h'
    omega
  · intro i _ _
    refine ⟨?_, ?_, ?_, card_hA N i, card_hB N i, hS_wellLinked N i⟩
    · rintro ⟨x, t, c⟩ h
      change (x, t, c) ∈ hA N i at h
      rw [mem_hA] at h
      show (x, t, c) ∈ (hS N i).verts
      rw [mem_hS_verts]; omega
    · rintro ⟨x, t, c⟩ h
      change (x, t, c) ∈ hB N i at h
      rw [mem_hB] at h
      show (x, t, c) ∈ (hS N i).verts
      rw [mem_hS_verts]; omega
    · show Disjoint (hA N i) (hB N i)
      rw [Finset.disjoint_left]
      rintro ⟨x, t, c⟩ h h'
      rw [mem_hA] at h
      rw [mem_hB] at h'
      omega
  · intro i j _ hi _ hj hij
    show Disjoint (linkVerts (hP N n i)) (linkVerts (hP N n j))
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [linkVerts, hP, Finset.mem_biUnion, Finset.mem_image] at hv hv'
    obtain ⟨Q, ⟨c, _, rfl⟩, hvQ⟩ := hv
    obtain ⟨Q', ⟨c', _, rfl⟩, hvQ'⟩ := hv'
    rw [hNext_of_lt (by omega)] at hvQ
    rw [hNext_of_lt (by omega)] at hvQ'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hvQ hvQ'
    rcases hvQ with rfl | rfl <;> rcases hvQ' with h | h <;> simp at h <;> omega
  · intro i _ hi
    have hnext : hNext n i = i + 1 := hNext_of_lt (by omega)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      exact hP_isPath_hD (by omega) hc
    · intro Q hQ Q' hQ' hne
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
      obtain ⟨c', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv hv'
      rw [hnext] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp at h <;> omega
    · intro Q hQ
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
      have hc' := Finset.mem_Icc.1 hc
      refine ⟨⟨(i, 1, c), ?_, rfl⟩, ⟨(i + 1, 0, c), ?_, ?_⟩⟩
      · show (i, 1, c) ∈ hB N i
        rw [mem_hB]; omega
      · show (i + 1, 0, c) ∈ hA N (i + 1)
        rw [mem_hA]; omega
      · simp [EndsAt, hnext]
    · show (hP N n i).card = N
      rw [hP, Finset.card_image_of_injective _ (fun c d h => by simpa using h)]
      simp
    · intro Q hQ
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨by simp [InternallyDisjoint, innerVerts], by simp [InternallyDisjoint, innerVerts],
        ?_⟩
      intro h _ _ hhi hhi1
      show Disjoint _ (hS N h).verts
      rw [Finset.disjoint_left]
      intro v hv hv'
      rw [hnext] at hv
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> rw [mem_hS_verts] at hv' <;> omega

/-- The clusters `S_0, …, S_{n-1}` with all the linkages form a cycle of well-linked sets of width `N`
and length `n` in `hD N n`. -/
theorem hData_isWLCycle {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) : IsWLCycle (hD N n) (hData N n) N n := by
  have hnext : hNext n (n - 1) = 0 := by simp [hNext]; omega
  refine ⟨hn, hData_isWLPath hN (Nat.zero_le _) (by omega), ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    exact hP_isPath_hD (by omega) hc
  · intro Q hQ Q' hQ' hne
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨c', _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hcc : c ≠ c' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hv hv'
    rw [hnext] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp at h <;> omega
  · intro Q hQ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    have hc' := Finset.mem_Icc.1 hc
    refine ⟨⟨(n - 1, 1, c), ?_, rfl⟩, ⟨(0, 0, c), ?_, ?_⟩⟩
    · show (n - 1, 1, c) ∈ hB N (n - 1)
      rw [mem_hB]; omega
    · show (0, 0, c) ∈ hA N 0
      rw [mem_hA]; omega
    · simp [EndsAt, hnext]
  · show (hP N n (n - 1)).card = N
    rw [hP, Finset.card_image_of_injective _ (fun c d h => by simpa using h)]
    simp
  · intro R hR v hv _
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hR
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · left; rfl
    · right; simp [EndsAt]

end S3bAux

end Paper.Checks
