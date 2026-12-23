import Paper.Statements.Embed
import Paper.Cited.RW12
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Paper.Checks.LibCopy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Checks for Section 10 (`sec:embed`) and for the cited [RW12, Lemma 4.2]

Non-vacuity witnesses: for every statement of `Paper.Statements.Embed` and for
`Paper.Cited.RW12_lem_4_2`, an explicit instance satisfying all its hypotheses
(`<name>_hyps`), and evaluations of the definitions of `Paper.Defs.Embed` on small inputs.

The instances are built from two reusable pieces (namespace `Paper.Checks.ES1`), also used by the
checks of Section 11 (`Paper.Checks.Stage1`):

* the complete digraph `kD s` on a finite set `s` (all arcs `uv` with `u ≠ v` in `s`), in which any
  two disjoint sets of the same size are joined by a linkage of single arcs (`kD_linkage`), so that
  every subset is a linked set (`kD_isLinkedSet`), disjoint sets are well-linked
  (`kD_wellLinkedTo`) and every linkage is anchored with respect to `s` (`kD_isAnchored`);
* the *block node system* `blockNS n c` in `kD (range (c n))`: node `i` has the carrier
  `kD {c i, …, c i + c - 1}` (the block `blk c i`), the root `c i`, and arrival and departure sets
  equal to the block; and the *block linkages* `blockC n c (i, j)`, the `c` single arcs
  `c i + t → c j + t`, which are pair linkages of order `c` for every set of pairs with distinct
  entries (`isPairLinkages_blockC`), and give routes as in `cor:weight` (`isEmbedRoutes_blockC`) that
  do not meet for non-incident arcs (`meetPairs_blockC_eq_empty`).

The digraph `H` of the instances is the single arc `0 → 1` (`arcH`, with `k_H = 3`), so that `H₃` has
non-incident arcs and the meeting-pairs hypothesis of `cor:weight` is not void.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib Paper.Statements

namespace ES1

/-! ### The complete digraph on a finite set -/

section Complete

variable {V : Type} [DecidableEq V]

/-- The complete digraph on a finite set `s`: all arcs `(u, v)` with `u ≠ v` in `s`. -/
def kD (s : Finset V) : Digraph V where
  verts := s
  arcs := (s ×ˢ s).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact he.1
  loopless := by
    intro e he
    simp only [Finset.mem_filter] at he
    exact he.2

@[simp] theorem kD_verts (s : Finset V) : (kD s).verts = s := rfl

@[simp] theorem mem_kD_arcs {s : Finset V} {e : V × V} :
    e ∈ (kD s).arcs ↔ e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ≠ e.2 := by
  simp [kD, and_assoc]

theorem kD_mono {s t : Finset V} (h : s ⊆ t) : (kD s).IsSubgraph (kD t) := by
  refine ⟨h, ?_⟩
  intro e he
  rw [mem_kD_arcs] at he ⊢
  exact ⟨h he.1, h he.2.1, he.2.2⟩

theorem isPath_kD_pair {s : Finset V} {u v : V} (hu : u ∈ s) (hv : v ∈ s) (h : u ≠ v) :
    IsPath (kD s) [u, v] := isPath_pair.2 (mem_kD_arcs.2 ⟨hu, hv, h⟩)

/-- In a complete digraph, two disjoint sets of the same size are joined by a linkage of single
arcs. -/
theorem kD_linkage {s X Y : Finset V} (hX : X ⊆ s) (hY : Y ⊆ s) (hXY : Disjoint X Y)
    (hc : X.card = Y.card) : ∃ R, IsXYLinkage (kD s) X Y R ∧ R.card = X.card := by
  classical
  obtain ⟨e⟩ : Nonempty (X ≃ Y) := by
    rw [← Fintype.card_eq]; simpa using hc
  let f : X → List V := fun x => [x.1, (e x).1]
  have hfx : ∀ x : X, x.1 ≠ (e x).1 := fun x h =>
    Finset.disjoint_left.1 hXY x.2 (h ▸ (e x).2)
  have hinj : Function.Injective f := by
    intro x y h
    simp only [f, List.cons.injEq] at h
    exact Subtype.ext h.1
  refine ⟨Finset.univ.image f, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_kD_pair (hX x.2) (hY (e x).2) (hfx x)
  · intro Q hQ Q' hQ' hne
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hxy : x ≠ y := fun h => hne (h ▸ rfl)
    have h1 : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have h2 : (e x).1 ≠ (e y).1 := fun h => hxy (e.injective (Subtype.ext h))
    have h3 : x.1 ≠ (e y).1 := fun h => Finset.disjoint_left.1 hXY x.2 (h ▸ (e y).2)
    have h4 : (e x).1 ≠ y.1 := fun h => Finset.disjoint_left.1 hXY y.2 (h ▸ (e x).2)
    simp only [f, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact h1 h
    · exact h3 h
    · exact h4 h
    · exact h2 h
  · intro Q hQ
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨x.1, x.2, rfl⟩, ⟨(e x).1, (e x).2, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]

/-- Every subset of the vertex set of a complete digraph is a linked set (`def:linked`). -/
theorem kD_isLinkedSet {s A : Finset V} (hA : A ⊆ s) : IsLinkedSet (kD s) A :=
  fun _ h₁ _ h₂ hd hc => kD_linkage (h₁.trans hA) (h₂.trans hA) hd hc

/-- In a complete digraph, a set is well-linked to every disjoint set. -/
theorem kD_wellLinkedTo {s X Y : Finset V} (hX : X ⊆ s) (hY : Y ⊆ s) (hXY : Disjoint X Y) :
    WellLinkedTo (kD s) X Y :=
  fun _ h₁ _ h₂ hc => kD_linkage (h₁.trans hX) (h₂.trans hY)
    (Finset.disjoint_of_subset_left h₁ (Finset.disjoint_of_subset_right h₂ hXY)) hc

/-- With respect to the whole vertex set, every linkage of a complete digraph is anchored (trivial
heads and tails). -/
theorem kD_isAnchored {s : Finset V} {R : Finset (List V)} (hR : IsLinkage (kD s) R) :
    IsAnchored (kD s) s R := by
  have hsub : linkVerts R ⊆ s := Paper.Lib.IsLinkage.linkVerts_subset hR
  refine ⟨hR, ⟨fun v => [v], ?_, ?_⟩, ⟨fun v => [v], ?_, ?_⟩⟩
  · intro v hv
    have : v ∈ s := hsub (starts_subset_linkVerts hv)
    exact ⟨Paper.Checks.LibCopy.isPath_singleton this, ⟨v, this, rfl⟩, rfl⟩
  · intro u _ v _ h
    simpa using h
  · intro v hv
    have : v ∈ s := hsub (ends_subset_linkVerts hv)
    exact ⟨Paper.Checks.LibCopy.isPath_singleton this, rfl, ⟨v, this, rfl⟩⟩
  · intro u _ v _ h
    simpa using h

/-- A path on two vertices is a path of the digraph it forms. -/
theorem isPath_listGraph_self {D : Digraph V} {Q : List V} (h : IsPath D Q) :
    IsPath (listGraph Q) Q :=
  ⟨IsWalk.isWalk_listGraph h.1, h.2⟩

end Complete

/-! ### Blocks of consecutive integers, the block node system and the block linkages -/

/-- The block `{c i, …, c i + c - 1}` of `ℕ`. -/
def blk (c i : ℕ) : Finset ℕ := Finset.Ico (c * i) (c * i + c)

theorem mem_blk {c i x : ℕ} : x ∈ blk c i ↔ c * i ≤ x ∧ x < c * i + c := Finset.mem_Ico

theorem add_mem_blk {c i t : ℕ} (ht : t < c) : c * i + t ∈ blk c i :=
  mem_blk.2 ⟨Nat.le_add_right _ _, by omega⟩

/-- Distinct blocks are disjoint. -/
theorem eq_of_mem_blk {c i j x : ℕ} (hi : x ∈ blk c i) (hj : x ∈ blk c j) : i = j := by
  rw [mem_blk] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : c * (i + 1) ≤ c * j := Nat.mul_le_mul_left c h
    rw [Nat.mul_succ] at this
    omega
  · have : c * (j + 1) ≤ c * i := Nat.mul_le_mul_left c h
    rw [Nat.mul_succ] at this
    omega

theorem blk_subset_range {c n i : ℕ} (hi : i < n) : blk c i ⊆ Finset.range (c * n) := by
  intro x hx
  rw [mem_blk] at hx
  have : c * (i + 1) ≤ c * n := Nat.mul_le_mul_left c hi
  rw [Nat.mul_succ] at this
  exact Finset.mem_range.2 (by omega)

/-- The block node system on `n` nodes with blocks of size `c`, in `kD (range (c n))`. -/
def blockNS (n c : ℕ) : NodeSystem ℕ n where
  carrier i := kD (blk c i)
  root i := c * i
  arr i := blk c i
  dep i := blk c i

/-- The ambient digraph of the block node system. -/
def blockD (n c : ℕ) : Digraph ℕ := kD (Finset.range (c * n))

theorem blk_subset_blockD {n c : ℕ} (i : Fin n) : blk c i ⊆ (blockD n c).verts :=
  blk_subset_range i.2

theorem isNodeSystem_blockNS {n c : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) :
    IsNodeSystem (blockD n c) (blockNS n c) := by
  have hroot : ∀ i : ℕ, c * i ∈ blk c i := fun i => by
    simpa using add_mem_blk (i := i) (show 0 < c by omega)
  refine ⟨hn, fun i => kD_mono (blk_subset_blockD i), ?_, fun i => ⟨hroot i, subset_rfl, subset_rfl⟩,
    ?_, ?_⟩
  · intro i j hij
    show Disjoint (blk c i) (blk c j)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hij (Fin.ext (eq_of_mem_blk hx hx'))
  · intro i v hv
    show Reachable (kD (blk c i)) v (c * i)
    by_cases h : v = c * i
    · subst h; exact Paper.Checks.LibCopy.Reachable.refl (hroot i)
    · exact Reachable.of_arc (mem_kD_arcs.2 ⟨hv, hroot i, h⟩)
  · intro i v hv
    show Reachable (kD (blk c i)) (c * i) v
    by_cases h : v = c * i
    · subst h; exact Paper.Checks.LibCopy.Reachable.refl (hroot i)
    · exact Reachable.of_arc (mem_kD_arcs.2 ⟨hroot i, hv, Ne.symm h⟩)

/-- The block linkage from node `i` to node `j`: the `c` single arcs `c i + t → c j + t`. -/
def blockC (n c : ℕ) (p : Fin n × Fin n) : Finset (List ℕ) :=
  (Finset.range c).image (fun t => [c * (p.1 : ℕ) + t, c * (p.2 : ℕ) + t])

theorem mem_blockC {n c : ℕ} {p : Fin n × Fin n} {Q : List ℕ} :
    Q ∈ blockC n c p ↔ ∃ t < c, Q = [c * (p.1 : ℕ) + t, c * (p.2 : ℕ) + t] := by
  simp [blockC, eq_comm]

/-- The vertices of a path of a block linkage lie in the two blocks. -/
theorem mem_blk_of_mem_blockC {n c : ℕ} {p : Fin n × Fin n} {Q : List ℕ} (hQ : Q ∈ blockC n c p)
    {v : ℕ} (hv : v ∈ Q) : v ∈ blk c p.1 ∨ v ∈ blk c p.2 := by
  obtain ⟨t, ht, rfl⟩ := mem_blockC.1 hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact Or.inl (add_mem_blk ht)
  · exact Or.inr (add_mem_blk ht)

theorem blockC_props {n c : ℕ} {p : Fin n × Fin n} (hp : p.1 ≠ p.2) :
    IsXYLinkage (blockD n c) (blk c p.1) (blk c p.2) (blockC n c p) ∧ (blockC n c p).card = c := by
  have hne : (p.1 : ℕ) ≠ p.2 := fun h => hp (Fin.ext h)
  have hblk : ∀ t < c, c * (p.1 : ℕ) + t ≠ c * (p.2 : ℕ) + t := fun t ht h =>
    hne (eq_of_mem_blk (add_mem_blk ht) (h ▸ add_mem_blk ht))
  have hinj : Set.InjOn (fun t => [c * (p.1 : ℕ) + t, c * (p.2 : ℕ) + t]) (Finset.range c : Set ℕ) := by
    intro t _ t' _ h
    simp only [List.cons.injEq] at h
    omega
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨t, ht, rfl⟩ := mem_blockC.1 hQ
    exact isPath_kD_pair (blk_subset_blockD p.1 (add_mem_blk ht))
      (blk_subset_blockD p.2 (add_mem_blk ht)) (hblk t ht)
  · intro Q hQ Q' hQ' hQQ'
    obtain ⟨t, ht, rfl⟩ := mem_blockC.1 (Finset.mem_coe.1 hQ)
    obtain ⟨t', ht', rfl⟩ := mem_blockC.1 (Finset.mem_coe.1 hQ')
    have htt : t ≠ t' := fun h => hQQ' (h ▸ rfl)
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · omega
    · exact hne (eq_of_mem_blk (add_mem_blk ht) (h ▸ add_mem_blk ht'))
    · exact hne (eq_of_mem_blk (h ▸ add_mem_blk ht') (add_mem_blk ht))
    · omega
  · intro Q hQ
    obtain ⟨t, ht, rfl⟩ := mem_blockC.1 hQ
    exact ⟨⟨_, add_mem_blk ht, rfl⟩, ⟨_, add_mem_blk ht, rfl⟩⟩
  · rw [blockC, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The block linkages are pair linkages of order `c` (anchored with respect to all vertices) for
every set `J` of pairs with distinct entries. -/
theorem isPairLinkages_blockC {n c : ℕ} (hc : 1 ≤ c) {J : Finset (Fin n × Fin n)}
    (hJ : ∀ p ∈ J, p.1 ≠ p.2) :
    IsPairLinkages (blockD n c) (blockD n c).verts (blockNS n c) J c (blockC n c) := by
  refine ⟨hc, hJ, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := blockC_props (c := c) (hJ p hp)
  refine ⟨kD_isAnchored h1.1, h1, h2, ?_⟩
  intro Q hQ v hv _
  obtain ⟨t, _, rfl⟩ := mem_blockC.1 hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The vertex set of `blockD` is linked (it is a complete digraph). -/
theorem blockD_linked (n c : ℕ) : IsLinkedSet (blockD n c) (blockD n c).verts :=
  kD_isLinkedSet subset_rfl

/-! ### Routes for `cor:weight` from block linkages -/

section Routes

variable {W : Type} [DecidableEq W]

theorem x_ne_of_arc {H : Digraph W} {α : SubcubicAssignment H} {n : ℕ} {x : W × ℕ → Fin n}
    (hx : Set.InjOn x (H3 H α).verts) {a : (W × ℕ) × (W × ℕ)} (ha : a ∈ (H3 H α).arcs) :
    x a.1 ≠ x a.2 := fun h =>
  (H3 H α).loopless a ha (hx ((H3 H α).arcs_sub a ha).1 ((H3 H α).arcs_sub a ha).2 h)

/-- The block linkages give routes as in `cor:weight` (with `d = c`) for every injection. -/
theorem isEmbedRoutes_blockC {H : Digraph W} {α : SubcubicAssignment H} {n c : ℕ}
    {x : W × ℕ → Fin n} (hx : Set.InjOn x (H3 H α).verts) :
    IsEmbedRoutes (blockD n c) (blockNS n c) (H3 H α).arcs x
      (fun a => blockC n c (x a.1, x a.2)) c := by
  intro a ha
  have hp : (x a.1, x a.2).1 ≠ (x a.1, x a.2).2 := x_ne_of_arc hx ha
  obtain ⟨h1, h2⟩ := blockC_props (c := c) hp
  refine ⟨h2, fun Q hQ => ⟨h1.1.1 Q hQ, h1.2 Q hQ, fun h hh1 hh2 => ?_⟩⟩
  show Disjoint Q.toFinset (blk c h)
  rw [Finset.disjoint_left]
  intro v hv hv'
  rcases mem_blk_of_mem_blockC hQ (List.mem_toFinset.1 hv) with h' | h'
  · exact hh1 (Fin.ext (eq_of_mem_blk hv' h'))
  · exact hh2 (Fin.ext (eq_of_mem_blk hv' h'))

theorem ne_of_nonIncident {U : Type} [DecidableEq U] {a b : U × U} (h : NonIncident a b) :
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
  unfold NonIncident at h
  rw [Finset.disjoint_left] at h
  refine ⟨fun e => h (a := a.1) (by simp) (by simp [e]), fun e => h (a := a.1) (by simp) (by simp [e]),
    fun e => h (a := a.2) (by simp) (by simp [e]), fun e => h (a := a.2) (by simp) (by simp [e])⟩

/-- Block linkages between two pairs on four distinct nodes do not meet. -/
theorem not_meet_blockC_of_ne {n c : ℕ} {p p' : Fin n × Fin n} (h1 : p.1 ≠ p'.1) (h2 : p.1 ≠ p'.2)
    (h3 : p.2 ≠ p'.1) (h4 : p.2 ≠ p'.2) {Q Q' : List ℕ} (hQ : Q ∈ blockC n c p)
    (hQ' : Q' ∈ blockC n c p') : ¬ ∃ v ∈ Q, v ∈ Q' := by
  rintro ⟨v, hv, hv'⟩
  rcases mem_blk_of_mem_blockC hQ hv with h | h <;>
    rcases mem_blk_of_mem_blockC hQ' hv' with h' | h'
  · exact h1 (Fin.ext (eq_of_mem_blk h h'))
  · exact h2 (Fin.ext (eq_of_mem_blk h h'))
  · exact h3 (Fin.ext (eq_of_mem_blk h h'))
  · exact h4 (Fin.ext (eq_of_mem_blk h h'))

theorem meetPairs_blockC_eq_empty_of_ne {n c : ℕ} {p p' : Fin n × Fin n} (h1 : p.1 ≠ p'.1)
    (h2 : p.1 ≠ p'.2) (h3 : p.2 ≠ p'.1) (h4 : p.2 ≠ p'.2) :
    meetPairs (blockC n c p) (blockC n c p') = ∅ := by
  rw [meetPairs, Finset.filter_eq_empty_iff]
  intro pq hpq
  rw [Finset.mem_product] at hpq
  exact not_meet_blockC_of_ne h1 h2 h3 h4 hpq.1 hpq.2

/-- For non-incident arcs `pq`, `p'q'` of `H₃`, the nodes `x_p, x_q, x_{p'}, x_{q'}` are distinct. -/
theorem x_ne_of_nonIncident {H : Digraph W} {α : SubcubicAssignment H} {n : ℕ}
    {x : W × ℕ → Fin n} (hx : Set.InjOn x (H3 H α).verts) {a b : (W × ℕ) × (W × ℕ)}
    (ha : a ∈ (H3 H α).arcs) (hb : b ∈ (H3 H α).arcs) (hab : NonIncident a b) :
    x a.1 ≠ x b.1 ∧ x a.1 ≠ x b.2 ∧ x a.2 ≠ x b.1 ∧ x a.2 ≠ x b.2 := by
  obtain ⟨n1, n2, n3, n4⟩ := ne_of_nonIncident hab
  have ha1 := ((H3 H α).arcs_sub a ha).1
  have ha2 := ((H3 H α).arcs_sub a ha).2
  have hb1 := ((H3 H α).arcs_sub b hb).1
  have hb2 := ((H3 H α).arcs_sub b hb).2
  exact ⟨fun h => n1 (hx ha1 hb1 h), fun h => n2 (hx ha1 hb2 h), fun h => n3 (hx ha2 hb1 h),
    fun h => n4 (hx ha2 hb2 h)⟩

/-- The block routes of non-incident arcs do not meet. -/
theorem not_meet_blockC {H : Digraph W} {α : SubcubicAssignment H} {n c : ℕ}
    {x : W × ℕ → Fin n} (hx : Set.InjOn x (H3 H α).verts) {a b : (W × ℕ) × (W × ℕ)}
    (ha : a ∈ (H3 H α).arcs) (hb : b ∈ (H3 H α).arcs) (hab : NonIncident a b)
    {Q Q' : List ℕ} (hQ : Q ∈ blockC n c (x a.1, x a.2)) (hQ' : Q' ∈ blockC n c (x b.1, x b.2)) :
    ¬ ∃ v ∈ Q, v ∈ Q' := by
  obtain ⟨n1, n2, n3, n4⟩ := x_ne_of_nonIncident hx ha hb hab
  exact not_meet_blockC_of_ne n1 n2 n3 n4 hQ hQ'

theorem meetPairs_blockC_eq_empty {H : Digraph W} {α : SubcubicAssignment H} {n c : ℕ}
    {x : W × ℕ → Fin n} (hx : Set.InjOn x (H3 H α).verts) {a b : (W × ℕ) × (W × ℕ)}
    (ha : a ∈ (H3 H α).arcs) (hb : b ∈ (H3 H α).arcs) (hab : NonIncident a b) :
    meetPairs (blockC n c (x a.1, x a.2)) (blockC n c (x b.1, x b.2)) = ∅ := by
  obtain ⟨n1, n2, n3, n4⟩ := x_ne_of_nonIncident hx ha hb hab
  exact meetPairs_blockC_eq_empty_of_ne n1 n2 n3 n4

end Routes

/-! ### The digraph `H` with one arc, an assignment and an injection -/

/-- The digraph `H` with the vertices `0, 1` and the single arc `0 → 1`; `k_H = 3`. -/
def arcH : Digraph ℕ := ⟨{0, 1}, {(0, 1)}, by decide, by decide⟩

theorem kH_arcH : kH arcH = 3 := by decide

/-- The assignment of `lem:subcubic` for `arcH`: the arc `01` gets the vertex `(v, 0)` of `Z_v` at both
of its ends. -/
def arcα : SubcubicAssignment arcH where
  idx _ _ := 0
  idx_lt _ _ v _ := lt_of_lt_of_le (by norm_num) (subcubicLen_ge_three arcH v)
  idx_inj e he e' he' _ _ _ _ := by
    simp only [arcH, Finset.mem_singleton] at he he'
    rw [he, he']

/-- `H₃` for `arcH`: the two triangles `Z_0`, `Z_1` on `(v, 0), (v, 1), (v, 2)`. -/
theorem H3_arcH_verts :
    (H3 arcH arcα).verts = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} := by decide

/-- The arcs of `H₃` for `arcH`: the two triangles and the added arc `(0,0) → (1,0)`. -/
theorem H3_arcH_arcs :
    (H3 arcH arcα).arcs = {((0, 0), (0, 1)), ((0, 1), (0, 2)), ((0, 2), (0, 0)),
      ((1, 0), (1, 1)), ((1, 1), (1, 2)), ((1, 2), (1, 0)), ((0, 0), (1, 0))} := by decide

/-- The injection `(v, i) ↦ 3v + i` of `V(H₃)` into the nodes `Fin n`, for `n ≥ 6`. -/
def xmap (n : ℕ) (hn : 0 < n) (p : ℕ × ℕ) : Fin n := ⟨(3 * p.1 + p.2) % n, Nat.mod_lt _ hn⟩

theorem xmap_injOn {n : ℕ} (hn : 6 ≤ n) :
    Set.InjOn (xmap n (by omega)) (H3 arcH arcα).verts := by
  have key : ∀ p ∈ (H3 arcH arcα).verts, p.1 ≤ 1 ∧ p.2 < 3 := by
    rw [H3_arcH_verts]; decide
  intro p hp q hq h
  obtain ⟨hp1, hp2⟩ := key p hp
  obtain ⟨hq1, hq2⟩ := key q hq
  have h' := congrArg Fin.val h
  simp only [xmap] at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  exact Prod.ext (by omega) (by omega)

/-- The empty graph on `Fin 6` with the one-colouring. -/
def botColoring : (⊥ : SimpleGraph (Fin 6)).Coloring (Fin 1) :=
  SimpleGraph.Coloring.mk (fun _ => 0) (fun h => absurd h (by simp))

theorem two_exp_one_le_six : 2 * Real.exp 1 * 1 ≤ 6 := by
  have := Real.exp_one_lt_d9
  norm_num at this ⊢
  linarith

end ES1

open ES1

/-! ### `lem:subcubic` -/

/-- `lem_subcubic` (and its steps `no_loops_parallel`, `degree`, `counts`) has no hypothesis besides the
data `H` and `α`; an assignment exists for `arcH`. -/
theorem lem_subcubic_hyps : ∃ H : Digraph ℕ, Nonempty (SubcubicAssignment H) := ⟨arcH, ⟨arcα⟩⟩

/-- Hypotheses of `lem_subcubic.no_loops_parallel`: as for `lem_subcubic`. -/
theorem lem_subcubic_no_loops_parallel_hyps : ∃ H : Digraph ℕ, Nonempty (SubcubicAssignment H) :=
  lem_subcubic_hyps

/-- Hypotheses of `lem_subcubic.degree`: as for `lem_subcubic`. -/
theorem lem_subcubic_degree_hyps : ∃ H : Digraph ℕ, Nonempty (SubcubicAssignment H) :=
  lem_subcubic_hyps

/-- Hypotheses of `lem_subcubic.counts`: as for `lem_subcubic`. -/
theorem lem_subcubic_counts_hyps : ∃ H : Digraph ℕ, Nonempty (SubcubicAssignment H) :=
  lem_subcubic_hyps

/-- Hypotheses of `lem_subcubic.step_sv`: a digraph and one of its vertices (`0` of `arcH`). -/
theorem lem_subcubic_step_sv_hyps : ∃ (H : Digraph ℕ) (v : ℕ), v ∈ H.verts :=
  ⟨arcH, 0, by decide⟩

/-- `lem_subcubic.step_handshake` has no hypothesis besides the digraph `H`; for `arcH` (one arc
between two vertices) both sides equal `2`. -/
theorem lem_subcubic_step_handshake_hyps :
    ∃ H : Digraph ℕ, ∑ v ∈ H.verts, totalDeg H v = 2 ∧ 2 * H.arcs.card = 2 :=
  ⟨arcH, by decide, by decide⟩

/-- Evaluation of `lem:subcubic` on `arcH` (`k_H = 3`): `H₃` has `6 ≤ 9` vertices and `7 ≤ 9` arcs,
every vertex has total degree at most `3` (the ends `(0,0)`, `(1,0)` of the added arc have total
degree `3`, the others `2`), and `|E(H₃)| = |V(H₃)| + |E(H)|`. -/
theorem lem_subcubic_eval_arcH :
    (H3 arcH arcα).verts.card = 6 ∧ (H3 arcH arcα).arcs.card = 7 ∧
    (∀ v ∈ (H3 arcH arcα).verts, totalDeg (H3 arcH arcα) v ≤ 3) ∧
    totalDeg (H3 arcH arcα) (0, 0) = 3 ∧ totalDeg (H3 arcH arcα) (0, 1) = 2 ∧
    addedArc arcα (0, 1) = ((0, 0), (1, 0)) ∧
    subcubicLen arcH 0 = 3 ∧ totalDeg arcH 0 = 1 := by
  refine ⟨by rw [H3_arcH_verts]; rfl, by rw [H3_arcH_arcs]; rfl, ?_, ?_, ?_, rfl, by decide, by decide⟩
  · rw [H3_arcH_verts]
    intro v hv
    unfold totalDeg
    rw [H3_arcH_arcs]
    revert v
    decide
  · unfold totalDeg; rw [H3_arcH_arcs]; decide
  · unfold totalDeg; rw [H3_arcH_arcs]; decide

namespace ES1

/-- Three arcs `01`, `23`, `12` with one route each: `[5,6]`, `[6,7]`, `[6,8]`. -/
def cgE : Finset (ℕ × ℕ) := {(0, 1), (2, 3), (1, 2)}

/-- The routes of `cgE`. -/
def cgR (a : ℕ × ℕ) : Finset (List ℕ) :=
  if a = (0, 1) then {[5, 6]} else if a = (2, 3) then {[6, 7]} else {[6, 8]}

end ES1

/-- Evaluation of the graph `Γ` of the proof of `cor:weight`: the routes of the non-incident arcs `01`
and `23` meet (at `6`), so their vertices are adjacent; the routes of the incident arcs `01` and `12`
also meet, but these vertices are not adjacent; `Γ` has the three vertices `(a, R_a)`, and the colour
class `V_{01}` is a single vertex. -/
theorem conflictGraph_eval :
    (conflictGraph cgE cgR).Adj ⟨((0, 1), [5, 6]), by decide⟩ ⟨((2, 3), [6, 7]), by decide⟩ ∧
    ¬ (conflictGraph cgE cgR).Adj ⟨((0, 1), [5, 6]), by decide⟩ ⟨((1, 2), [6, 8]), by decide⟩ ∧
    (conflictVerts cgE cgR).card = 3 ∧ (conflictClass cgE cgR (0, 1)).card = 1 := by
  refine ⟨⟨show NonIncident ((0 : ℕ), (1 : ℕ)) (2, 3) by unfold NonIncident; decide, 6, by simp,
    by simp⟩, fun h => absurd h.1 (show ¬ NonIncident ((0 : ℕ), (1 : ℕ)) (1, 2) by
      unfold NonIncident; decide), by decide, by decide⟩

/-! ### `prop:indep-transversal` and [RW12, Lemma 4.2] -/

/-- Hypotheses of `prop_indep_transversal`: the empty graph on six vertices, one colour, `t = 1`
(`|V_1| = 6 ≥ 2e`, `m_1 = 0 ≤ 6`). -/
theorem prop_indep_transversal_hyps :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (Γ : SimpleGraph U) (_ : DecidableRel Γ.Adj)
      (r : ℕ) (c : Γ.Coloring (Fin r)) (t : ℝ), 0 < t ∧
      (∀ i : Fin r, 2 * Real.exp 1 * t ≤ ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) ∧
      (∀ i : Fin r, ((Γ.edgeFinset.filter (fun e => ∃ x ∈ e, c x = i)).card : ℝ) ≤
        t * ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) := by
  refine ⟨Fin 6, inferInstance, inferInstance, ⊥, inferInstance, 1, botColoring, 1, one_pos, ?_, ?_⟩
  · intro i
    have : (Finset.univ.filter (fun x => botColoring x = i)).card = 6 := by
      rw [Fin.fin_one_eq_zero i]; rfl
    rw [this]; exact_mod_cast two_exp_one_le_six
  · intro i
    refine le_trans (b := (0 : ℝ)) ?_ (by positivity)
    norm_cast

/-- Hypotheses of `Paper.Cited.RW12_lem_4_2`: the same instance (with the source's count of the
edges with exactly one end in `V_i`). -/
theorem RW12_lem_4_2_hyps :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (Γ : SimpleGraph U) (_ : DecidableRel Γ.Adj)
      (r : ℕ) (c : Γ.Coloring (Fin r)) (t : ℝ), 0 < t ∧
      (∀ i : Fin r, 2 * Real.exp 1 * t ≤ ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) ∧
      (∀ i : Fin r, ((Γ.edgeFinset.filter
          (fun e => (Finset.univ.filter (fun x => x ∈ e ∧ c x = i)).card = 1)).card : ℝ) ≤
        t * ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) := by
  refine ⟨Fin 6, inferInstance, inferInstance, ⊥, inferInstance, 1, botColoring, 1, one_pos, ?_, ?_⟩
  · intro i
    have : (Finset.univ.filter (fun x => botColoring x = i)).card = 6 := by
      rw [Fin.fin_one_eq_zero i]; rfl
    rw [this]; exact_mod_cast two_exp_one_le_six
  · intro i
    refine le_trans (b := (0 : ℝ)) ?_ (by positivity)
    norm_cast

/-! ### `cor:weight` and the steps of its proof -/

/-- The instance of `cor:weight`: `H = arcH`, `n = 6` nodes (blocks of size `d = 2` in the complete
digraph on `{0, …, 11}`), the injection `(v,i) ↦ 3v + i`, and the routes `𝓡_{pq}` = the two arcs
from the block of `x_p` to the block of `x_q`. Routes of non-incident arcs do not meet. -/
theorem cor_weight_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧
    ∃ (α : SubcubicAssignment H) (n d : ℕ), 1 ≤ n ∧ 1 ≤ d ∧
    ∃ (D : Digraph ℕ) (N : NodeSystem ℕ n), IsNodeSystem D N ∧
    ∃ x : ℕ × ℕ → Fin n, Set.InjOn x (H3 H α).verts ∧
    ∃ R : (ℕ × ℕ) × (ℕ × ℕ) → Finset (List ℕ), IsEmbedRoutes D N (H3 H α).arcs x R d ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        ((meetPairs (R a) (R b)).card : ℝ) ≤ (d : ℝ) ^ 2 / (128 * (kH H : ℝ))) := by
  refine ⟨arcH, ⟨0, by decide⟩, arcα, 6, 2, by norm_num, by norm_num, blockD 6 2, blockNS 6 2,
    isNodeSystem_blockNS (by norm_num) (by norm_num), xmap 6 (by norm_num), xmap_injOn le_rfl,
    _, isEmbedRoutes_blockC (xmap_injOn le_rfl), ?_⟩
  intro a ha b hb hab
  rw [meetPairs_blockC_eq_empty (xmap_injOn le_rfl) ha hb hab]
  simp only [Finset.card_empty, Nat.cast_zero]
  positivity

/-- Hypotheses of `cor_weight.hat_path`: the block node system on two nodes of size one, and the
route `[0, 1]` from `Dep_0` to `Arr_1`. -/
theorem cor_weight_hat_path_hyps :
    ∃ (D : Digraph ℕ) (n : ℕ) (N : NodeSystem ℕ n), IsNodeSystem D N ∧
      ∃ (i j : Fin n) (R : List ℕ), IsPath D R ∧ IsXYPath (N.dep i) (N.arr j) R := by
  refine ⟨blockD 2 1, 2, blockNS 2 1, isNodeSystem_blockNS (by norm_num) (by norm_num), 0, 1, [0, 1],
    ?_, ?_⟩
  · exact isPath_kD_pair (by decide) (by decide) (by decide)
  · exact ⟨⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩⟩

/-- Hypotheses of `cor_weight.gamma_coloring`: the arcs of `H₃` for `arcH` with the block routes
(`d = 2`). -/
theorem cor_weight_gamma_coloring_hyps :
    ∃ (E : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (R : (ℕ × ℕ) × (ℕ × ℕ) → Finset (List ℕ)) (d : ℕ),
      ∀ a ∈ E, (R a).card = d :=
  ⟨(H3 arcH arcα).arcs, fun a => blockC 6 2 (xmap 6 (by norm_num) a.1, xmap 6 (by norm_num) a.2), 2,
    fun a ha => (isEmbedRoutes_blockC (xmap_injOn le_rfl) a ha).1⟩

/-- The common hypotheses of `cor_weight.edge_count` and `cor_weight.transversal`. -/
theorem cor_weight_edge_count_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧
    ∃ (α : SubcubicAssignment H) (d : ℕ), 1 ≤ d ∧
    ∃ R : (ℕ × ℕ) × (ℕ × ℕ) → Finset (List ℕ),
      (∀ a ∈ (H3 H α).arcs, (R a).card = d) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        ((meetPairs (R a) (R b)).card : ℝ) ≤ (d : ℝ) ^ 2 / (128 * (kH H : ℝ))) := by
  obtain ⟨H, hH, α, n, d, -, hd, D, N, -, x, -, R, hR, hm⟩ := cor_weight_hyps
  exact ⟨H, hH, α, d, hd, R, fun a ha => (hR a ha).1, hm⟩

/-- Hypotheses of `cor_weight.transversal`: as for `cor_weight.edge_count`. -/
theorem cor_weight_transversal_hyps :
    ∃ H : Digraph ℕ, H.verts.Nonempty ∧
    ∃ (α : SubcubicAssignment H) (d : ℕ), 1 ≤ d ∧
    ∃ R : (ℕ × ℕ) × (ℕ × ℕ) → Finset (List ℕ),
      (∀ a ∈ (H3 H α).arcs, (R a).card = d) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        ((meetPairs (R a) (R b)).card : ℝ) ≤ (d : ℝ) ^ 2 / (128 * (kH H : ℝ))) :=
  cor_weight_edge_count_hyps

/-- Hypotheses of `cor_weight.embed_disjoint`: the instance of `cor_weight_hyps`, the chosen routes
`R_a` = the first block arc `c x_p → c x_q` (an independent set of `Γ`), and `Q_a = R_a`. -/
theorem cor_weight_embed_disjoint_hyps :
    ∃ (H : Digraph ℕ) (α : SubcubicAssignment H) (n d : ℕ) (D : Digraph ℕ) (N : NodeSystem ℕ n),
      IsNodeSystem D N ∧
    ∃ x : ℕ × ℕ → Fin n, Set.InjOn x (H3 H α).verts ∧
    ∃ R : (ℕ × ℕ) × (ℕ × ℕ) → Finset (List ℕ), IsEmbedRoutes D N (H3 H α).arcs x R d ∧
    ∃ Rs Q : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ,
      (∀ a ∈ (H3 H α).arcs, Rs a ∈ R a) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b → ¬ ∃ v ∈ Rs a, v ∈ Rs b) ∧
      (∀ a ∈ (H3 H α).arcs,
        IsPath (((N.carrier (x a.1)).union (listGraph (Rs a))).union (N.carrier (x a.2))) (Q a) ∧
        StartsAt (Q a) (N.root (x a.1)) ∧ EndsAt (Q a) (N.root (x a.2))) := by
  have hx := xmap_injOn (n := 6) le_rfl
  let x := xmap 6 (by norm_num)
  let Rs : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ := fun a => [2 * (x a.1 : ℕ) + 0, 2 * (x a.2 : ℕ) + 0]
  have hRs : ∀ a ∈ (H3 arcH arcα).arcs, Rs a ∈ blockC 6 2 (x a.1, x a.2) :=
    fun a _ => mem_blockC.2 ⟨0, by norm_num, rfl⟩
  refine ⟨arcH, arcα, 6, 2, blockD 6 2, blockNS 6 2,
    isNodeSystem_blockNS (by norm_num) (by norm_num), x, hx, _, isEmbedRoutes_blockC hx, Rs, Rs,
    hRs, fun a ha b hb hab => not_meet_blockC hx ha hb hab (hRs a ha) (hRs b hb), ?_⟩
  intro a ha
  have hp : IsPath (blockD 6 2) (Rs a) :=
    ((blockC_props (c := 2) (x_ne_of_arc hx ha)).1.1.1 _ (hRs a ha))
  refine ⟨?_, rfl, rfl⟩
  have hsub : (listGraph (Rs a)).IsSubgraph
      ((((blockNS 6 2).carrier (x a.1)).union (listGraph (Rs a))).union
        ((blockNS 6 2).carrier (x a.2))) := by
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ he)
  exact IsPath.mono hsub (isPath_listGraph_self hp)

/-- The setting of `cor_weight.upsilon`, `cor_weight.added_arc_paths`, `cor_weight.trim_props` and
`cor_weight.trim_expansion`: paths `Q_a` of `D` from `z_{x_p}` to `z_{x_q}` such that the paths of
non-incident arcs are disjoint. Instance: `arcH`, the complete digraph on `{0, …, 5}`, `z = id`, the
injection `(v,i) ↦ 3v + i`, and `Q_{pq} = [x_p, x_q]`. -/
theorem cor_weight_upsilon_hyps :
    ∃ (H : Digraph ℕ) (α : SubcubicAssignment H) (n : ℕ) (D : Digraph ℕ) (z : Fin n → ℕ)
      (x : ℕ × ℕ → Fin n) (Q : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ),
      (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        Disjoint (Q a).toFinset (Q b).toFinset) := by
  have hx := xmap_injOn (n := 6) le_rfl
  let x := xmap 6 (by norm_num)
  let Q : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ := fun a => [1 * (x a.1 : ℕ) + 0, 1 * (x a.2 : ℕ) + 0]
  have hQ : ∀ a ∈ (H3 arcH arcα).arcs, Q a ∈ blockC 6 1 (x a.1, x a.2) :=
    fun a _ => mem_blockC.2 ⟨0, by norm_num, rfl⟩
  refine ⟨arcH, arcα, 6, blockD 6 1, fun i => 1 * (i : ℕ) + 0, x, Q, fun a ha => ?_, ?_⟩
  · exact ⟨(blockC_props (c := 1) (x_ne_of_arc hx ha)).1.1.1 _ (hQ a ha), rfl, rfl⟩
  · intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact not_meet_blockC hx ha hb hab (hQ a ha) (hQ b hb)
      ⟨v, List.mem_toFinset.1 hv, List.mem_toFinset.1 hv'⟩

/-- Hypotheses of `cor_weight.added_arc_paths`: as for `cor_weight.upsilon`. -/
theorem cor_weight_added_arc_paths_hyps :
    ∃ (H : Digraph ℕ) (α : SubcubicAssignment H) (n : ℕ) (D : Digraph ℕ) (z : Fin n → ℕ)
      (x : ℕ × ℕ → Fin n) (Q : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ),
      (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        Disjoint (Q a).toFinset (Q b).toFinset) :=
  cor_weight_upsilon_hyps

/-- Hypotheses of `cor_weight.trim_props`: as for `cor_weight.upsilon`. -/
theorem cor_weight_trim_props_hyps :
    ∃ (H : Digraph ℕ) (α : SubcubicAssignment H) (n : ℕ) (D : Digraph ℕ) (z : Fin n → ℕ)
      (x : ℕ × ℕ → Fin n) (Q : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ),
      (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        Disjoint (Q a).toFinset (Q b).toFinset) :=
  cor_weight_upsilon_hyps

/-- Hypotheses of `cor_weight.trim_expansion`: as for `cor_weight.upsilon`. -/
theorem cor_weight_trim_expansion_hyps :
    ∃ (H : Digraph ℕ) (α : SubcubicAssignment H) (n : ℕ) (D : Digraph ℕ) (z : Fin n → ℕ)
      (x : ℕ × ℕ → Fin n) (Q : (ℕ × ℕ) × (ℕ × ℕ) → List ℕ),
      (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) ∧
      (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
        Disjoint (Q a).toFinset (Q b).toFinset) :=
  cor_weight_upsilon_hyps

end Paper.Checks
