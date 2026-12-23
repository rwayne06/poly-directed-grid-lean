import Paper.Defs.Chains
import Paper.Lib.Linkages

/-!
# Helpers for the proofs of Section 5 (windowed webs and chains)

General facts used by the proofs in `Paper.Proofs.Chains*` (no claim of the paper is stated here):
* `firstOn`, `Sees` and pieces: membership and basic properties;
* `rk r Y a`, the number of elements of `Y` below `a` for a relation `r`, and its properties when
  `r` is a strict linear order on `Y` (used for the order of the lines of a chain), or when `Y` is
  listed in increasing order. These are facts about finite strict linear orders; that the lines of a
  chain are so ordered is the claim `sec_chains.line_order`, and the count `|Low(c,x)| = x` of
  `def_chain.low_wd` is proved in the proof of that claim;
* counting ordered pairs `(x, y)` with `f x < f y`;
* membership in the states, the digraph of states, lower and upper parts;
* sequences of states, pieces of lines, clusters, interfaces and gaps of the construction before
  `lem:seqpath`, and the vertices of the union of a path of well-linked sets.
-/

namespace Paper.Lib.Chains

open Paper.Defs Paper.Defs.WindowedWeb Paper.Lib

/-- The number of elements of `Y` below `a` for the relation `r`. -/
def rk {α : Type} (r : α → α → Prop) [DecidableRel r] (Y : Finset α) (a : α) : ℕ :=
  (Y.filter (fun b => r b a)).card

section Rank

variable {α : Type} {r : α → α → Prop} [DecidableRel r] {Y : Finset α}

theorem rk_lt_card (hirr : ∀ a ∈ Y, ¬ r a a) {a : α} (ha : a ∈ Y) : rk r Y a < Y.card := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun h => hirr a ha ?_⟩
  exact (Finset.mem_filter.1 (h ha)).2

theorem rk_lt_rk (hirr : ∀ a ∈ Y, ¬ r a a)
    (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, r a b → r b c → r a c)
    {a b : α} (ha : a ∈ Y) (hb : b ∈ Y) (hab : r a b) : rk r Y a < rk r Y b := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, htr x hx.1 a ha b hb hx.2 hab⟩
  · have : a ∈ Y.filter (fun x => r x b) := Finset.mem_filter.2 ⟨ha, hab⟩
    exact hirr a ha (Finset.mem_filter.1 (h this)).2

theorem rel_of_rk_lt (hirr : ∀ a ∈ Y, ¬ r a a)
    (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, r a b → r b c → r a c)
    (htot : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → r a b ∨ r b a)
    {a b : α} (ha : a ∈ Y) (hb : b ∈ Y) (h : rk r Y a < rk r Y b) : r a b := by
  have hne : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  rcases htot a ha b hb hne with h' | h'
  · exact h'
  · exact absurd (rk_lt_rk hirr htr hb ha h') (by omega)

theorem rk_injOn (hirr : ∀ a ∈ Y, ¬ r a a)
    (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, r a b → r b c → r a c)
    (htot : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → r a b ∨ r b a) : Set.InjOn (rk r Y) Y := by
  intro a ha b hb h
  by_contra hne
  rcases htot a ha b hb hne with h' | h'
  · exact absurd h (ne_of_lt (rk_lt_rk hirr htr ha hb h'))
  · exact absurd h (ne_of_gt (rk_lt_rk hirr htr hb ha h'))

theorem image_rk (hirr : ∀ a ∈ Y, ¬ r a a)
    (htr : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, r a b → r b c → r a c)
    (htot : ∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → r a b ∨ r b a) :
    Y.image (rk r Y) = Finset.range Y.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (rk_lt_card hirr ha)
  · rw [Finset.card_range, Finset.card_image_of_injOn (rk_injOn hirr htr htot)]

end Rank

section RankList

variable {α : Type} [DecidableEq α] {r : α → α → Prop} [DecidableRel r]

theorem filter_rel_getElem {l : List α} (hpw : l.Pairwise r)
    (hirr : ∀ a ∈ l, ¬ r a a) (hasymm : ∀ a ∈ l, ∀ b ∈ l, r a b → ¬ r b a) (i : ℕ)
    (hi : i < l.length) : l.toFinset.filter (fun b => r b l[i]) = (l.take i).toFinset := by
  ext b
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hb, hr⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rcases lt_trichotomy j i with h | rfl | h
    · exact List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
    · exact absurd hr (hirr _ hb)
    · exact absurd hr (hasymm _ (List.getElem_mem _) _ hb (List.pairwise_iff_getElem.1 hpw i j hi hj h))
  · intro hb
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
    refine ⟨List.getElem_mem _, ?_⟩
    exact List.pairwise_iff_getElem.1 hpw j i (by omega) hi (by omega)

theorem rk_getElem {l : List α} (hnd : l.Nodup) (hpw : l.Pairwise r)
    (hirr : ∀ a ∈ l, ¬ r a a) (hasymm : ∀ a ∈ l, ∀ b ∈ l, r a b → ¬ r b a) (i : ℕ)
    (hi : i < l.length) : rk r l.toFinset l[i] = i := by
  unfold rk
  rw [filter_rel_getElem hpw hirr hasymm i hi, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
  simp; omega

theorem filter_rk_lt_of_list {l : List α} (hnd : l.Nodup) (hpw : l.Pairwise r)
    (hirr : ∀ a ∈ l, ¬ r a a) (hasymm : ∀ a ∈ l, ∀ b ∈ l, r a b → ¬ r b a) (x : ℕ) :
    l.toFinset.filter (fun a => rk r l.toFinset a < x) = (l.take x).toFinset := by
  ext b
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hb, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rw [rk_getElem hnd hpw hirr hasymm j hj] at h
    exact List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
  · intro hb
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hb
    have hjl : j < l.length := by omega
    refine ⟨List.getElem_mem _, ?_⟩
    rw [rk_getElem hnd hpw hirr hasymm j hjl]; omega

theorem toFinset_sdiff_take {l : List α} (hnd : l.Nodup) (x : ℕ) :
    l.toFinset \ (l.take x).toFinset = (l.drop x).toFinset := by
  have hd : ∀ a ∈ l.take x, ∀ b ∈ l.drop x, a ≠ b := by
    have := hnd; rw [← List.take_append_drop x l] at this
    exact (List.nodup_append.1 this).2.2
  ext b
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨hb, hn⟩
    rw [← List.take_append_drop x l, List.mem_append] at hb
    exact hb.resolve_left hn
  · intro hb
    exact ⟨List.mem_of_mem_drop hb, fun h => hd b h b hb rfl⟩

end RankList

section Pairs

variable {α : Type} [DecidableEq α]

theorem card_pairs_lt_add_gt (S : Finset α) (f : α → ℕ) :
    ((S ×ˢ S).filter (fun p => f p.2 < f p.1)).card =
      ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card := by
  have : (S ×ˢ S).filter (fun p => f p.2 < f p.1) =
      ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).image Prod.swap := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨p.2, p.1, ⟨⟨h2, h1⟩, h⟩, rfl⟩
    · rintro ⟨x, y, ⟨⟨h1, h2⟩, h⟩, rfl⟩; exact ⟨⟨h2, h1⟩, h⟩
  rw [this, Finset.card_image_of_injective _ Prod.swap_injective]

theorem two_mul_card_pairs_lt_le (S : Finset α) (f : α → ℕ) :
    2 * ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card ≤ S.card * S.card - S.card := by
  rw [← Finset.offDiag_card, two_mul]
  nth_rewrite 1 [← card_pairs_lt_add_gt S f]
  rw [← Finset.card_union_of_disjoint]
  · apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_offDiag]
    rcases hp with ⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩
    · exact ⟨h1, h2, fun he => by rw [he] at h; exact lt_irrefl _ h⟩
    · exact ⟨h1, h2, fun he => by rw [he] at h; exact lt_irrefl _ h⟩
  · rw [Finset.disjoint_left]
    intro p hp hp'
    have := (Finset.mem_filter.1 hp).2
    have := (Finset.mem_filter.1 hp').2
    omega

theorem two_mul_card_pairs_lt_eq (S : Finset α) (f : α → ℕ) (hinj : Set.InjOn f S) :
    2 * ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card = S.card * S.card - S.card := by
  rw [← Finset.offDiag_card, two_mul]
  nth_rewrite 1 [← card_pairs_lt_add_gt S f]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨h1, h2⟩, h⟩ | ⟨⟨h1, h2⟩, h⟩)
      · exact ⟨h1, h2, fun he => by rw [he] at h; exact lt_irrefl _ h⟩
      · exact ⟨h1, h2, fun he => by rw [he] at h; exact lt_irrefl _ h⟩
    · rintro ⟨h1, h2, hne⟩
      have : f p.1 ≠ f p.2 := fun h => hne (hinj h1 h2 h)
      rcases lt_or_gt_of_ne this with h | h
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
  · rw [Finset.disjoint_left]
    intro p hp hp'
    have := (Finset.mem_filter.1 hp).2
    have := (Finset.mem_filter.1 hp').2
    omega

theorem card_pairs_lt_eq_choose (S : Finset α) (f : α → ℕ) (hinj : Set.InjOn f S) :
    ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card = S.card.choose 2 := by
  have h := two_mul_card_pairs_lt_eq S f hinj
  rw [Nat.choose_two_right, ← Nat.mul_sub_one] at *
  omega

theorem card_pairs_lt_le_choose (S : Finset α) (f : α → ℕ) :
    ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card ≤ S.card.choose 2 := by
  have h := two_mul_card_pairs_lt_le S f
  rw [Nat.choose_two_right, ← Nat.mul_sub_one] at *
  omega

end Pairs

variable {V : Type} [DecidableEq V]

theorem firstOn_eq_some {q a : List V} {u : V} (h : firstOn q a = some u) : u ∈ q ∧ u ∈ a := by
  unfold firstOn at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem mem_firstOn {q a : List V} {u : V} (h : u ∈ firstOn q a) : u ∈ q ∧ u ∈ a :=
  firstOn_eq_some (Option.mem_def.1 h)

theorem firstOn_isSome {q a : List V} (h : Meets q a) : ∃ u, firstOn q a = some u := by
  obtain ⟨v, hvq, hva⟩ := h
  have : (firstOn q a).isSome := by
    unfold firstOn; exact List.find?_isSome.2 ⟨v, hvq, by simpa using hva⟩
  exact Option.isSome_iff_exists.1 this

theorem sees_iff {q a b : List V} :
    Sees q a b ↔ ∃ u v, firstOn q a = some u ∧ firstOn q b = some v ∧ Precedes q u v := by
  unfold Sees; simp only [Option.mem_def]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩; exact ⟨u, v, hu, hv, h⟩
  · rintro ⟨u, v, hu, hv, h⟩; exact ⟨u, hu, v, hv, h⟩

/-- Pieces: membership. -/
theorem mem_piece {W : WindowedWeb V} {a : List V} {k : ℕ} {v : V} :
    v ∈ W.piece a k ↔ v ∈ a ∧ v ∈ W.I k := by
  unfold WindowedWeb.piece; simp

theorem mem_statesOf {C : Finset (WebChain V)} {s : WebState V} :
    s ∈ statesOf C ↔ s.c ∈ C ∧ s.x ≤ s.c.Y.card := by
  unfold statesOf
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨c, hc, x, hx, rfl⟩; exact ⟨hc, Nat.lt_succ_iff.1 hx⟩
  · rintro ⟨hc, hx⟩; exact ⟨s.c, hc, s.x, by omega, rfl⟩

theorem mem_statesDigraph_verts {w₀ : ℕ} {C : Finset (WebChain V)} {s : WebState V} :
    s ∈ (statesDigraph w₀ C).verts ↔ s.c ∈ C ∧ s.x ≤ s.c.Y.card := mem_statesOf

theorem rank_eq_rk (c : WebChain V) (a : List V) : c.rank a = rk (Sees c.q) c.Y a := rfl

theorem rank_le_card (c : WebChain V) (a : List V) : c.rank a ≤ c.Y.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem mem_low {c : WebChain V} {x : ℕ} {a : List V} : a ∈ c.low x ↔ a ∈ c.Y ∧ c.rank a < x :=
  Finset.mem_filter

theorem mem_up {c : WebChain V} {x : ℕ} {a : List V} : a ∈ c.up x ↔ a ∈ c.Y ∧ x ≤ c.rank a := by
  unfold WebChain.up; rw [Finset.mem_sdiff, mem_low]; constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra h; exact h2 ⟨h1, by omega⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => by omega⟩

/-- The level of a line of a chain in a set of chains lies in `[1, L]` under a level colouring. -/
theorem level_mem_Icc {w₀ L : ℕ} {C : Finset (WebChain V)} {lam : WebState V → ℕ}
    (hcol : IsLevelColouring w₀ L C lam) {c : WebChain V} (hc : c ∈ C) (a : List V) :
    level lam c a ∈ Finset.Icc 1 L :=
  hcol.1 _ (mem_statesDigraph_verts.2 ⟨hc, rank_le_card c a⟩)


theorem mem_statesDigraph_arcs {w₀ : ℕ} {C : Finset (WebChain V)} {e : WebState V × WebState V} :
    e ∈ (statesDigraph w₀ C).arcs ↔
      (e.1 ∈ statesOf C ∧ e.2 ∈ statesOf C) ∧ WebState.Legal w₀ e.1 e.2 ∧ e.1 ≠ e.2 := by
  show e ∈ ((statesOf C) ×ˢ (statesOf C)).filter _ ↔ _
  rw [Finset.mem_filter, Finset.mem_product]

/-! ### Sequences, pieces, clusters and gaps -/

section Seq

variable {W : WindowedWeb V} {w₀ L : ℕ} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}

theorem seq_state (h : W.IsSequence w₀ ((List.range (L + 1)).map s)) {i : ℕ} (hi : i ≤ L) :
    W.IsState w₀ (s i) :=
  h.1 _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)

theorem seq_legal (h : W.IsSequence w₀ ((List.range (L + 1)).map s)) {i : ℕ} (hi : i < L) :
    WebState.Legal w₀ (s i) (s (i + 1)) := by
  have h2 := h.2
  rw [List.isChain_map, List.isChain_range_succ] at h2
  exact h2 i hi

theorem seq_window (h : W.IsSequence w₀ ((List.range (L + 1)).map s)) {i : ℕ} (hi : i ≤ L) :
    (s i).c.k ∈ W.windows := (seq_state h hi).1.1

theorem seq_Y_sub (h : W.IsSequence w₀ ((List.range (L + 1)).map s)) {i : ℕ} (hi : i ≤ L) :
    (s i).c.Y ⊆ W.A := (seq_state h hi).1.2.2.1

theorem low_sub_Y (st : WebState V) : st.low ⊆ st.c.Y := Finset.filter_subset _ _

theorem up_sub_Y (st : WebState V) : st.up ⊆ st.c.Y := Finset.sdiff_subset

theorem U_sub_low (h : W.IsSeqConstruction w₀ L s U) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    U i ⊆ (s i).low := fun _ ha => (Finset.mem_inter.1 ((h.2 i hi).1 ha)).2

theorem U_sub_up (h : W.IsSeqConstruction w₀ L s U) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    U i ⊆ (s (i - 1)).up := fun _ ha => (Finset.mem_inter.1 ((h.2 i hi).1 ha)).1

theorem U_card (h : W.IsSeqConstruction w₀ L s U) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    (U i).card = w₀ := (h.2 i hi).2

theorem U_sub_A (h : W.IsSeqConstruction w₀ L s U) {i : ℕ} (hi : i ∈ Finset.Icc 1 L) :
    U i ⊆ W.A := fun _ ha =>
  seq_Y_sub h.1 (Finset.mem_Icc.1 hi).2 (low_sub_Y _ (U_sub_low h hi ha))

end Seq

section Lines

variable {D : Digraph V} {W : WindowedWeb V}

theorem line_nodup (hW : IsWindowedWeb D W) {a : List V} (ha : a ∈ W.A) : a.Nodup :=
  (IsLinkage.isPath hW.1 ha).2

theorem line_eq (hW : IsWindowedWeb D W) {a b : List V} (ha : a ∈ W.A) (hb : b ∈ W.A) {x : V}
    (hxa : x ∈ a) (hxb : x ∈ b) : a = b := IsLinkage.eq_of_mem hW.1 ha hb hxa hxb

theorem piece_infix (hW : IsWindowedWeb D W) {a : List V} (ha : a ∈ W.A) {k : ℕ}
    (hk : k ∈ W.windows) : W.piece a k <:+: a := hW.2.2.2.2.1 a ha k hk

theorem piece_order (hW : IsWindowedWeb D W) {a : List V} (ha : a ∈ W.A) {k k' : ℕ}
    (hk : k ∈ W.windows) (hk' : k' ∈ W.windows) (hlt : k < k') {u v : V}
    (hu : u ∈ W.piece a k) (hv : v ∈ W.piece a k') : Precedes a u v :=
  hW.2.2.2.2.2 a ha k hk k' hk' hlt u hu v hv

theorem crosser_sub (hW : IsWindowedWeb D W) {k : ℕ} (hk : k ∈ W.windows) {q : List V}
    (hq : q ∈ W.Q k) {v : V} (hv : v ∈ q) : v ∈ W.I k := (hW.2.2.2.1 k hk).2 q hq v hv

theorem crosser_isPath (hW : IsWindowedWeb D W) {k : ℕ} (hk : k ∈ W.windows) {q : List V}
    (hq : q ∈ W.Q k) : IsPath D q := IsLinkage.isPath (hW.2.2.2.1 k hk).1 hq

theorem line_isPath (hW : IsWindowedWeb D W) {a : List V} (ha : a ∈ W.A) : IsPath D a :=
  IsLinkage.isPath hW.1 ha

end Lines

theorem eq_or_precedes_of_endsAt {l b : List V} (hl : l <:+: b) {x u : V}
    (hx : x ∈ l) (hu : EndsAt l u) : x = u ∨ Precedes b x u := by
  by_cases h : x = u
  · exact Or.inl h
  · exact Or.inr (Precedes.of_infix hl (EndsAt.precedes hu hx h))

theorem eq_or_precedes_of_startsAt {l b : List V} (hl : l <:+: b) {x v : V}
    (hx : x ∈ l) (hv : StartsAt l v) : x = v ∨ Precedes b v x := by
  by_cases h : x = v
  · exact Or.inl h
  · exact Or.inr (Precedes.of_infix hl (StartsAt.precedes hv hx (Ne.symm h)))

theorem gap_eq {W : WindowedWeb V} {b : List V} {k k' : ℕ} {u v : V}
    (hu : EndsAt (W.piece b k) u) (hv : StartsAt (W.piece b k') v) : W.gap b k k' = subpath b u v := by
  unfold WindowedWeb.gap
  rw [show (W.piece b k).getLast? = some u from hu, show (W.piece b k').head? = some v from hv]

theorem gap_infix (W : WindowedWeb V) (b : List V) (k k' : ℕ) : W.gap b k k' <:+: b := by
  unfold WindowedWeb.gap
  split
  · exact subpath_infix b _ _
  · exact List.nil_infix

theorem mem_cluster_verts {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {v : V} : v ∈ (W.cluster s U i).verts ↔
      (∃ a ∈ U i ∪ U (i + 1), v ∈ W.piece a (s i).c.k) ∨
      (∃ q ∈ W.Q (s i).c.k, (∃ a ∈ U i ∪ U (i + 1), Meets q (W.piece a (s i).c.k)) ∧ v ∈ q) := by
  unfold WindowedWeb.cluster
  simp only [linkGraph_verts, mem_linkVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Q, (⟨a, ha, rfl⟩ | ⟨hQ, ⟨p, ⟨a, ha, rfl⟩, hm⟩⟩), hv⟩
    · exact Or.inl ⟨a, ha, hv⟩
    · exact Or.inr ⟨Q, hQ, ⟨a, ha, hm⟩, hv⟩
  · rintro (⟨a, ha, hv⟩ | ⟨q, hq, ⟨a, ha, hm⟩, hv⟩)
    · exact ⟨_, Or.inl ⟨a, ha, rfl⟩, hv⟩
    · exact ⟨q, Or.inr ⟨hq, _, ⟨a, ha, rfl⟩, hm⟩, hv⟩

theorem mem_cluster_arcs {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {e : V × V} : e ∈ (W.cluster s U i).arcs ↔
      (∃ a ∈ U i ∪ U (i + 1), e ∈ (listGraph (W.piece a (s i).c.k)).arcs) ∨
      (∃ q ∈ W.Q (s i).c.k, (∃ a ∈ U i ∪ U (i + 1), Meets q (W.piece a (s i).c.k)) ∧
        e ∈ (listGraph q).arcs) := by
  unfold WindowedWeb.cluster
  simp only [mem_linkGraph_arcs, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Q, (⟨a, ha, rfl⟩ | ⟨hQ, ⟨p, ⟨a, ha, rfl⟩, hm⟩⟩), hv⟩
    · exact Or.inl ⟨a, ha, hv⟩
    · exact Or.inr ⟨Q, hQ, ⟨a, ha, hm⟩, hv⟩
  · rintro (⟨a, ha, hv⟩ | ⟨q, hq, ⟨a, ha, hm⟩, hv⟩)
    · exact ⟨_, Or.inl ⟨a, ha, rfl⟩, hv⟩
    · exact ⟨q, Or.inr ⟨hq, _, ⟨a, ha, rfl⟩, hm⟩, hv⟩

theorem piece_mem_cluster {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {a : List V} (ha : a ∈ U i ∪ U (i + 1)) :
    (listGraph (W.piece a (s i).c.k)).IsSubgraph (W.cluster s U i) :=
  ⟨fun _ hv => mem_cluster_verts.2 (Or.inl ⟨a, ha, List.mem_toFinset.1 hv⟩),
    fun _ he => mem_cluster_arcs.2 (Or.inl ⟨a, ha, he⟩)⟩

theorem crosser_mem_cluster {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {q : List V} (hq : q ∈ W.Q (s i).c.k) {a : List V} (ha : a ∈ U i ∪ U (i + 1))
    (hm : Meets q (W.piece a (s i).c.k)) : (listGraph q).IsSubgraph (W.cluster s U i) :=
  ⟨fun _ hv => mem_cluster_verts.2 (Or.inr ⟨q, hq, ⟨a, ha, hm⟩, List.mem_toFinset.1 hv⟩),
    fun _ he => mem_cluster_arcs.2 (Or.inr ⟨q, hq, ⟨a, ha, hm⟩, he⟩)⟩

theorem mem_clusterA {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {x : V} : x ∈ W.clusterA s U i ↔ ∃ a ∈ U i, StartsAt (W.piece a (s i).c.k) x := by
  unfold WindowedWeb.clusterA
  simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]
  exact Iff.rfl

theorem mem_clusterB {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {x : V} : x ∈ W.clusterB s U i ↔ ∃ b ∈ U (i + 1), EndsAt (W.piece b (s i).c.k) x := by
  unfold WindowedWeb.clusterB
  simp only [Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]
  exact Iff.rfl

theorem mem_gapLinkage {W : WindowedWeb V} {s : ℕ → WebState V} {U : ℕ → Finset (List V)}
    {i : ℕ} {Q : List V} : Q ∈ W.gapLinkage s U i ↔
      ∃ b ∈ U (i + 1), W.gap b (s i).c.k (s (i + 1)).c.k = Q := by
  unfold WindowedWeb.gapLinkage; rw [Finset.mem_image]

theorem mem_part_verts {p : WLData V} {i j : ℕ} {v : V} : v ∈ (p.part i j).verts ↔
    (∃ h ∈ Finset.Icc i j, v ∈ (p.S h).verts) ∨ (∃ h ∈ Finset.Ico i j, ∃ Q ∈ p.P h, v ∈ Q) := by
  unfold WLData.part
  simp only [Paper.Lib.Digraph.union_verts, Paper.Lib.Digraph.biUnion_verts, linkGraph_verts,
    Finset.mem_union, Finset.mem_biUnion, mem_linkVerts]
  constructor
  · rintro (h | ⟨Q, ⟨h, hh, hQ⟩, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h, hh, Q, hQ, hv⟩
  · rintro (h | ⟨h, hh, Q, hQ, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Q, ⟨h, hh, hQ⟩, hv⟩

/-! ### Chains whose sets are listed in their order (for the figures) -/

theorem chain_low_of_list {c : WebChain V} {l : List (List V)} (hY : c.Y = l.toFinset)
    (hnd : l.Nodup) (hpw : l.Pairwise (Sees c.q)) (hirr : ∀ a ∈ l, ¬ Sees c.q a a)
    (hasymm : ∀ a ∈ l, ∀ b ∈ l, Sees c.q a b → ¬ Sees c.q b a) (x : ℕ) :
    c.low x = (l.take x).toFinset := by
  show c.Y.filter (fun a => rk (Sees c.q) c.Y a < x) = _
  rw [hY]
  exact filter_rk_lt_of_list hnd hpw hirr hasymm x

theorem chain_up_of_list {c : WebChain V} {l : List (List V)} (hY : c.Y = l.toFinset)
    (hnd : l.Nodup) (hpw : l.Pairwise (Sees c.q)) (hirr : ∀ a ∈ l, ¬ Sees c.q a a)
    (hasymm : ∀ a ∈ l, ∀ b ∈ l, Sees c.q a b → ¬ Sees c.q b a) (x : ℕ) :
    c.up x = (l.drop x).toFinset := by
  unfold WebChain.up
  rw [chain_low_of_list hY hnd hpw hirr hasymm x, hY, toFinset_sdiff_take hnd]

theorem chain_rank_of_list {c : WebChain V} {l : List (List V)} (hY : c.Y = l.toFinset)
    (hnd : l.Nodup) (hpw : l.Pairwise (Sees c.q)) (hirr : ∀ a ∈ l, ¬ Sees c.q a a)
    (hasymm : ∀ a ∈ l, ∀ b ∈ l, Sees c.q a b → ¬ Sees c.q b a) (i : ℕ) (hi : i < l.length) :
    c.rank l[i] = i := by
  show rk (Sees c.q) c.Y l[i] = i
  rw [hY]
  exact rk_getElem hnd hpw hirr hasymm i hi

/-- The set of the lines `a i` for the indices `i` of a list. -/
theorem toFinset_map_eq_image {a : ℕ → List V} (idx : List ℕ) :
    (idx.map a).toFinset = idx.toFinset.image a := by
  ext x; simp

end Paper.Lib.Chains

namespace Paper.Lib.Chains

open Paper.Defs Paper.Defs.WindowedWeb Paper.Lib

/-! ### Decidability of some notions, for evaluation in the kernel (activated locally) -/

/-- Decidability of `IsWalk` (for evaluation by `decide`). -/
@[instance_reducible] def decIsWalk {V : Type} [DecidableEq V] (D : Digraph V) (Q : List V) : Decidable (IsWalk D Q) := by
  unfold IsWalk; infer_instance

/-- Decidability of `IsPath` (for evaluation by `decide`). -/
@[instance_reducible] def decIsPath {V : Type} [DecidableEq V] (D : Digraph V) (Q : List V) : Decidable (IsPath D Q) :=
  @instDecidableAnd _ _ (decIsWalk D Q) _

/-- `IsLinkage` with the pairwise condition written with bounded quantifiers. -/
theorem isLinkage_iff' {V : Type} [DecidableEq V] (D : Digraph V) (R : Finset (List V)) :
    IsLinkage D R ↔ (∀ Q ∈ R, IsPath D Q) ∧
      ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset := Iff.rfl

/-- Decidability of `IsLinkage` (for evaluation by `decide`). -/
@[instance_reducible] def decIsLinkage {V : Type} [DecidableEq V] (D : Digraph V) (R : Finset (List V)) :
    Decidable (IsLinkage D R) :=
  haveI := decIsPath (V := V) D
  decidable_of_iff _ (isLinkage_iff' D R).symm

/-- Decidability of `IsWindowedWeb` (for evaluation by `decide`). -/
@[instance_reducible] def decIsWindowedWeb {V : Type} [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) :
    Decidable (IsWindowedWeb D W) := by
  haveI := decIsLinkage (V := V) D
  unfold IsWindowedWeb; infer_instance

end Paper.Lib.Chains
