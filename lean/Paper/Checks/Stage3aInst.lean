import Paper.Statements.Stage3a
import Paper.Cited.Stage3
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Instances for the checks of Section 13, first part (`sec:stage3` to `sec:s3-assembly`)

Helpers and explicit instances used by `Paper.Checks.Stage3a` (nothing here is a claim of the paper).

* `Stage3aAux`: decidable sufficient conditions for `MeetsBefore`, `IsLastAlong`, `IsFirstAlong`;
  subgraph intersections with infixes; acyclicity from a potential that increases along every arc;
  ordered routing in digraphs with all arcs from `A` to `B` (`hasIncrLinkageThrough_of_complete`,
  `hasOneShiftRouting_of_complete`); the complete bipartite digraph `bip n`.
* `Stage3aLy`: the *layered instance* on `ℕ × ℕ`. The cluster `S_g` has the vertices `(g, k)`, `k < 2w`,
  with `a_{g,c} = (g, 2c)` and `b_{g,c} = (g, 2c+1)`; its arcs are all `a_{g,c} → b_{g,d}` and the spine
  arcs `(g, k) → (g, k+1)`; the joining linkage `𝓟_g` consists of the arcs `b_{g,c} → a_{g+1,c}`.
  For `w ≥ 1` the clusters `S_a, …, S_b` form a path of well-linked sets of width `w` in their union
  (`isWLPath_ly`). The rows `lrow c a n` (`a_{a,c}, b_{a,c}, a_{a+1,c}, …`) are its references for the
  linkages `𝓛_g = {a_{g,c} b_{g,c}}` (`references_ly`, which evaluates the noncomputable `references`);
  the arcs `a_{g,c} b_{g,d}` are hops (`isHop_ly`), so every auxiliary digraph is complete; the spine of
  a cluster is a clean column for its tracks (`isCleanColumn_ly`); `jlk` gives joint linkages
  (`isJointLinkage_ly`); and the setting of the proof of `lem:s3-assembly` (tracks, clean columns, end
  maps, marks, buffer paths, rows, selection, connections) holds for every `K ≥ 2` (`asSetting`,
  `asBufferOrders`, `asEndMaps`, `asMarks`, `asBufferPaths`, `asRows`, `asSelection`, `asMeetsInOrder`,
  `asConnections`).
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

namespace Stage3aAux

variable {V : Type} [DecidableEq V]

/-- The digraph of an infix of a list `Q`, intersected with the digraph of `Q`, is the digraph of the
infix. -/
theorem inter_listGraph_of_infix {Q' Q : List V} (h : Q' <:+: Q) :
    (listGraph Q').inter (listGraph Q) = listGraph Q' := by
  apply Digraph.ext'
  · show Q'.toFinset ∩ Q.toFinset = Q'.toFinset
    exact Finset.inter_eq_left.2 (fun x hx => List.mem_toFinset.2 (h.subset (List.mem_toFinset.1 hx)))
  · show (listGraph Q').arcs ∩ (listGraph Q).arcs = (listGraph Q').arcs
    exact Finset.inter_eq_left.2 (listGraph_isSubgraph_of_infix h).2

theorem inter_comm' (F₁ F₂ : Digraph V) : F₁.inter F₂ = F₂.inter F₁ :=
  Digraph.ext' (Finset.inter_comm _ _) (Finset.inter_comm _ _)

theorem inter_listGraph_of_infix' {Q' Q : List V} (h : Q' <:+: Q) :
    (listGraph Q).inter (listGraph Q') = listGraph Q' := by
  rw [inter_comm']; exact inter_listGraph_of_infix h

theorem isPathDigraph_listGraph {Q : List V} (h : Q ≠ []) (h' : Q.Nodup) :
    IsPathDigraph (listGraph Q) := ⟨Q, h, h', rfl⟩

theorem isPathDigraph_inter_of_infix {Q' Q : List V} (h : Q' <:+: Q) (hne : Q' ≠ [])
    (hnd : Q'.Nodup) : IsPathDigraph ((listGraph Q').inter (listGraph Q)) := by
  rw [inter_listGraph_of_infix h]; exact isPathDigraph_listGraph hne hnd

theorem isPathDigraph_inter_of_infix' {Q' Q : List V} (h : Q' <:+: Q) (hne : Q' ≠ [])
    (hnd : Q'.Nodup) : IsPathDigraph ((listGraph Q).inter (listGraph Q')) := by
  rw [inter_listGraph_of_infix' h]; exact isPathDigraph_listGraph hne hnd

omit [DecidableEq V] in
/-- A single vertex of `Q`. -/
theorem singleton_infix {x : V} {Q : List V} (h : x ∈ Q) : [x] <:+: Q := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s, t, by simp⟩


theorem precedes_of_idxOf {Q : List V} {u v : V} (hQ : Q.Nodup) (hu : u ∈ Q) (hv : v ∈ Q)
    (h : Q.idxOf u < Q.idxOf v) : Precedes Q u v :=
  (precedes_iff_idxOf hQ).2 ⟨hu, hv, h⟩

/-- A decidable sufficient condition for `MeetsBefore`. -/
theorem meetsBefore_of {Q : List V} {X X' : Digraph V} (hQ : Q.Nodup)
    (h₁ : IsPathDigraph (X.inter (listGraph Q))) (h₂ : IsPathDigraph (X'.inter (listGraph Q)))
    (hd : Disjoint (X.verts ∩ Q.toFinset) (X'.verts ∩ Q.toFinset))
    (h : ∀ u ∈ X.verts, ∀ v ∈ X'.verts, u ∈ Q → v ∈ Q → Q.idxOf u < Q.idxOf v) :
    MeetsBefore Q X X' :=
  ⟨h₁, h₂, hd, fun u hu huQ v hv hvQ => precedes_of_idxOf hQ huQ hvQ (h u hu v hv huQ hvQ)⟩

/-- A decidable sufficient condition for `IsLastAlong`. -/
theorem isLastAlong_of {Q : List V} {X : Finset V} {u : V} (hQ : Q.Nodup) (hu : u ∈ X)
    (huQ : u ∈ Q) (h : ∀ x ∈ X, x ∈ Q → x = u ∨ Q.idxOf x < Q.idxOf u) : IsLastAlong Q X u := by
  refine ⟨hu, huQ, fun x hx hxQ => ?_⟩
  rcases h x hx hxQ with h | h
  · exact Or.inl h
  · exact Or.inr (precedes_of_idxOf hQ hxQ huQ h)

/-- A decidable sufficient condition for `IsFirstAlong`. -/
theorem isFirstAlong_of {Q : List V} {X : Finset V} {v : V} (hQ : Q.Nodup) (hv : v ∈ X)
    (hvQ : v ∈ Q) (h : ∀ x ∈ X, x ∈ Q → x = v ∨ Q.idxOf v < Q.idxOf x) : IsFirstAlong Q X v := by
  refine ⟨hv, hvQ, fun x hx hxQ => ?_⟩
  rcases h x hx hxQ with h | h
  · exact Or.inl h
  · exact Or.inr (precedes_of_idxOf hQ hvQ hxQ h)

omit [DecidableEq V] in
/-- If every arc of `D` increases a potential `φ`, then `D` is acyclic. -/
theorem isAcyclic_of_potential {D : Digraph V} (φ : V → ℕ) (h : ∀ e ∈ D.arcs, φ e.1 < φ e.2) :
    IsAcyclic D := by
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
  have h1 := hpw.1 (φ a) (List.mem_map_of_mem hlast)
  have h2 := h _ hab
  simp only at h2
  omega

/-- If all arcs from `a` to `b` exist, every partial matching is realized by single arcs. -/
theorem isRealizedIn_of_complete {F : Digraph V} {a b : List V} (hab : Disjoint a.toFinset b.toFinset)
    (harcs : ∀ x ∈ a, ∀ y ∈ b, (x, y) ∈ F.arcs) {M : Finset (V × V)}
    (hM : IsPartialMatching a b M) : IsRealizedIn F M := by
  refine ⟨fun e => [e.1, e.2], fun e he => ?_, fun e he e' he' hne => ?_⟩
  · obtain ⟨h1, h2⟩ := hM.1 e he
    exact ⟨isPath_pair.2 (harcs _ h1 _ h2), rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := hM.1 e he
    obtain ⟨h1', h2'⟩ := hM.1 e' he'
    have n1 : e.1 ≠ e'.1 := fun h => hne (hM.2.1 e he e' he' h)
    have n2 : e.2 ≠ e'.2 := fun h => hne (hM.2.2 e he e' he' h)
    have n3 : ∀ x ∈ a, ∀ y ∈ b, x ≠ y := fun x hx y hy hxy =>
      Finset.disjoint_left.1 hab (List.mem_toFinset.2 hx) (hxy ▸ List.mem_toFinset.2 hy)
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact n1 h
    · exact n3 _ h1 _ h2' h
    · exact n3 _ h1' _ h2 h.symm
    · exact n2 h

theorem hasIncrLinkageThrough_of_complete {F : Digraph V} {a b : List V} (h : IsOrderedPair F a b)
    (harcs : ∀ x ∈ a, ∀ y ∈ b, (x, y) ∈ F.arcs) (p : ℕ) : HasIncrLinkageThrough F a b p :=
  ⟨h, fun _ hM _ _ => isRealizedIn_of_complete h.2.2.1 harcs hM⟩

theorem hasOneShiftRouting_of_complete {F : Digraph V} {a b : List V} (h : IsOrderedPair F a b)
    (hl : a.length = b.length) (harcs : ∀ x ∈ a, ∀ y ∈ b, (x, y) ∈ F.arcs) :
    HasOneShiftRouting F a b :=
  ⟨h, hl, fun _ hM _ _ _ => isRealizedIn_of_complete h.2.2.1 harcs hM⟩

/-- The complete bipartite digraph from `{0, …, n-1}` to `{n, …, 2n-1}`. -/
def bip (n : ℕ) : Digraph ℕ where
  verts := Finset.range (2 * n)
  arcs := (Finset.range n ×ˢ Finset.Ico n (2 * n))
  arcs_sub := by
    intro e he
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at he
    simp only [Finset.mem_range]; omega
  loopless := by
    intro e he
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at he
    omega

theorem bip_orderedPair (n : ℕ) :
    IsOrderedPair (bip n) (List.range n) (List.range' n n) := by
  refine ⟨List.nodup_range, List.nodup_range', ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hx hx'
    simp only [List.mem_toFinset, List.mem_range, List.mem_range'_1] at hx hx'; omega
  · intro x hx; simp only [List.mem_toFinset, List.mem_range] at hx
    simp only [bip, Finset.mem_range]; omega
  · intro x hx; simp only [List.mem_toFinset, List.mem_range'_1] at hx
    simp only [bip, Finset.mem_range]; omega

theorem bip_arcs (n : ℕ) : ∀ x ∈ List.range n, ∀ y ∈ List.range' n n, (x, y) ∈ (bip n).arcs := by
  intro x hx y hy
  simp only [List.mem_range, List.mem_range'_1] at hx hy
  simp only [bip, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]; omega

end Stage3aAux

namespace Stage3aLy

open Stage3aAux

section Pairs

variable {V : Type} [DecidableEq V]

/-- The two-vertex paths `[f i, g i]` (`i ∈ s`) form an `X`-`Y`-linkage (as in `Paper.Checks.Instances`). -/
theorem isXYLinkage_pairs' {ι : Type} {D : Digraph V} {X Y : Finset V} (s : Finset ι) (f g : ι → V)
    (hf : Set.InjOn f s) (hg : Set.InjOn g s) (hfg : ∀ i ∈ s, ∀ j ∈ s, f i ≠ g j)
    (harc : ∀ i ∈ s, (f i, g i) ∈ D.arcs) (hX : ∀ i ∈ s, f i ∈ X) (hY : ∀ i ∈ s, g i ∈ Y) :
    IsXYLinkage D X Y (s.image (fun i => [f i, g i])) := by
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_pair.2 (harc i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h' | h'
    · exact hij (hf hi hj h')
    · exact hfg i hi j hj h'
    · exact hfg j hj i hi h'.symm
    · exact hij (hg hi hj h')
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨f i, hX i hi, rfl⟩, ⟨g i, hY i hi, rfl⟩⟩

theorem card_pairs' {ι : Type} (s : Finset ι) (f g : ι → V) (hf : Set.InjOn f s) :
    (s.image (fun i => [f i, g i])).card = s.card :=
  Finset.card_image_of_injOn (fun _ hi _ hj h => hf hi hj (List.cons.inj h).1)

/-- Complete bipartite connections give well-linkedness (as in `Paper.Checks.Instances`). -/
theorem wellLinkedTo_of_forall_arcs' {D : Digraph V} {X Y : Finset V} (hXY : Disjoint X Y)
    (hK : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ D.arcs) : WellLinkedTo D X Y := by
  intro X' hX' Y' hY' hc
  let e := Finset.equivOfCardEq hc
  refine ⟨X'.attach.image (fun x => [x.1, (e x).1]), ?_, ?_⟩
  · refine isXYLinkage_pairs' X'.attach (fun x => x.1) (fun x => (e x).1)
      (fun x _ y _ h => Subtype.ext h) (fun x _ y _ h => e.injective (Subtype.ext h))
      (fun x _ y _ h => Finset.disjoint_left.1 hXY (hX' x.2) (h ▸ hY' (e y).2))
      (fun x _ => hK _ (hX' x.2) _ (hY' (e x).2)) (fun x _ => x.2) (fun x _ => (e x).2)
  · rw [card_pairs' _ _ _ (fun x _ y _ h => Subtype.ext h), Finset.card_attach]

end Pairs

/-! ### The layered instance

Vertices `(g, k)` with `k < 2w`: `a_{g,c} = (g, 2c)` and `b_{g,c} = (g, 2c+1)`. The cluster `S_g` has all
arcs `a_{g,c} → b_{g,d}` and the spine arcs `(g, k) → (g, k+1)`; the joining linkage `𝓟_g` consists of
the arcs `b_{g,c} → a_{g+1,c}`. -/

/-- The cluster `S_g`. -/
def lyS (w g : ℕ) : Digraph (ℕ × ℕ) where
  verts := {g} ×ˢ Finset.range (2 * w)
  arcs := (({g} ×ˢ Finset.range (2 * w)) ×ˢ ({g} ×ˢ Finset.range (2 * w))).filter
    (fun e => (e.1.2 % 2 = 0 ∧ e.2.2 % 2 = 1) ∨ e.2.2 = e.1.2 + 1)
  arcs_sub := fun e he => (Finset.mem_product.1 (Finset.mem_filter.1 he).1)
  loopless := by
    intro e he heq
    have := (Finset.mem_filter.1 he).2
    rw [heq] at this
    omega

theorem mem_lyS_verts {w g : ℕ} {v : ℕ × ℕ} : v ∈ (lyS w g).verts ↔ v.1 = g ∧ v.2 < 2 * w := by
  simp only [lyS, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

theorem mem_lyS_arcs {w g : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} : e ∈ (lyS w g).arcs ↔
    e.1.1 = g ∧ e.1.2 < 2 * w ∧ e.2.1 = g ∧ e.2.2 < 2 * w ∧
      ((e.1.2 % 2 = 0 ∧ e.2.2 % 2 = 1) ∨ e.2.2 = e.1.2 + 1) := by
  simp only [lyS, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
  tauto

/-- `A(S_g)`. -/
def lyA (w g : ℕ) : Finset (ℕ × ℕ) := (Finset.range w).image (fun c => (g, 2 * c))

/-- `B(S_g)`. -/
def lyB (w g : ℕ) : Finset (ℕ × ℕ) := (Finset.range w).image (fun c => (g, 2 * c + 1))

theorem mem_lyA {w g : ℕ} {v : ℕ × ℕ} : v ∈ lyA w g ↔ v.1 = g ∧ v.2 < 2 * w ∧ v.2 % 2 = 0 := by
  obtain ⟨x, y⟩ := v
  simp only [lyA, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2⟩; exact ⟨y / 2, by omega, rfl, by omega⟩

theorem mem_lyB {w g : ℕ} {v : ℕ × ℕ} : v ∈ lyB w g ↔ v.1 = g ∧ v.2 < 2 * w ∧ v.2 % 2 = 1 := by
  obtain ⟨x, y⟩ := v
  simp only [lyB, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨c, hc, rfl, rfl⟩; omega
  · rintro ⟨rfl, h1, h2⟩; exact ⟨y / 2, by omega, rfl, by omega⟩

theorem card_lyA (w g : ℕ) : (lyA w g).card = w := by
  rw [lyA, Finset.card_image_of_injective _ (fun c d h => by simp at h; omega), Finset.card_range]

theorem card_lyB (w g : ℕ) : (lyB w g).card = w := by
  rw [lyB, Finset.card_image_of_injective _ (fun c d h => by simp at h; omega), Finset.card_range]

/-- The joining linkage `𝓟_g`. -/
def lyP (w g : ℕ) : Finset (List (ℕ × ℕ)) :=
  (Finset.range w).image (fun c => [(g, 2 * c + 1), (g + 1, 2 * c)])

/-- The tracks of `S_g`: the arcs `a_{g,c} b_{g,c}` (the chosen linkages `𝓛_g`). -/
def lyL (w g : ℕ) : Finset (List (ℕ × ℕ)) :=
  (Finset.range w).image (fun c => [(g, 2 * c), (g, 2 * c + 1)])

theorem mem_lyP {w g : ℕ} {Q : List (ℕ × ℕ)} :
    Q ∈ lyP w g ↔ ∃ c < w, Q = [(g, 2 * c + 1), (g + 1, 2 * c)] := by
  simp only [lyP, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

theorem mem_lyL {w g : ℕ} {Q : List (ℕ × ℕ)} :
    Q ∈ lyL w g ↔ ∃ c < w, Q = [(g, 2 * c), (g, 2 * c + 1)] := by
  simp only [lyL, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

/-- The data of the layered instance. -/
def lyp (w : ℕ) : WLData (ℕ × ℕ) := ⟨lyS w, lyA w, lyB w, lyP w⟩

theorem mem_part_verts {w a b : ℕ} {v : ℕ × ℕ} :
    v ∈ ((lyp w).part a b).verts ↔ a ≤ v.1 ∧ v.1 ≤ b ∧ v.2 < 2 * w := by
  obtain ⟨x, y⟩ := v
  simp only [WLData.part, Digraph.union, Digraph.biUnion, linkGraph, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro (⟨g, hg, hv⟩ | ⟨Q, ⟨g, hg, hQ⟩, hv⟩)
    · rw [lyp, mem_lyS_verts] at hv; simp only at hv; omega
    · rw [lyp, mem_lyP] at hQ
      obtain ⟨c, hc, rfl⟩ := hQ
      simp only [listGraph, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv
      omega
  · rintro ⟨h1, h2, h3⟩
    exact Or.inl ⟨x, ⟨h1, h2⟩, by rw [lyp, mem_lyS_verts]; exact ⟨rfl, h3⟩⟩

theorem lyS_arc_mem_part {w a b g : ℕ} (hag : a ≤ g) (hgb : g ≤ b) {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ (lyS w g).arcs) : e ∈ ((lyp w).part a b).arcs := by
  simp only [WLData.part, Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_Icc]
  exact Or.inl ⟨g, ⟨hag, hgb⟩, he⟩

theorem join_arc_mem_part {w a b g c : ℕ} (hag : a ≤ g) (hgb : g < b) (hc : c < w) :
    ((g, 2 * c + 1), (g + 1, 2 * c)) ∈ ((lyp w).part a b).arcs := by
  simp only [WLData.part, Digraph.union, linkGraph, Digraph.biUnion, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_Ico]
  refine Or.inr ⟨[(g, 2 * c + 1), (g + 1, 2 * c)], ⟨g, ⟨hag, hgb⟩, mem_lyP.2 ⟨c, hc, rfl⟩⟩, ?_⟩
  rw [mem_listGraph_arcs]
  simp [listArcs]

theorem lyS_isSubgraph_part {w a b g : ℕ} (hag : a ≤ g) (hgb : g ≤ b) :
    (lyS w g).IsSubgraph ((lyp w).part a b) := by
  refine ⟨fun v hv => ?_, fun e he => lyS_arc_mem_part hag hgb he⟩
  rw [mem_lyS_verts] at hv
  rw [mem_part_verts]; omega

theorem part_mono {w a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    ((lyp w).part a b).IsSubgraph ((lyp w).part a' b') := by
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rw [mem_part_verts] at hv ⊢; omega
  · simp only [WLData.part, Digraph.union, linkGraph, Digraph.biUnion, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico] at he ⊢
    rcases he with ⟨g, hg, he⟩ | ⟨Q, ⟨g, hg, hQ⟩, he⟩
    · exact Or.inl ⟨g, by omega, he⟩
    · exact Or.inr ⟨Q, ⟨g, by omega, hQ⟩, he⟩

/-- `𝓛_g` is an `A(S_g)`-`B(S_g)`-linkage of order `w` in `S_g`. -/
theorem lyL_isXYLinkage (w g : ℕ) : IsXYLinkage (lyS w g) (lyA w g) (lyB w g) (lyL w g) :=
  isXYLinkage_pairs' (Finset.range w) (fun c => (g, 2 * c)) (fun c => (g, 2 * c + 1))
    (fun c _ d _ h => by simp at h; omega) (fun c _ d _ h => by simp at h; omega)
    (fun c _ d _ h => by simp at h; omega)
    (fun c hc => by simp only [Finset.mem_range] at hc; rw [mem_lyS_arcs]; simp; omega)
    (fun c hc => by simp only [Finset.mem_range] at hc; rw [mem_lyA]; simp; omega)
    (fun c hc => by simp only [Finset.mem_range] at hc; rw [mem_lyB]; simp; omega)

theorem card_lyL (w g : ℕ) : (lyL w g).card = w := by
  rw [lyL, card_pairs' _ _ _ (fun c _ d _ h => by simp at h; omega), Finset.card_range]

theorem card_lyP (w g : ℕ) : (lyP w g).card = w := by
  rw [lyP, card_pairs' _ _ _ (fun c _ d _ h => by simp at h; omega), Finset.card_range]

/-- For `w ≥ 1` and `a ≤ b`, the clusters `S_a, …, S_b` form a path of well-linked sets of width `w`
in its union `D_{a,b}`. -/
theorem isWLPath_ly {w a b : ℕ} (hw : 1 ≤ w) (hab : a ≤ b) :
    IsWLPath ((lyp w).part a b) (lyp w) w a b := by
  refine ⟨hw, hab, fun i hi hi' => lyS_isSubgraph_part hi hi', ?_, ?_, ?_, ?_⟩
  · intro i j _ _ _ _ hij
    show Disjoint (lyS w i).verts (lyS w j).verts
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [mem_lyS_verts] at hv hv'; omega
  · intro i _ _
    refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, card_lyA w i, card_lyB w i, ?_⟩
    · have hv' : v ∈ lyA w i := hv
      show v ∈ (lyS w i).verts
      rw [mem_lyA] at hv'; rw [mem_lyS_verts]; omega
    · have hv' : v ∈ lyB w i := hv
      show v ∈ (lyS w i).verts
      rw [mem_lyB] at hv'; rw [mem_lyS_verts]; omega
    · show Disjoint (lyA w i) (lyB w i)
      rw [Finset.disjoint_left]; intro v hv hv'
      rw [mem_lyA] at hv; rw [mem_lyB] at hv'; omega
    · show WellLinkedTo (lyS w i) (lyA w i) (lyB w i)
      refine wellLinkedTo_of_forall_arcs' ?_ (fun x hx y hy => ?_)
      · rw [Finset.disjoint_left]; intro v hv hv'
        rw [mem_lyA] at hv; rw [mem_lyB] at hv'; omega
      · rw [mem_lyA] at hx; rw [mem_lyB] at hy; rw [mem_lyS_arcs]
        exact ⟨hx.1, hx.2.1, hy.1, hy.2.1, Or.inl ⟨hx.2.2, hy.2.2⟩⟩
  · intro i j _ _ _ _ hij
    show Disjoint (linkVerts (lyP w i)) (linkVerts (lyP w j))
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [mem_linkVerts] at hv hv'
    obtain ⟨Q, hQ, hvQ⟩ := hv
    obtain ⟨Q', hQ', hvQ'⟩ := hv'
    rw [mem_lyP] at hQ hQ'
    obtain ⟨c, _, rfl⟩ := hQ
    obtain ⟨c', _, rfl⟩ := hQ'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvQ hvQ'
    rcases hvQ with rfl | rfl <;> rcases hvQ' with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  · intro i hi hib
    refine ⟨?_, card_lyP w i, fun Q hQ => ?_⟩
    · refine isXYLinkage_pairs' (Finset.range w) (fun c => (i, 2 * c + 1)) (fun c => (i + 1, 2 * c))
        (fun c _ d _ h => by simp at h; omega) (fun c _ d _ h => by simp at h; omega)
        (fun c _ d _ h => by simp at h)
        (fun c hc => join_arc_mem_part hi hib (Finset.mem_range.1 hc))
        (fun c hc => by simp only [Finset.mem_range] at hc; show _ ∈ lyB w i; rw [mem_lyB]; simp; omega)
        (fun c hc => by
          simp only [Finset.mem_range] at hc; show _ ∈ lyA w (i + 1); rw [mem_lyA]; simp; omega)
    · have hQ' : Q ∈ lyP w i := hQ
      rw [mem_lyP] at hQ'
      clear hQ
      obtain ⟨c, hc, rfl⟩ := hQ'
      refine ⟨by simp [InternallyDisjoint], by simp [InternallyDisjoint], fun h _ _ h1 h2 => ?_⟩
      show Disjoint _ (lyS w h).verts
      rw [Finset.disjoint_left]; intro v hv hv'
      rw [mem_lyS_verts] at hv'
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp at hv' <;> omega

/-! ### Rows (references) and spines -/

/-- The row of index `c` through the clusters `a, …, a+n-1`: `a_{a,c}, b_{a,c}, a_{a+1,c}, …`. -/
def lrow (c : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | a, n + 1 => (a, 2 * c) :: (a, 2 * c + 1) :: lrow c (a + 1) n

theorem mem_lrow {c a n : ℕ} {v : ℕ × ℕ} :
    v ∈ lrow c a n ↔ a ≤ v.1 ∧ v.1 < a + n ∧ (v.2 = 2 * c ∨ v.2 = 2 * c + 1) := by
  induction n generalizing a with
  | zero => simp only [lrow, List.not_mem_nil, false_iff]; omega
  | succ n ih =>
    obtain ⟨x, y⟩ := v
    simp only [lrow, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · intro h; omega
    · intro h; omega

theorem lrow_nodup (c a n : ℕ) : (lrow c a n).Nodup := by
  induction n generalizing a with
  | zero => simp [lrow]
  | succ n ih =>
    simp only [lrow, List.nodup_cons, List.mem_cons, Prod.mk.injEq, mem_lrow]
    refine ⟨by omega, by omega, ih _⟩

theorem lrow_ne_nil {c a n : ℕ} (hn : 1 ≤ n) : lrow c a n ≠ [] := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp [lrow]

theorem lrow_succ' (c a n : ℕ) :
    lrow c a (n + 1) = lrow c a n ++ [(a + n, 2 * c), (a + n, 2 * c + 1)] := by
  induction n generalizing a with
  | zero => simp [lrow]
  | succ n ih =>
    rw [lrow, ih (a + 1), lrow, show a + 1 + n = a + (n + 1) by omega]
    simp only [List.cons_append]

theorem startsAt_lrow (c a n : ℕ) : StartsAt (lrow c a (n + 1)) (a, 2 * c) := by simp [lrow]

theorem endsAt_lrow (c a n : ℕ) : EndsAt (lrow c a (n + 1)) (a + n, 2 * c + 1) := by
  rw [lrow_succ']; simp [EndsAt]

theorem mem_listArcs_lrow {c a n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ listArcs (lrow c a n) ↔
      (e.1.1 = e.2.1 ∧ a ≤ e.1.1 ∧ e.1.1 < a + n ∧ e.1.2 = 2 * c ∧ e.2.2 = 2 * c + 1) ∨
      (e.2.1 = e.1.1 + 1 ∧ a ≤ e.1.1 ∧ e.1.1 + 1 < a + n ∧ e.1.2 = 2 * c + 1 ∧ e.2.2 = 2 * c) := by
  induction n generalizing a with
  | zero =>
    simp only [lrow, listArcs, List.tail_nil, List.zip_nil_right, List.not_mem_nil, false_iff]
    omega
  | succ n ih =>
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    cases n with
    | zero =>
      simp only [lrow, listArcs_cons_cons, listArcs_singleton, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq]
      constructor
      · intro h; omega
      · intro h; omega
    | succ n =>
      have key : listArcs (lrow c a (n + 1 + 1)) = ((a, 2 * c), (a, 2 * c + 1)) ::
          ((a, 2 * c + 1), (a + 1, 2 * c)) :: listArcs (lrow c (a + 1) (n + 1)) := rfl
      rw [key, List.mem_cons, List.mem_cons, ih]
      simp only [Prod.mk.injEq]
      constructor
      · intro h; omega
      · intro h; omega

/-- `(lrow c a n).idxOf v = 2(v.1 - a) + (v.2 - 2c)` for `v` on the row. -/
theorem idxOf_lrow {c a n : ℕ} {v : ℕ × ℕ} (hv : v ∈ lrow c a n) :
    (lrow c a n).idxOf v = 2 * (v.1 - a) + (v.2 - 2 * c) := by
  induction n generalizing a with
  | zero => simp [lrow] at hv
  | succ n ih =>
    obtain ⟨x, y⟩ := v
    rw [mem_lrow] at hv
    simp only at hv
    rw [lrow]
    by_cases h1 : x = a ∧ y = 2 * c
    · obtain ⟨rfl, rfl⟩ := h1; rw [List.idxOf_cons_self]; simp
    · rw [List.idxOf_cons_ne _ (by simp only [ne_eq, Prod.mk.injEq]; omega)]
      by_cases h2 : x = a ∧ y = 2 * c + 1
      · obtain ⟨rfl, rfl⟩ := h2; rw [List.idxOf_cons_self]; simp
      · rw [List.idxOf_cons_ne _ (by simp only [ne_eq, Prod.mk.injEq]; omega)]
        rw [ih (mem_lrow.2 ⟨by simp only; omega, by simp only; omega, hv.2.2⟩)]
        simp only [Nat.succ_eq_add_one]; omega

theorem precedes_lrow {c a n : ℕ} {u v : ℕ × ℕ} (hu : u ∈ lrow c a n) (hv : v ∈ lrow c a n) :
    Precedes (lrow c a n) u v ↔ 2 * (u.1 - a) + (u.2 - 2 * c) < 2 * (v.1 - a) + (v.2 - 2 * c) := by
  rw [precedes_iff_idxOf (lrow_nodup c a n), idxOf_lrow hu, idxOf_lrow hv]
  exact ⟨fun h => h.2.2, fun h => ⟨hu, hv, h⟩⟩

/-- A row through clusters of `[a', b']` is a path of the part `D_{a',b'}`. -/
theorem isPath_lrow {w c a n a' b' : ℕ} (hc : c < w) (hn : 1 ≤ n) (ha : a' ≤ a) (hb : a + n ≤ b' + 1) :
    IsPath ((lyp w).part a' b') (lrow c a n) := by
  refine ⟨isWalk_iff_listArcs.2 ⟨lrow_ne_nil hn, fun v hv => ?_, fun e he => ?_⟩, lrow_nodup c a n⟩
  · rw [mem_lrow] at hv; rw [mem_part_verts]; omega
  · rw [mem_listArcs_lrow] at he
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    simp only at he
    rcases he with ⟨rfl, h1, h2, rfl, rfl⟩ | ⟨rfl, h1, h2, rfl, rfl⟩
    · exact lyS_arc_mem_part (g := x) (by omega) (by omega) (by rw [mem_lyS_arcs]; simp; omega)
    · exact join_arc_mem_part (by omega) (by omega) hc

/-- The spine of the cluster `S_g` from `(g, k)`: `(g, k), (g, k+1), …, (g, k+n-1)`. -/
def spine (g : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | k, n + 1 => (g, k) :: spine g (k + 1) n

theorem mem_spine {g k n : ℕ} {v : ℕ × ℕ} : v ∈ spine g k n ↔ v.1 = g ∧ k ≤ v.2 ∧ v.2 < k + n := by
  induction n generalizing k with
  | zero => simp only [spine, List.not_mem_nil, false_iff]; omega
  | succ n ih =>
    obtain ⟨x, y⟩ := v
    simp only [spine, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · intro h; omega
    · intro h; omega

theorem spine_nodup (g k n : ℕ) : (spine g k n).Nodup := by
  induction n generalizing k with
  | zero => simp [spine]
  | succ n ih =>
    simp only [spine, List.nodup_cons, mem_spine]
    exact ⟨by omega, ih _⟩

theorem mem_listArcs_spine {g k n : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ listArcs (spine g k n) ↔
      e.1.1 = g ∧ e.2.1 = g ∧ k ≤ e.1.2 ∧ e.2.2 = e.1.2 + 1 ∧ e.2.2 < k + n := by
  induction n generalizing k with
  | zero => simp [spine, listArcs]; intros; omega
  | succ n ih =>
    obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := e
    cases n with
    | zero =>
      simp only [spine, listArcs_singleton, List.not_mem_nil, false_iff]; omega
    | succ n =>
      have h1 : spine g k (n + 1 + 1) = (g, k) :: spine g (k + 1) (n + 1) := rfl
      have h2 : spine g (k + 1) (n + 1) = (g, k + 1) :: spine g (k + 2) n := rfl
      have h3 := @ih (k + 1)
      rw [h1, h2, listArcs_cons_cons]
      rw [h2] at h3
      simp only [List.mem_cons, Prod.mk.injEq] at h3 ⊢
      rw [h3]
      constructor
      · intro h; omega
      · intro h; omega

theorem idxOf_spine {g k n : ℕ} {v : ℕ × ℕ} (hv : v ∈ spine g k n) :
    (spine g k n).idxOf v = v.2 - k := by
  induction n generalizing k with
  | zero => simp [spine] at hv
  | succ n ih =>
    obtain ⟨x, y⟩ := v
    rw [mem_spine] at hv
    simp only at hv
    rw [spine]
    by_cases h1 : y = k
    · subst h1; obtain rfl := hv.1; rw [List.idxOf_cons_self]; simp
    · rw [List.idxOf_cons_ne _ (by simp only [ne_eq, Prod.mk.injEq]; omega)]
      rw [ih (mem_spine.2 ⟨hv.1, by omega, by omega⟩)]
      simp only [Nat.succ_eq_add_one]; omega

theorem isPath_spine {w g k n : ℕ} (hn : 1 ≤ n) (hk : k + n ≤ 2 * w) : IsPath (lyS w g) (spine g k n) := by
  refine ⟨isWalk_iff_listArcs.2 ⟨?_, fun v hv => ?_, fun e he => ?_⟩, spine_nodup g k n⟩
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [spine]
  · rw [mem_spine] at hv; rw [mem_lyS_verts]; omega
  · rw [mem_listArcs_spine] at he; rw [mem_lyS_arcs]; omega

theorem pair_infix_spine {g k n j : ℕ} (h1 : k ≤ j) (h2 : j + 2 ≤ k + n) :
    [(g, j), (g, j + 1)] <:+: spine g k n := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases hj : j = k
    · subst hj
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact ⟨[], spine g (j + 2) n, by simp [spine]⟩
    · obtain ⟨s, t, hst⟩ := ih (k := k + 1) (by omega) (by omega)
      exact ⟨(g, k) :: s, t, by rw [spine, ← hst]; simp⟩

/-! ### References of the layered instance -/

theorem refPathFrom_eq {V : Type} [DecidableEq V] {R : Finset (List V)} {x : V} {Q : List V}
    (hQ : Q ∈ R) (hx : StartsAt Q x) (huniq : ∀ Q' ∈ R, StartsAt Q' x → Q' = Q) :
    refPathFrom R x = Q := by
  have h : ∃ Q ∈ R, StartsAt Q x := ⟨Q, hQ, hx⟩
  unfold refPathFrom
  split
  · rename_i h'
    exact huniq _ (Classical.choose_spec h').1 (Classical.choose_spec h').2
  · contradiction

theorem refPathFrom_lyP {w g c : ℕ} (hc : c < w) :
    refPathFrom (lyP w g) (g, 2 * c + 1) = [(g, 2 * c + 1), (g + 1, 2 * c)] := by
  refine refPathFrom_eq (mem_lyP.2 ⟨c, hc, rfl⟩) rfl (fun Q' hQ' hst => ?_)
  obtain ⟨c', _, rfl⟩ := mem_lyP.1 hQ'
  simp only [startsAt_cons, Prod.mk.injEq] at hst
  obtain rfl : c' = c := by omega
  rfl

theorem refPathFrom_lyL {w g c : ℕ} (hc : c < w) :
    refPathFrom (lyL w g) (g, 2 * c) = [(g, 2 * c), (g, 2 * c + 1)] := by
  refine refPathFrom_eq (mem_lyL.2 ⟨c, hc, rfl⟩) rfl (fun Q' hQ' hst => ?_)
  obtain ⟨c', _, rfl⟩ := mem_lyL.1 hQ'
  simp only [startsAt_cons, Prod.mk.injEq] at hst
  obtain rfl : c' = c := by omega
  rfl

theorem refUpTo_ly {w c a : ℕ} (hc : c < w) (n : ℕ) :
    refUpTo (lyp w) (lyL w) a [(a, 2 * c), (a, 2 * c + 1)] n = lrow c a (n + 1) := by
  induction n with
  | zero => simp [refUpTo, lrow]
  | succ n ih =>
    rw [refUpTo, ih]
    have hl : (lrow c a (n + 1)).getLast? = some (a + n, 2 * c + 1) := endsAt_lrow c a n
    have hP : (lyp w).P (a + n) = lyP w (a + n) := rfl
    unfold refStep
    rw [hl]
    simp only
    rw [hP, refPathFrom_lyP hc]
    simp only [List.getLast?_cons_cons, List.getLast?_singleton]
    rw [refPathFrom_lyL (g := a + n + 1) hc, lrow_succ' c a (n + 1)]
    simp [concat]
    omega

/-- The references of the layered instance with clusters `S_1, …, S_m` are the rows. -/
theorem references_ly {w m : ℕ} (hm : 1 ≤ m) :
    references (lyp w) (lyL w) 1 m = (Finset.range w).image (fun c => lrow c 1 m) := by
  rw [references, lyL, Finset.image_image]
  refine Finset.image_congr (fun c hc => ?_)
  simp only [Function.comp]
  rw [refUpTo_ly (Finset.mem_range.1 hc)]
  congr 1; omega

theorem mem_references_ly {w m : ℕ} (hm : 1 ≤ m) {R : List (ℕ × ℕ)} :
    R ∈ references (lyp w) (lyL w) 1 m ↔ ∃ c < w, R = lrow c 1 m := by
  rw [references_ly hm]
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩

theorem lrow_inj {c c' a n : ℕ} (hn : 1 ≤ n) (h : lrow c a n = lrow c' a n) : c = c' := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := congrArg List.head? h
  simp [lrow] at this
  omega

theorem card_references_ly {w m : ℕ} (hm : 1 ≤ m) : (references (lyp w) (lyL w) 1 m).card = w := by
  rw [references_ly hm, Finset.card_image_of_injective _ (fun c c' h => lrow_inj hm h),
    Finset.card_range]

theorem temporalSetting_ly {w m : ℕ} (hw : 1 ≤ w) (hm : 1 ≤ m) :
    TemporalSetting ((lyp w).part 1 m) (lyp w) w m (lyL w) :=
  ⟨hm, isWLPath_ly hw hm, fun i _ => ⟨lyL_isXYLinkage w i, card_lyL w i⟩⟩

/-- The arc `a_{g,c} b_{g,d}` is a hop from the row `c` to the row `d` in `S_g`. -/
theorem isHop_ly {w m g c d : ℕ} (hm : 1 ≤ m) (hg1 : 1 ≤ g) (hgm : g ≤ m) (hc : c < w) (hd : d < w)
    (hcd : c ≠ d) :
    IsHop (lyS w g) (references (lyp w) (lyL w) 1 m) (lrow c 1 m) (lrow d 1 m)
      [(g, 2 * c), (g, 2 * d + 1)] := by
  refine ⟨(mem_references_ly hm).2 ⟨c, hc, rfl⟩, (mem_references_ly hm).2 ⟨d, hd, rfl⟩,
    fun h => hcd (lrow_inj hm h), isPath_pair.2 ?_, ⟨(g, 2 * c), ?_, rfl⟩, ⟨(g, 2 * d + 1), ?_, rfl⟩,
    fun _ _ => by simp [InternallyDisjoint]⟩
  · rw [mem_lyS_arcs]; simp; omega
  · rw [mem_lrow]; simp; omega
  · rw [mem_lrow]; simp; omega

theorem auxArc_ly {w m g c d : ℕ} (hm : 1 ≤ m) (hg1 : 1 ≤ g) (hgm : g ≤ m) (hc : c < w) (hd : d < w)
    (hcd : c ≠ d) :
    (lrow c 1 m, lrow d 1 m) ∈ (auxDigraph (lyS w g) (references (lyp w) (lyL w) 1 m)).arcs := by
  simp only [auxDigraph, Finset.mem_filter, Finset.mem_product]
  exact ⟨⟨(mem_references_ly hm).2 ⟨c, hc, rfl⟩, (mem_references_ly hm).2 ⟨d, hd, rfl⟩⟩,
    _, isHop_ly hm hg1 hgm hc hd hcd⟩

/-- The walk `X_g = R^{f(g)}` (rows of the layered instance) with the hops
`J_g = a_{g,f(g)} b_{g,f(g+1)}` at its moves. -/
def lyWalk (m : ℕ) (f : ℕ → ℕ) : ℕ → List (ℕ × ℕ) := fun g => lrow (f g) 1 m

/-- The hops of `lyWalk`. -/
def lyHops (f : ℕ → ℕ) : ℕ → List (ℕ × ℕ) := fun g => [(g, 2 * f g), (g, 2 * f (g + 1) + 1)]

theorem lyWalk_temporal {w m i j : ℕ} (f : ℕ → ℕ) (hf : ∀ g, f g < w) (hm : 1 ≤ m) (hi : 1 ≤ i)
    (hj : j ≤ m) :
    IsTemporalWalk (lyp w) (references (lyp w) (lyL w) 1 m) i j (lyWalk m f) ∧
    IsHopChoice (lyp w) (references (lyp w) (lyL w) 1 m) i j (lyWalk m f) (lyHops f) := by
  refine ⟨⟨fun g _ => (mem_references_ly hm).2 ⟨f g, hf g, rfl⟩, fun g hg => ?_⟩, fun g hg hne => ?_⟩
  · by_cases h : f (g + 1) = f g
    · exact Or.inl (by simp only [lyWalk, h])
    · simp only [Finset.mem_Icc] at hg
      exact Or.inr (auxArc_ly hm (by omega) (by omega) (hf g) (hf (g + 1)) (Ne.symm h))
  · simp only [Finset.mem_Icc] at hg
    have h : f g ≠ f (g + 1) := fun h => hne (by simp only [lyWalk, h])
    exact isHop_ly hm (by omega) (by omega) (hf g) (hf (g + 1)) h

theorem liftSetting_ly {w m i j : ℕ} (f : ℕ → ℕ) (hf : ∀ g, f g < w) (hw : 1 ≤ w) (hi : 1 ≤ i)
    (hij : i ≤ j) (hj : j ≤ m) :
    LiftSetting ((lyp w).part 1 m) (lyp w) w m (lyL w) i j (lyWalk m f) (lyHops f) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨h1, h2⟩ := lyWalk_temporal f hf hm hi hj
  exact ⟨temporalSetting_ly hw hm, hi, hij, hj, h1, h2⟩

/-! ### Joint linkages of the layered instance -/

/-- The joint linkage from `b_{g,c}` to `a_{g+2,c}` through the joint `S_{g+1}`, for `c ∈ s`. -/
def jlk (g : ℕ) (s : Finset ℕ) : Finset (List (ℕ × ℕ)) :=
  s.image (fun c => [(g, 2 * c + 1), (g + 1, 2 * c), (g + 1, 2 * c + 1), (g + 2, 2 * c)])

theorem isJointLinkage_ly {w ν g : ℕ} {α β : ℕ → ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range w)
    (hβ : β ν = g) (hα : α (ν + 1) = g + 2) :
    IsJointLinkage (lyp w) α β ν (s.image (fun c => (g, 2 * c + 1))) (s.image (fun c => (g + 2, 2 * c)))
      (jlk g s) := by
  have hinj1 : Function.Injective (fun c : ℕ => (g, 2 * c + 1)) := fun c d h => by simp at h; omega
  have hinj2 : Function.Injective (fun c : ℕ => (g + 2, 2 * c)) := fun c d h => by simp at h; omega
  have hcard : (jlk g s).card = s.card :=
    Finset.card_image_of_injective _ (fun c d h => by simp at h; omega)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩,
    ?_, fun Q hQ => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_range.1 (hs hc)
    show _ ∈ lyB w (β ν); rw [mem_lyB, hβ]; simp; omega
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
    have := Finset.mem_range.1 (hs hc)
    show _ ∈ lyA w (α (ν + 1)); rw [mem_lyA, hα]; simp; omega
  · rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    have := Finset.mem_range.1 (hs hc)
    rw [hβ, hα]
    refine ⟨isWalk_iff_listArcs.2 ⟨by simp, fun v hv => ?_, fun e he => ?_⟩, ?_⟩
    · rw [mem_part_verts]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp <;> omega
    · simp only [listArcs_cons_cons, listArcs_singleton, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl | rfl
      · exact join_arc_mem_part (by omega) (by omega) this
      · exact lyS_arc_mem_part (g := g + 1) (by omega) (by omega) (by rw [mem_lyS_arcs]; simp; omega)
      · exact join_arc_mem_part (g := g + 1) (by omega) (by omega) this
    · simp
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hcd : c ≠ d := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl | rfl | rfl <;> simp only [Prod.mk.injEq] at hx' <;> omega
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨⟨_, Finset.mem_image_of_mem _ hc, rfl⟩, ⟨_, Finset.mem_image_of_mem _ hc, by simp [EndsAt]⟩⟩
  · rw [hcard, Finset.card_image_of_injective _ hinj1]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨fun v hv hvD => ?_, fun v hv hvD => ?_⟩
    · rw [mem_part_verts, hβ] at hvD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp at hvD ⊢
    · rw [mem_part_verts, hα] at hvD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> simp [EndsAt] at hvD ⊢

/-! ### The setting of `lem:s3-assembly` in the layered instance

With `w = w_K` and `q = q_K`: clusters `S_0, …, S_{2q}`; the tracks of `C_i = S_{2i-1}` are the arcs
`a_c b_c`, its clean column is the spine; the marks of `C_i` are the first `K` tracks; the rows are the
rows `0, …, K-1` of the instance; the buffer paths are the arcs `a_{z-1} b_{z-1}`. -/

theorem le_assemblyW {K : ℕ} (hK : 2 ≤ K) : K ≤ assemblyW K := by
  have h1 : K ≤ K ^ 2 - 1 := by
    have : K + 1 ≤ K ^ 2 := by nlinarith
    omega
  have h2 : K ^ 2 - 1 ≤ (K ^ 2 - 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold assemblyW
  omega

/-- The clean column of the active cluster `C_i`: its spine. -/
def asT (w : ℕ) : ℕ → List (ℕ × ℕ) := fun i => spine (2 * i - 1) 0 (2 * w)

/-- The tracks of the active cluster `C_i`. -/
def asLk (w : ℕ) : ℕ → Finset (List (ℕ × ℕ)) := fun i => lyL w (2 * i - 1)

/-- `e⁻`: the start of the incoming joining path. -/
def asEm : ℕ → List (ℕ × ℕ) → ℕ × ℕ := fun _ ρ => ((ρ.headD (0, 0)).1 - 1, (ρ.headD (0, 0)).2 + 1)

/-- `e⁺`: the end of the outgoing joining path. -/
def asEp : ℕ → List (ℕ × ℕ) → ℕ × ℕ :=
  fun _ ρ => ((ρ.getLastD (0, 0)).1 + 1, (ρ.getLastD (0, 0)).2 - 1)

/-- The marks `μ^i_z`: the track `z - 1` of `C_i`. -/
def asMu : ℕ → ℕ → List (ℕ × ℕ) := fun i z => [(2 * i - 1, 2 * z - 2), (2 * i - 1, 2 * z - 1)]

/-- The buffer paths: the track `z - 1` of `R_i`. -/
def asBp : ℕ → ℕ → List (ℕ × ℕ) := fun i z => [(2 * i, 2 * z - 2), (2 * i, 2 * z - 1)]

/-- The rows: the rows `z - 1` of the instance through `S_0, …, S_{2q}`. -/
def asU (q : ℕ) : ℕ → List (ℕ × ℕ) := fun z => lrow (z - 1) 0 (2 * q + 1)

/-- The selection `i(y, x) = (y - 1)(K - 1) + x`. -/
def asSel (K : ℕ) : ℕ → ℕ → ℕ := fun y x => (y - 1) * (K - 1) + x

/-- The connections `J_{y,x}`: the arc of the spine of `C_{i(y,x)}` from mark `x` to mark `x + 1`. -/
def asJ (w K : ℕ) : ℕ → ℕ → List (ℕ × ℕ) := fun y x =>
  subpath (asT w (asSel K y x)) (2 * asSel K y x - 1, 2 * x - 1) (2 * asSel K y x - 1, 2 * x)

/-- The orders of the interfaces of the buffer `R_i = S_{2i}`. -/
def asAA (w : ℕ) : ℕ → List (ℕ × ℕ) := fun i => (List.range w).map (fun c => (2 * i, 2 * c))
/-- See `asAA`. -/
def asBB (w : ℕ) : ℕ → List (ℕ × ℕ) := fun i => (List.range w).map (fun c => (2 * i, 2 * c + 1))

theorem isCleanColumn_ly {w g : ℕ} (hw : 1 ≤ w) : IsCleanColumn (lyS w g) (lyL w g) (spine g 0 (2 * w)) := by
  refine ⟨(lyL_isXYLinkage w g).1, ⟨[(g, 0), (g, 1)], mem_lyL.2 ⟨0, hw, by simp⟩⟩,
    isPath_spine (by omega) (by omega), fun U hU => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_lyL.1 hU
  exact isPathDigraph_inter_of_infix (pair_infix_spine (by omega) (by omega)) (by simp) (by simp)

theorem asSetting {K : ℕ} (hK : 2 ≤ K) :
    AssemblySetting ((lyp (assemblyW K)).part 0 (2 * assemblyQ K)) (lyp (assemblyW K)) K
      (asLk (assemblyW K)) (asT (assemblyW K)) := by
  have hw : 1 ≤ assemblyW K := by unfold assemblyW; omega
  exact ⟨hK, isWLPath_ly hw (by omega), fun i _ =>
    ⟨lyL_isXYLinkage _ _, card_lyL _ _, isCleanColumn_ly hw⟩⟩

theorem isOrderOf_asAA (w i : ℕ) : IsOrderOf (asAA w i) (lyA w (2 * i)) := by
  refine ⟨List.Nodup.map (fun c d h => by simp at h; omega) List.nodup_range, ?_⟩
  ext v; rw [List.mem_toFinset, mem_lyA]
  simp only [asAA, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨v.2 / 2, by omega, by ext <;> simp <;> omega⟩

theorem isOrderOf_asBB (w i : ℕ) : IsOrderOf (asBB w i) (lyB w (2 * i)) := by
  refine ⟨List.Nodup.map (fun c d h => by simp at h; omega) List.nodup_range, ?_⟩
  ext v; rw [List.mem_toFinset, mem_lyB]
  simp only [asBB, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨c, hc, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨v.2 / 2, by omega, by ext <;> simp <;> omega⟩

theorem asBufferOrders (w K : ℕ) : BufferOrders (lyp w) K (asAA w) (asBB w) := by
  intro i _
  refine ⟨isOrderOf_asAA w i, isOrderOf_asBB w i, hasIncrLinkageThrough_of_complete
    ⟨(isOrderOf_asAA w i).1, (isOrderOf_asBB w i).1, ?_, ?_, ?_⟩ (fun x hx y hy => ?_) K⟩
  · rw [(isOrderOf_asAA w i).2, (isOrderOf_asBB w i).2, Finset.disjoint_left]
    intro v hv hv'; rw [mem_lyA] at hv; rw [mem_lyB] at hv'; omega
  · rw [(isOrderOf_asAA w i).2]; intro v hv; rw [mem_lyA] at hv
    show v ∈ (lyS w (2 * i)).verts; rw [mem_lyS_verts]; omega
  · rw [(isOrderOf_asBB w i).2]; intro v hv; rw [mem_lyB] at hv
    show v ∈ (lyS w (2 * i)).verts; rw [mem_lyS_verts]; omega
  · rw [← List.mem_toFinset, (isOrderOf_asAA w i).2, mem_lyA] at hx
    rw [← List.mem_toFinset, (isOrderOf_asBB w i).2, mem_lyB] at hy
    show (x, y) ∈ (lyS w (2 * i)).arcs
    rw [mem_lyS_arcs]; dsimp only; omega

theorem asEndMaps {w i : ℕ} (hi : 1 ≤ i) : IsEndMaps (lyp w) i (asLk w i) (asEm i) (asEp i) := by
  intro ρ hρ
  obtain ⟨c, hc, rfl⟩ := mem_lyL.1 hρ
  refine ⟨⟨[(2 * i - 2, 2 * c + 1), (2 * i - 2 + 1, 2 * c)], mem_lyP.2 ⟨c, hc, rfl⟩, ?_, ?_⟩,
    ⟨[(2 * i - 1, 2 * c + 1), (2 * i - 1 + 1, 2 * c)], mem_lyP.2 ⟨c, hc, rfl⟩, ?_, ?_⟩⟩
  · simp [asEm]; omega
  · exact ⟨(2 * i - 1, 2 * c), rfl, by simp [EndsAt]; omega⟩
  · simp [asEp, EndsAt]
  · exact ⟨(2 * i - 1, 2 * c + 1), by simp [EndsAt], rfl⟩

theorem asMarks {K : ℕ} (hK : 2 ≤ K) : AssemblyMarks K (asLk (assemblyW K)) asMu := by
  have hKw := le_assemblyW hK
  intro i _
  refine ⟨fun z hz => ?_, fun z hz z' hz' h => ?_⟩
  · simp only [Finset.mem_Icc] at hz
    exact mem_lyL.2 ⟨z - 1, by omega, by simp [asMu]; omega⟩
  · simp only [Finset.coe_Icc, Set.mem_Icc] at hz hz'
    have := congrArg (fun l => (l.headD (0, 0)).2) h
    simp [asMu] at this
    omega

theorem one_le_assemblyQ {K : ℕ} (hK : 2 ≤ K) : 1 ≤ assemblyQ K := by
  unfold assemblyQ
  have : 1 ≤ K - 1 := by omega
  nlinarith

theorem asBufferPaths {K : ℕ} (hK : 2 ≤ K) :
    AssemblyBufferPaths (lyp (assemblyW K)) K asEm asEp asMu asBp := by
  have hKw := le_assemblyW hK
  have hq := one_le_assemblyQ hK
  refine ⟨fun i _ z hz => ?_, fun i _ z hz z' hz' hne => ?_, fun z hz => ?_, fun i hi z hz => ?_,
    fun z hz => ?_⟩ <;> simp only [Finset.mem_Icc] at hz
  · exact isPath_pair.2 (by show _ ∈ (lyS _ _).arcs; rw [mem_lyS_arcs]; dsimp only; omega)
  · simp only [Finset.mem_Icc] at hz'
    rw [Finset.disjoint_left]; intro v hv hv'
    simp [asBp] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h <;> simp at h <;> omega
  · refine ⟨⟨(0, 2 * z - 2), ?_, rfl⟩, ?_⟩
    · show _ ∈ lyA _ 0; rw [mem_lyA]; simp; omega
    · simp [asBp, asEm, asMu, EndsAt]; omega
  · simp only [Finset.mem_Icc] at hi
    refine ⟨?_, ?_⟩
    · simp [asBp, asEp, asMu]; omega
    · simp [asBp, asEm, asMu, EndsAt]; omega
  · refine ⟨?_, ⟨(2 * assemblyQ K, 2 * z - 1), ?_, by simp [asBp, EndsAt]⟩⟩
    · simp [asBp, asEp, asMu]; omega
    · show _ ∈ lyB _ _; rw [mem_lyB]; simp; omega

theorem asSelection {K : ℕ} (hK : 2 ≤ K) : AssemblySelection K (asSel K) := by
  have hq : assemblyQ K = 2 * K * (K - 1) := rfl
  refine ⟨fun y hy x hx => ?_, fun y hy x hx y' hy' x' hx' h => ?_⟩
  · simp only [Finset.mem_Icc] at hy hx ⊢
    have h1 : (y - 1) * (K - 1) ≤ (K - 1) * (K - 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (K - 1) * (K - 1) + (K - 1) ≤ 2 * K * (K - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    simp only [asSel]; omega
  · simp only [Finset.mem_Icc] at hy hx hy' hx'
    simp only [asSel]
    rcases h with h | ⟨rfl, h⟩
    · have h1 : y * (K - 1) ≤ (y' - 1) * (K - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 : (y - 1) * (K - 1) + (K - 1) = y * (K - 1) := by
        obtain ⟨_, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    · omega

theorem asMeetsInOrder {w K g : ℕ} (hKw : K ≤ w) :
    MeetsInOrder (spine g 0 (2 * w))
      (fun z => listGraph [(g, 2 * z - 2), (g, 2 * z - 1)]) K := by
  intro z z' h1 h2 h3
  have hp : ∀ z, 1 ≤ z → z ≤ K →
      IsPathDigraph ((listGraph [(g, 2 * z - 2), (g, 2 * z - 1)]).inter (listGraph (spine g 0 (2 * w)))) := by
    intro z hz1 hz2
    have := pair_infix_spine (g := g) (k := 0) (n := 2 * w) (j := 2 * z - 2) (by omega) (by omega)
    rw [show 2 * z - 2 + 1 = 2 * z - 1 by omega] at this
    exact isPathDigraph_inter_of_infix this (by simp) (by simp; omega)
  refine ⟨hp z h1 (by omega), hp z' (by omega) h3, ?_, fun u hu huT v hv hvT => ?_⟩
  · rw [Finset.disjoint_left]; intro v hv hv'
    simp only [Finset.mem_inter, mem_listGraph_verts, List.mem_cons, List.not_mem_nil, or_false] at hv hv'
    obtain ⟨hv1, -⟩ := hv; obtain ⟨hv2, -⟩ := hv'
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h <;> simp at h <;> omega
  · rw [precedes_iff_idxOf (spine_nodup g 0 _), idxOf_spine huT, idxOf_spine hvT]
    refine ⟨huT, hvT, ?_⟩
    simp only [mem_listGraph_verts, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp <;> omega

theorem asConnections {K : ℕ} (hK : 2 ≤ K) :
    AssemblyConnections (asT (assemblyW K)) asMu (asSel K) (asJ (assemblyW K) K) K := by
  have hKw := le_assemblyW hK
  intro y hy x hx
  simp only [Finset.mem_Icc] at hy hx
  set g := 2 * asSel K y x - 1
  have hT : asT (assemblyW K) (asSel K y x) = spine g 0 (2 * assemblyW K) := rfl
  have hu : (g, 2 * x - 1) ∈ spine g 0 (2 * assemblyW K) := by rw [mem_spine]; simp; omega
  have hv : (g, 2 * x) ∈ spine g 0 (2 * assemblyW K) := by rw [mem_spine]; simp; omega
  refine ⟨(g, 2 * x - 1), (g, 2 * x), ?_, ?_, rfl⟩
  · rw [hT]
    refine isLastAlong_of (spine_nodup _ _ _) (by simp [asMu, g]) hu (fun x' hx' hx'T => ?_)
    simp only [asMu, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · right; rw [idxOf_spine hx'T, idxOf_spine hu]; simp; omega
    · left; rfl
  · rw [hT]
    refine isFirstAlong_of (spine_nodup _ _ _) (by simp [asMu, g]; omega) hv (fun x' hx' hx'T => ?_)
    simp only [asMu, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl
    · left; ext <;> simp [g]; omega
    · right; rw [idxOf_spine hx'T, idxOf_spine hv]; simp; omega

theorem mem_subpath_spine {g n a b : ℕ} (ha : a ≤ b) (hb : b < n) {y : ℕ × ℕ} :
    y ∈ subpath (spine g 0 n) (g, a) (g, b) ↔ y.1 = g ∧ a ≤ y.2 ∧ y.2 ≤ b := by
  have hu : (g, a) ∈ spine g 0 n := by rw [mem_spine]; simp; omega
  have hv : (g, b) ∈ spine g 0 n := by rw [mem_spine]; simp; omega
  rw [mem_subpath_iff (spine_nodup g 0 n)]
  constructor
  · rintro ⟨hy, h1, h2⟩
    rw [idxOf_spine hy, idxOf_spine hu] at h1
    rw [idxOf_spine hy, idxOf_spine hv] at h2
    rw [mem_spine] at hy
    simp only at h1 h2; omega
  · rintro ⟨h1, h2, h3⟩
    have hy : y ∈ spine g 0 n := by rw [mem_spine]; omega
    refine ⟨hy, ?_, ?_⟩
    · rw [idxOf_spine hy, idxOf_spine hu]; simp only; omega
    · rw [idxOf_spine hy, idxOf_spine hv]; simp only; omega

theorem asRows {K : ℕ} (hK : 2 ≤ K) :
    AssemblyRows (lyp (assemblyW K)) K (asT (assemblyW K)) asMu (asU (assemblyQ K)) := by
  have hKw := le_assemblyW hK
  refine ⟨fun z hz => ?_, fun z hz z' hz' hne => ?_, fun i hi z hz => ?_,
    fun z hz g g' hgg' hg' u hu hug v hv hvg' => ?_, fun i hi _ x hx u v hu hv => ?_⟩
  · -- the rows are paths from `A(S_0)` to `B(S_{2q})`
    simp only [Finset.mem_Icc] at hz
    refine ⟨isPath_lrow (by omega) (by omega) le_rfl (by omega), ⟨(0, 2 * (z - 1)), ?_, startsAt_lrow _ _ _⟩,
      ⟨(2 * assemblyQ K, 2 * (z - 1) + 1), ?_, ?_⟩⟩
    · show _ ∈ lyA _ 0; rw [mem_lyA]; dsimp only; omega
    · show _ ∈ lyB _ _; rw [mem_lyB]; dsimp only; omega
    · have := endsAt_lrow (z - 1) 0 (2 * assemblyQ K)
      rwa [Nat.zero_add] at this
  · -- the rows are disjoint
    simp only [Finset.mem_Icc] at hz hz'
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [List.mem_toFinset, asU, mem_lrow] at hv hv'
    omega
  · -- `U_z ∩ C_i = μ^i_z`
    simp only [Finset.mem_Icc] at hi hz
    have hq : i ≤ assemblyQ K := hi.2
    refine Digraph.ext' ?_ ?_
    · show (listGraph _).verts ∩ (lyS _ _).verts = (listGraph _).verts
      ext ⟨a, b⟩
      simp only [Finset.mem_inter, mem_listGraph_verts, asU, mem_lrow, mem_lyS_verts, asMu,
        List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      constructor
      · intro h; omega
      · intro h; omega
    · show (listGraph _).arcs ∩ (lyS _ _).arcs = (listGraph _).arcs
      ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩
      simp only [Finset.mem_inter, mem_listGraph_arcs, asU, mem_listArcs_lrow, mem_lyS_arcs, asMu,
        listArcs_cons_cons, listArcs_singleton, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, ne_eq]
      constructor
      · intro h; omega
      · intro h; omega
  · -- rows traverse the clusters in order, with segments in the parts between them
    simp only [Finset.mem_Icc] at hz
    simp only [asU] at hu hv ⊢
    have hnd := lrow_nodup (z - 1) 0 (2 * assemblyQ K + 1)
    have hug' : u ∈ (lyS (assemblyW K) g).verts := hug
    have hvg'' : v ∈ (lyS (assemblyW K) g').verts := hvg'
    rw [mem_lyS_verts] at hug' hvg''
    have hu' := mem_lrow.1 hu
    have hv' := mem_lrow.1 hv
    refine ⟨(precedes_lrow hu hv).2 (by omega), fun x hx => ?_, fun e he => ?_⟩
    · rw [mem_listGraph_verts, mem_subpath_iff hnd] at hx
      obtain ⟨hx, h1, h2⟩ := hx
      rw [idxOf_lrow hx, idxOf_lrow hu] at h1
      rw [idxOf_lrow hx, idxOf_lrow hv] at h2
      have hx' := mem_lrow.1 hx
      rw [mem_part_verts]; omega
    · rw [mem_listGraph_arcs] at he
      have he1 : e ∈ listArcs (lrow (z - 1) 0 (2 * assemblyQ K + 1)) :=
        listArcs_subset_of_infix (subpath_infix _ _ _) he.1
      have hm1 := (mem_subpath_iff hnd).1 (fst_mem_of_mem_listArcs he.1)
      have hm2 := (mem_subpath_iff hnd).1 (snd_mem_of_mem_listArcs he.1)
      rw [idxOf_lrow hm1.1, idxOf_lrow hu] at hm1
      rw [idxOf_lrow hm2.1, idxOf_lrow hv] at hm2
      have hx1 := mem_lrow.1 hm1.1
      have hx2 := mem_lrow.1 hm2.1
      rw [mem_listArcs_lrow] at he1
      obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := e
      simp only at he1 hm1 hm2 hx1 hx2
      rcases he1 with ⟨rfl, h1, h2, rfl, rfl⟩ | ⟨rfl, h1, h2, rfl, rfl⟩
      · exact lyS_arc_mem_part (g := a) (by omega) (by omega) (by rw [mem_lyS_arcs]; dsimp only; omega)
      · exact join_arc_mem_part (by omega) (by omega) (by omega)
  · -- the connections meet the rows as stated
    simp only [Finset.mem_Icc] at hi hx
    set g := 2 * i - 1
    have hT : asT (assemblyW K) i = spine g 0 (2 * assemblyW K) := rfl
    rw [hT] at hu hv ⊢
    obtain ⟨hu1, huT, hu3⟩ := hu
    obtain ⟨hv1, hvT, hv3⟩ := hv
    have hu' : u = (g, 2 * x - 1) := by
      simp only [asMu, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hu1
      rcases hu1 with rfl | rfl
      · exfalso
        have hy : (g, 2 * x - 1) ∈ spine g 0 (2 * assemblyW K) := by rw [mem_spine]; simp; omega
        rcases hu3 (g, 2 * x - 1) (by simp [asMu, g]) hy with h | h
        · simp at h; omega
        · rw [precedes_iff_idxOf (spine_nodup _ _ _), idxOf_spine hy, idxOf_spine huT] at h
          simp at h; omega
      · rfl
    have hv' : v = (g, 2 * x) := by
      simp only [asMu, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl
      · ext <;> simp [g]; omega
      · exfalso
        have hy : (g, 2 * x) ∈ spine g 0 (2 * assemblyW K) := by rw [mem_spine]; simp; omega
        rcases hv3 (g, 2 * x) (by simp [asMu, g]; omega) hy with h | h
        · simp at h; omega
        · rw [precedes_iff_idxOf (spine_nodup _ _ _), idxOf_spine hvT, idxOf_spine hy] at h
          simp at h; omega
    subst hu' hv'
    have hq : i ≤ assemblyQ K := hi.2
    have key := fun y => mem_subpath_spine (g := g) (n := 2 * assemblyW K) (a := 2 * x - 1) (b := 2 * x)
      (by omega) (by omega) (y := y)
    refine ⟨?_, ?_, fun z hz hzx hzx1 => ?_⟩
    · ext ⟨a, b⟩
      simp only [Finset.mem_inter, List.mem_toFinset, key, asU, mem_lrow, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · intro h; omega
      · intro h; omega
    · ext ⟨a, b⟩
      simp only [Finset.mem_inter, List.mem_toFinset, key, asU, mem_lrow, Finset.mem_singleton,
        Prod.mk.injEq]
      constructor
      · intro h; omega
      · intro h; omega
    · simp only [Finset.mem_Icc] at hz
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [List.mem_toFinset, key] at h1
      rw [List.mem_toFinset, asU, mem_lrow] at h2
      simp only at h1 h2
      omega


theorem refPathOn_eq {V : Type} [DecidableEq V] {P : Finset (List V)} {X M : List V} (hM : M ∈ P)
    (hMX : ∀ v ∈ M, v ∈ X) (huniq : ∀ M' ∈ P, (∀ v ∈ M', v ∈ X) → M' = M) : refPathOn P X = M := by
  unfold refPathOn
  split
  · rename_i h'
    exact huniq _ (Classical.choose_spec h').1 (Classical.choose_spec h').2
  · rename_i h'
    exact absurd ⟨M, hM, hMX⟩ h'

theorem refPathOn_ly {w g c m : ℕ} (hc : c < w) (hg1 : 1 ≤ g) (hgm : g + 1 ≤ m) :
    refPathOn (lyP w g) (lrow c 1 m) = [(g, 2 * c + 1), (g + 1, 2 * c)] := by
  refine refPathOn_eq (mem_lyP.2 ⟨c, hc, rfl⟩) (fun v hv => ?_) (fun M' hM' hMX => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rw [mem_lrow] <;> simp <;> omega
  · obtain ⟨c', hc', rfl⟩ := mem_lyP.1 hM'
    have := hMX (g, 2 * c' + 1) (by simp)
    rw [mem_lrow] at this
    simp only at this
    obtain rfl : c' = c := by omega
    rfl

end Stage3aLy

end Paper.Checks
