import Paper.Lib.Stage3b2
import Paper.Statements.PrelimDigraphs
import Paper.Defs.Stage3b

/-!
# Helpers for the proofs of the normalization steps of `lem:close-grid`

General facts about sequences of butterfly contractions, none of which states a claim of the paper
(`isPath_qlist`, `mem_innerVerts_subpath` and `transport_grid` use claims of Section 3.1 and take them
as hypotheses: `sec_prelim_digraphs.path_subgraph`, `.subpath_wd`, `.linkage_distinct_ends`):

* `buttContracts_quotBy`: contracting, one after the other, the arcs of a family of vertex-disjoint
  paths (or out-forests), each of which is the only arc of the original digraph entering its head or
  the only arc leaving its tail (an arc that follows an arc of the first kind being of the first kind
  too), yields the quotient digraph `quotBy F ρ` that identifies every vertex with the first vertex of
  its path; the contractions are made from the last arcs of the paths backwards, and every arc is
  still contractible, in the digraph at hand, when its turn comes.
* `quotBy_retUnion`: the quotient of a union of rows, columns and return paths is the union of the
  image lists (with consecutive repetitions removed).
* `subdivGraph_contracts`, `isButterflyMinor_of_hasSubdivision`, `contracts_of_isSubdivisionOf`: the
  subgraph formed by a subdivision of `H` butterfly contracts to a copy of `H` (suppression of the
  subdivision vertices); hence a digraph that contains a subdivision of `H` contains `H` as a butterfly
  minor, and a digraph that is a subdivision of `H` contracts to a copy of `H`.
* `eq_of_listGraph_eq`: a list without repetitions is determined by the digraph that it forms.
* `transport_grid`: the images of the rows, columns and return paths under a quotient map that maps
  every row into itself, fixes the other vertices and maps all common vertices of a row and a column
  to one vertex again form a grid with a return linkage, now in crossing form.
-/

set_option linter.unusedSectionVars false

namespace Paper.Lib.CloseGridContract

open Paper.Defs Paper.Lib

section Quot

variable {V : Type} [DecidableEq V]

/-! The renaming quotient of a digraph (the same notion as `Paper.Lib.Main.quotBy`, restated here so that
this file does not depend on the helpers of Section 14). -/

/-- The digraph obtained from `F₀` by renaming every vertex `x` to `ρ x` (vertices with the same new
name are identified), with the loops deleted and parallel arcs merged. -/
def quotBy (F₀ : Digraph V) (ρ : V → V) : Digraph V where
  verts := F₀.verts.image ρ
  arcs := (F₀.arcs.image (fun e => (ρ e.1, ρ e.2))).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_image] at he
    obtain ⟨⟨f, hf, rfl⟩, -⟩ := he
    exact ⟨Finset.mem_image.2 ⟨f.1, (F₀.arcs_sub f hf).1, rfl⟩,
      Finset.mem_image.2 ⟨f.2, (F₀.arcs_sub f hf).2, rfl⟩⟩
  loopless := fun e he => (Finset.mem_filter.1 he).2

theorem mem_quotBy_verts {F₀ : Digraph V} {ρ : V → V} {x : V} :
    x ∈ (quotBy F₀ ρ).verts ↔ ∃ y ∈ F₀.verts, ρ y = x := Finset.mem_image

theorem mem_quotBy_arcs {F₀ : Digraph V} {ρ : V → V} {a b : V} :
    (a, b) ∈ (quotBy F₀ ρ).arcs ↔ (∃ e ∈ F₀.arcs, ρ e.1 = a ∧ ρ e.2 = b) ∧ a ≠ b := by
  simp only [quotBy, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]

theorem quotBy_id (F₀ : Digraph V) : quotBy F₀ id = F₀ := by
  apply Paper.Lib.Digraph.ext'
  · simp [quotBy]
  · ext ⟨a, b⟩
    rw [mem_quotBy_arcs]
    constructor
    · rintro ⟨⟨e, he, rfl, rfl⟩, -⟩; exact he
    · intro h; exact ⟨⟨(a, b), h, rfl, rfl⟩, F₀.loopless _ h⟩

theorem quotBy_congr {F₀ : Digraph V} {ρ ρ' : V → V} (h : ∀ x ∈ F₀.verts, ρ x = ρ' x) :
    quotBy F₀ ρ = quotBy F₀ ρ' := by
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [mem_quotBy_verts, mem_quotBy_verts]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, (h y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, h y hy⟩
  · ext ⟨a, b⟩
    rw [mem_quotBy_arcs, mem_quotBy_arcs]
    constructor
    · rintro ⟨⟨e, he, rfl, rfl⟩, hab⟩
      exact ⟨⟨e, he, (h _ (F₀.arcs_sub e he).1).symm, (h _ (F₀.arcs_sub e he).2).symm⟩, hab⟩
    · rintro ⟨⟨e, he, rfl, rfl⟩, hab⟩
      exact ⟨⟨e, he, h _ (F₀.arcs_sub e he).1, h _ (F₀.arcs_sub e he).2⟩, hab⟩

theorem mergeInto_of_ne {u v x : V} (h : x ≠ v) : mergeInto u v x = x := by
  simp [mergeInto, h]

theorem mergeInto_self {u v : V} : mergeInto u v v = u := by simp [mergeInto]

theorem contract_verts (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs) :
    (contract F u v h).verts = F.verts.erase v := rfl

theorem mem_contract_arcs {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {a b : V} :
    (a, b) ∈ (contract F u v h).arcs ↔
      ∃ e ∈ F.arcs, e ≠ (u, v) ∧ mergeInto u v e.1 = a ∧ mergeInto u v e.2 = b ∧ a ≠ b := by
  simp only [contract, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e, ⟨hne, he⟩, h1, h2⟩, hab⟩; exact ⟨e, he, hne, h1, h2, hab⟩
  · rintro ⟨e, he, hne, h1, h2, hab⟩; exact ⟨⟨e, ⟨hne, he⟩, h1, h2⟩, hab⟩

theorem listArcs_map {W : Type} (g : V → W) (l : List V) :
    listArcs (l.map g) = (listArcs l).map (Prod.map g g) := by
  unfold listArcs
  rw [← List.map_tail, List.zip_map]

theorem ne_of_mem_listArcs_of_nodup {Z : List V} (hZ : Z.Nodup) {e : V × V} (he : e ∈ listArcs Z) :
    e.1 ≠ e.2 := by
  have h := (mem_listArcs.1 he).nodup hZ
  simpa using h

/-- A butterfly minor of a subgraph of `D'` is a butterfly minor of `D'` (the definition, since a
subgraph of a subgraph is a subgraph). -/
theorem isButterflyMinor_mono' {W : Type} {M : Digraph W} {F D' : Digraph V}
    (h : IsButterflyMinor M F) (hF : F.IsSubgraph D') : IsButterflyMinor M D' := by
  obtain ⟨F', G, hF', hG, hiso⟩ := h
  exact ⟨F', G, Paper.Lib.IsSubgraph.trans hF' hF, hG, hiso⟩


/-- Contracting an arc `ab` with `ρ a = ρ b` does not change the quotient by `ρ`. -/
theorem quotBy_contract_eq {F : Digraph V} {a b : V} (h : (a, b) ∈ F.arcs) {ρ : V → V}
    (hρ : ρ b = ρ a) : quotBy (contract F a b h) ρ = quotBy F ρ := by
  have hab : a ≠ b := F.loopless _ h
  have ha : a ∈ F.verts := (F.arcs_sub _ h).1
  have hm : ∀ x, ρ (mergeInto a b x) = ρ x := by
    intro x; unfold mergeInto; split_ifs with hx
    · rw [hx, hρ]
    · rfl
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [mem_quotBy_verts, mem_quotBy_verts, contract_verts]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, Finset.mem_of_mem_erase hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases hyb : y = b
      · subst hyb; exact ⟨a, Finset.mem_erase.2 ⟨hab, ha⟩, hρ.symm⟩
      · exact ⟨y, Finset.mem_erase.2 ⟨hyb, hy⟩, rfl⟩
  · ext ⟨p, q⟩
    rw [mem_quotBy_arcs, mem_quotBy_arcs]
    constructor
    · rintro ⟨⟨⟨e1, e2⟩, he, rfl, rfl⟩, hne⟩
      obtain ⟨f, hf, -, h1, h2, -⟩ := mem_contract_arcs.1 he
      refine ⟨⟨f, hf, ?_, ?_⟩, hne⟩
      · rw [← h1, hm]
      · rw [← h2, hm]
    · rintro ⟨⟨e, he, rfl, rfl⟩, hne⟩
      refine ⟨⟨(mergeInto a b e.1, mergeInto a b e.2), ?_, hm _, hm _⟩, hne⟩
      refine mem_contract_arcs.2 ⟨e, he, ?_, rfl, rfl, ?_⟩
      · rintro rfl; exact hne hρ.symm
      · intro h'; apply hne; rw [← hm e.1, h', hm]

/-- Contracting, one after the other, the arcs of a family `A` of arcs that form vertex-disjoint
forests (no two arcs of `A` share a head, no two share a tail if the first one does not have `κ`,
and a rank increases along every arc), where every
arc of `A` is the only arc of `F` entering its head (if `κ` holds for it) or the only arc of `F`
leaving its tail (otherwise), and an arc of `A` that follows an arc with `κ` has `κ` too, gives the
quotient of `F` that identifies every vertex with the first vertex `ρ v` of its path. -/
theorem buttContracts_quotBy (κ : V × V → Prop) (r : V → ℕ) (ρ : V → V) :
    ∀ (n : ℕ) (F : Digraph V) (A : Finset (V × V)), A.card = n → A ⊆ F.arcs →
    (∀ e ∈ A, ¬ κ e → ∀ f ∈ A, e.1 = f.1 → e = f) →
    (∀ e ∈ A, ∀ f ∈ A, e.2 = f.2 → e = f) →
    (∀ e ∈ A, κ e → ∀ f ∈ F.arcs, f.2 = e.2 → f = e) →
    (∀ e ∈ A, ¬ κ e → ∀ f ∈ F.arcs, f.1 = e.1 → f = e) →
    (∀ e ∈ A, ∀ f ∈ A, e.2 = f.1 → κ e → κ f) →
    (∀ e ∈ A, r e.1 < r e.2) →
    (∀ e ∈ A, ρ e.2 = ρ e.1) →
    (∀ v ∈ F.verts, (∀ e ∈ A, e.2 ≠ v) → ρ v = v) →
    ButterflyContracts F (quotBy F ρ) := by
  intro n
  induction n with
  | zero =>
    intro F A hcard _ _ _ _ _ _ _ _ hρ
    have hA0 : A = ∅ := Finset.card_eq_zero.1 hcard
    subst hA0
    rw [quotBy_congr (ρ' := id) (fun x hx => hρ x hx (by simp)), quotBy_id]
    exact ButterflyContracts.refl F
  | succ n ih =>
    intro F A hcard hA hinj1 hinj2 hκin hκout hκchain hr hρA hρ
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨⟨a, b⟩, he₀, hmax⟩ := Finset.exists_max_image A (fun e => r e.2) hne
    have hnob : ∀ f ∈ A, f.1 ≠ b := by
      intro f hf hfb
      have h1 := hr f hf
      have h2 := hmax f hf
      rw [hfb] at h1
      simp only at h2
      omega
    have h : (a, b) ∈ F.arcs := hA he₀
    have hc : IsContractibleArc F a b := by
      refine ⟨h, ?_⟩
      by_cases hk : κ (a, b)
      · exact Or.inr (fun f hf hfb => hκin _ he₀ hk f hf hfb)
      · exact Or.inl (fun f hf hfa => hκout _ he₀ hk f hf hfa)
    have hdb : ∀ f ∈ A.erase (a, b), f.2 ≠ b := by
      intro f hf hfb
      obtain ⟨hfne, hfA⟩ := Finset.mem_erase.1 hf
      exact hfne (hinj2 f hfA _ he₀ hfb)
    have hIH := ih (contract F a b h) (A.erase (a, b))
      (by rw [Finset.card_erase_of_mem he₀]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [quotBy_contract_eq h (hρA _ he₀)] at hIH
      exact ButterflyContracts.step F _ a b h hc hIH
    · -- the remaining arcs are arcs of the contraction
      rintro ⟨c, d⟩ hf
      have hfA := Finset.mem_of_mem_erase hf
      have hcb : c ≠ b := hnob _ hfA
      have hdb' : d ≠ b := hdb _ hf
      exact mem_contract_arcs.2 ⟨(c, d), hA hfA, (Finset.mem_erase.1 hf).1, mergeInto_of_ne hcb,
        mergeInto_of_ne hdb', F.loopless _ (hA hfA)⟩
    · exact fun e he hk f hf =>
        hinj1 e (Finset.mem_of_mem_erase he) hk f (Finset.mem_of_mem_erase hf)
    · exact fun e he f hf => hinj2 e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)
    · rintro ⟨c, d⟩ hf hκf ⟨g1, g2⟩ hg hgd
      simp only at hgd
      subst hgd
      have hfA := Finset.mem_of_mem_erase hf
      have hcb : c ≠ b := hnob _ hfA
      obtain ⟨e, he, hene, h1, h2, -⟩ := mem_contract_arcs.1 hg
      by_cases heb : e.2 = b
      · exfalso
        rw [heb, mergeInto_self] at h2
        subst h2
        have hk0 : κ (a, b) := hκchain _ hfA _ he₀ rfl hκf
        exact hene (hκin _ he₀ hk0 e he heb)
      · rw [mergeInto_of_ne heb] at h2
        have := hκin _ hfA hκf e he h2
        subst this
        simp only at h1
        rw [mergeInto_of_ne hcb] at h1
        rw [h1]
    · rintro ⟨c, d⟩ hf hκf ⟨g1, g2⟩ hg hgc
      simp only at hgc
      subst hgc
      have hfA := Finset.mem_of_mem_erase hf
      have hdb' : d ≠ b := hdb _ hf
      obtain ⟨e, he, hene, h1, h2, -⟩ := mem_contract_arcs.1 hg
      by_cases heb : e.1 = b
      · exfalso
        rw [heb, mergeInto_self] at h1
        subst h1
        exact (Finset.mem_erase.1 hf).1 (hinj1 _ hfA hκf _ he₀ rfl)
      · rw [mergeInto_of_ne heb] at h1
        have := hκout _ hfA hκf e he h1
        subst this
        simp only at h2
        rw [mergeInto_of_ne hdb'] at h2
        rw [h2]
    · exact fun e he f hf => hκchain e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)
    · exact fun e he => hr e (Finset.mem_of_mem_erase he)
    · exact fun e he => hρA e (Finset.mem_of_mem_erase he)
    · intro v hv hnoA
      rw [contract_verts] at hv
      obtain ⟨hvb, hvF⟩ := Finset.mem_erase.1 hv
      refine hρ v hvF (fun e he hev => ?_)
      by_cases he0 : e = (a, b)
      · subst he0; exact hvb hev.symm
      · exact hnoA e (Finset.mem_erase.2 ⟨he0, he⟩) hev

end Quot

/-! ### Removing consecutive repetitions -/

section Dstut

variable {V : Type} [DecidableEq V]

/-- Removing consecutive repetitions from a list. -/
def dstut : List V → List V
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dstut (b :: l) else a :: dstut (b :: l)

@[simp] theorem dstut_nil : dstut ([] : List V) = [] := rfl
@[simp] theorem dstut_singleton (a : V) : dstut [a] = [a] := rfl
theorem dstut_cons_cons (a b : V) (l : List V) :
    dstut (a :: b :: l) = if a = b then dstut (b :: l) else a :: dstut (b :: l) := rfl

theorem dstut_cons_head : ∀ (a : V) (l : List V), ∃ t, dstut (a :: l) = a :: t
  | a, [] => ⟨[], rfl⟩
  | a, b :: l => by
    rw [dstut_cons_cons]
    split_ifs with hab
    · subst hab; exact dstut_cons_head a l
    · exact ⟨_, rfl⟩

theorem head?_dstut (l : List V) : (dstut l).head? = l.head? := by
  cases l with
  | nil => rfl
  | cons a l => obtain ⟨t, ht⟩ := dstut_cons_head a l; rw [ht]; rfl

theorem dstut_ne_nil {l : List V} (h : l ≠ []) : dstut l ≠ [] := by
  intro h'
  have := head?_dstut l
  rw [h'] at this
  cases l with
  | nil => exact h rfl
  | cons a l => simp at this

theorem mem_dstut : ∀ {l : List V} {x : V}, x ∈ dstut l ↔ x ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: l, x => by
    rw [dstut_cons_cons]
    split_ifs with hab
    · subst hab; rw [mem_dstut]; simp
    · rw [List.mem_cons, mem_dstut]; exact List.mem_cons.symm

theorem getLast?_dstut : ∀ (l : List V), (dstut l).getLast? = l.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [dstut_cons_cons, List.getLast?_cons_cons]
    split_ifs with hab
    · exact getLast?_dstut (b :: l)
    · obtain ⟨t, ht⟩ := dstut_cons_head b l
      rw [ht, List.getLast?_cons_cons, ← ht]
      exact getLast?_dstut (b :: l)

theorem toFinset_dstut (l : List V) : (dstut l).toFinset = l.toFinset := by
  ext x; simp [mem_dstut]

/-- The arcs traversed by `dstut l` are the arcs of `l` that are not loops. -/
theorem mem_listArcs_dstut : ∀ {l : List V} {e : V × V},
    e ∈ listArcs (dstut l) ↔ e ∈ listArcs l ∧ e.1 ≠ e.2
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, e => by
    rw [dstut_cons_cons, listArcs_cons_cons, List.mem_cons]
    split_ifs with hab
    · subst hab
      rw [mem_listArcs_dstut]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd rfl h2
        · exact ⟨h1, h2⟩
    · obtain ⟨t, ht⟩ := dstut_cons_head b l
      rw [ht, listArcs_cons_cons, List.mem_cons, ← ht, mem_listArcs_dstut]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · subst h; exact ⟨Or.inl rfl, hab⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩

theorem Precedes.dstut : ∀ {l : List V} {u v : V}, Precedes l u v → Precedes (dstut l) u v
  | [], _, _, h => by
    obtain ⟨-, i, j, -, hi, -⟩ := h; simp at hi
  | [a], u, v, h => by
    obtain ⟨-, i, j, hij, hi, hj⟩ := h
    match i, j, hij, hi, hj with
    | 0, j + 1, _, _, hj => simp at hj
  | a :: b :: l, u, v, h => by
    rw [dstut_cons_cons]
    rw [precedes_cons_iff] at h
    split_ifs with hab
    · subst hab
      rcases h with ⟨rfl, hv, hne⟩ | h
      · exact Precedes.dstut (StartsAt.precedes rfl hv hne)
      · exact Precedes.dstut h
    · rcases h with ⟨rfl, hv, hne⟩ | h
      · exact precedes_cons_iff.2 (Or.inl ⟨rfl, mem_dstut.2 hv, hne⟩)
      · exact precedes_cons_iff.2 (Or.inr (Precedes.dstut h))

/-- A list is contiguous if equal entries are consecutive: every entry that occurs again later
occurs at the next position. -/
def Contig : List V → Prop
  | [] => True
  | a :: l => Contig l ∧ (a ∈ l → l.head? = some a)

theorem nodup_dstut : ∀ {l : List V}, Contig l → (dstut l).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | a :: b :: l, h => by
    rw [dstut_cons_cons]
    obtain ⟨h1, h2⟩ := h
    split_ifs with hab
    · exact nodup_dstut h1
    · refine List.nodup_cons.2 ⟨fun ha => hab ?_, nodup_dstut h1⟩
      have := h2 (mem_dstut.1 ha)
      simp only [List.head?_cons, Option.some.injEq] at this
      exact this.symm

/-- Contiguity in terms of positions. -/
theorem contig_of_getElem : ∀ {l : List V},
    (∀ i j k (hi : i < l.length) (hj : j < l.length) (hk : k < l.length), i ≤ j → j ≤ k →
      l[i] = l[k] → l[j] = l[i]) → Contig l
  | [], _ => trivial
  | a :: l, h => by
    refine ⟨contig_of_getElem (fun i j k hi hj hk hij hjk he => ?_), fun ha => ?_⟩
    · have := h (i + 1) (j + 1) (k + 1) (by simp; omega) (by simp; omega) (by simp; omega)
        (by omega) (by omega) (by simpa using he)
      simpa using this
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      have := h 0 1 (k + 1) (by simp) (by simp; omega) (by simp; omega) (by omega) (by omega)
        (by simpa using hka.symm)
      cases l with
      | nil => simp at hk
      | cons c l => simp at this; simp [this]

/-- A list on which `ρ` is injective has a contiguous image. -/
theorem contig_map_of_injOn {l : List V} (hl : l.Nodup) {ρ : V → V}
    (hρ : ∀ x ∈ l, ∀ y ∈ l, ρ x = ρ y → x = y) : Contig (l.map ρ) := by
  apply contig_of_getElem
  intro i j k hi hj hk hij hjk he
  simp only [List.length_map] at hk
  simp only [List.getElem_map] at he ⊢
  have := hρ _ (List.getElem_mem _) _ (List.getElem_mem _) he
  have hik : i = k := (List.Nodup.getElem_inj_iff hl).1 this
  have : j = i := by omega
  subst this; rfl

end Dstut

/-! ### Quotients of unions and of paths -/

section QuotUnion

variable {V : Type} [DecidableEq V]

theorem quotBy_union (F₁ F₂ : Digraph V) (ρ : V → V) :
    quotBy (F₁.union F₂) ρ = (quotBy F₁ ρ).union (quotBy F₂ ρ) := by
  apply Paper.Lib.Digraph.ext'
  · simp [quotBy, Digraph.union, Finset.image_union]
  · simp [quotBy, Digraph.union, Finset.image_union, Finset.filter_union]

theorem quotBy_biUnion {ι : Type} (s : Finset ι) (f : ι → Digraph V) (ρ : V → V) :
    quotBy (Digraph.biUnion s f) ρ = Digraph.biUnion s (fun i => quotBy (f i) ρ) := by
  apply Paper.Lib.Digraph.ext'
  · ext x; simp only [quotBy, Digraph.biUnion, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, ⟨i, hi, hy⟩, rfl⟩; exact ⟨i, hi, y, hy, rfl⟩
    · rintro ⟨i, hi, y, hy, rfl⟩; exact ⟨y, ⟨i, hi, hy⟩, rfl⟩
  · ext e
    simp only [quotBy, Digraph.biUnion, Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨f, ⟨i, hi, hf⟩, rfl⟩, hne⟩; exact ⟨i, hi, ⟨f, hf, rfl⟩, hne⟩
    · rintro ⟨i, hi, ⟨f, hf, rfl⟩, hne⟩; exact ⟨⟨f, ⟨i, hi, hf⟩, rfl⟩, hne⟩

theorem biUnion_image {ι κ : Type} [DecidableEq ι] (s : Finset κ) (g : κ → ι) (f : ι → Digraph V) :
    Digraph.biUnion (s.image g) f = Digraph.biUnion s (fun i => f (g i)) := by
  apply Paper.Lib.Digraph.ext'
  · ext x; simp only [Digraph.biUnion, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩
  · ext x; simp only [Digraph.biUnion, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨j, hj, rfl⟩, h⟩

/-- The quotient of the digraph of a list is the digraph of the list of the images with consecutive
repetitions removed. -/
theorem quotBy_listGraph (L : List V) (ρ : V → V) :
    quotBy (listGraph L) ρ = listGraph (dstut (L.map ρ)) := by
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [mem_quotBy_verts, mem_listGraph_verts, mem_dstut, List.mem_map]
    simp only [mem_listGraph_verts]
  · ext ⟨p, q⟩
    rw [mem_quotBy_arcs, mem_listGraph_arcs, mem_listArcs_dstut, listArcs_map, List.mem_map]
    constructor
    · rintro ⟨⟨e, he, h1, h2⟩, hne⟩
      exact ⟨⟨⟨e, (mem_listGraph_arcs.1 he).1, Prod.ext h1 h2⟩, hne⟩, hne⟩
    · rintro ⟨⟨⟨e, he, hpe⟩, -⟩, hne⟩
      have hp1 : ρ e.1 = p := congrArg Prod.fst hpe
      have hp2 : ρ e.2 = q := congrArg Prod.snd hpe
      refine ⟨⟨e, mem_listGraph_arcs.2 ⟨he, fun h => hne ?_⟩, hp1, hp2⟩, hne⟩
      rw [← hp1, ← hp2, h]

theorem quotBy_mono {F₁ F₂ : Digraph V} (h : F₁.IsSubgraph F₂) (ρ : V → V) :
    (quotBy F₁ ρ).IsSubgraph (quotBy F₂ ρ) := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_quotBy_verts.1 hx
    exact mem_quotBy_verts.2 ⟨y, h.1 hy, rfl⟩
  · obtain ⟨p, q⟩ := e
    obtain ⟨⟨f, hf, h1, h2⟩, hne⟩ := mem_quotBy_arcs.1 he
    exact mem_quotBy_arcs.2 ⟨⟨f, h.2 hf, h1, h2⟩, hne⟩

/-- The new list of a list `L` in the quotient by `ρ`. -/
def qlist (ρ : V → V) (L : List V) : List V := dstut (L.map ρ)

theorem mem_qlist {ρ : V → V} {L : List V} {x : V} : x ∈ qlist ρ L ↔ ∃ y ∈ L, ρ y = x := by
  rw [qlist, mem_dstut, List.mem_map]

theorem toFinset_qlist (ρ : V → V) (L : List V) : (qlist ρ L).toFinset = L.toFinset.image ρ := by
  ext x; rw [List.mem_toFinset, mem_qlist, Finset.mem_image]; simp

theorem head?_qlist (ρ : V → V) (L : List V) : (qlist ρ L).head? = L.head?.map ρ := by
  rw [qlist, head?_dstut, List.head?_map]

theorem getLast?_qlist (ρ : V → V) (L : List V) : (qlist ρ L).getLast? = L.getLast?.map ρ := by
  rw [qlist, getLast?_dstut, List.getLast?_map]

theorem qlist_ne_nil {ρ : V → V} {L : List V} (h : L ≠ []) : qlist ρ L ≠ [] :=
  dstut_ne_nil (by simpa using h)

theorem precedes_qlist {ρ : V → V} {L : List V} {u v : V} (huv : ρ u ≠ ρ v) (h : Precedes L u v) :
    Precedes (qlist ρ L) (ρ u) (ρ v) := by
  apply Precedes.dstut
  obtain ⟨-, i, j, hij, hi, hj⟩ := h
  exact ⟨huv, i, j, hij, by simp [hi], by simp [hj]⟩

/-- The quotient of the union of a grid and of return paths. -/
theorem quotBy_retUnion (K : ℕ) (U Z : ℕ → List V) (R : Finset (List V)) (ρ : V → V) :
    quotBy (retUnion K U Z R) ρ =
      retUnion K (fun x => qlist ρ (U x)) (fun y => qlist ρ (Z y)) (R.image (qlist ρ)) := by
  simp only [retUnion, gridUnion, linkGraph, quotBy_union, quotBy_biUnion, quotBy_listGraph,
    biUnion_image]
  rfl

/-- A non-empty list without repetitions whose digraph is a subgraph of `G` is a path of `G`. -/
theorem isPath_of_listGraph {G : Digraph V} {M : List V} (hne : M ≠ []) (hM : M.Nodup)
    (hs : (listGraph M).IsSubgraph G) : IsPath G M := by
  refine ⟨isWalk_iff_listArcs.2 ⟨hne, fun v hv => hs.1 (mem_listGraph_verts.2 hv), fun e he => ?_⟩, hM⟩
  exact hs.2 (mem_listGraph_arcs.2 ⟨he, ne_of_mem_listArcs_of_nodup hM he⟩)

/-- The new list of a path of `F` with a contiguous image is a path of the quotient. (Takes the claim
`sec_prelim_digraphs.path_subgraph`: the path, as a subgraph, is a subgraph of `F`.) -/
theorem isPath_qlist (hC : Paper.Statements.sec_prelim_digraphs.path_subgraph) {F : Digraph V}
    {L : List V} (hL : IsPath F L) {ρ : V → V}
    (hc : Contig (L.map ρ)) : IsPath (quotBy F ρ) (qlist ρ L) := by
  refine isPath_of_listGraph (qlist_ne_nil (Paper.Lib.IsPath.ne_nil hL)) (nodup_dstut hc) ?_
  rw [qlist, ← quotBy_listGraph]
  exact quotBy_mono (IsPath.listGraph_isSubgraph hC hL) ρ

end QuotUnion

/-! ### A subdivision gives a butterfly minor -/

section Subdiv

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- The digraph with vertex set `X` and no arcs. -/
def vertsGraph (X : Finset V) : Digraph V := ⟨X, ∅, by simp, by simp⟩

/-- The subgraph formed by a subdivision: the images of the vertices and the paths of the arcs. -/
def subdivGraph (H : Digraph W) (φ : W → V) (P : W × W → List V) : Digraph V :=
  (vertsGraph (H.verts.image φ)).union (Digraph.biUnion H.arcs (fun e => listGraph (P e)))

theorem mem_subdivGraph_arcs {H : Digraph W} {φ : W → V} {P : W × W → List V} {f : V × V} :
    f ∈ (subdivGraph H φ P).arcs ↔ ∃ e ∈ H.arcs, f ∈ (listGraph (P e)).arcs := by
  simp [subdivGraph, vertsGraph, Digraph.union, Digraph.biUnion]

theorem mem_subdivGraph_verts {H : Digraph W} {φ : W → V} {P : W × W → List V} {x : V} :
    x ∈ (subdivGraph H φ P).verts ↔ (∃ y ∈ H.verts, φ y = x) ∨ ∃ e ∈ H.arcs, x ∈ P e := by
  simp [subdivGraph, vertsGraph, Digraph.union, Digraph.biUnion]

/-- The subgraph formed by a subdivision of `H` in `D` (the images `φ x` and the paths `P e`) is a
subgraph of `D`, and it butterfly contracts to a copy of `H`: in it, every subdivision vertex has
in-degree and out-degree one, and suppressing these vertices (butterfly contracting the arc that enters
each of them) gives a copy of `H`. (The target type must be non-empty, since an isomorphism is a map
into it.) -/
theorem subdivGraph_contracts [Nonempty W] {H : Digraph W} {D : Digraph V} (φ : W → V)
    (P : W × W → List V) (hinj : Set.InjOn φ H.verts) (hφD : ∀ x ∈ H.verts, φ x ∈ D.verts)
    (hP : ∀ e ∈ H.arcs, IsPath D (P e) ∧ StartsAt (P e) (φ e.1) ∧ EndsAt (P e) (φ e.2))
    (hdisj : ∀ e ∈ H.arcs, ∀ f ∈ H.arcs, e ≠ f → Disjoint (innerVerts (P e)) (innerVerts (P f)))
    (hφin : ∀ e ∈ H.arcs, ∀ x ∈ H.verts, φ x ∉ innerVerts (P e)) :
    (subdivGraph H φ P).IsSubgraph D ∧
      ∃ G : Digraph V, ButterflyContracts (subdivGraph H φ P) G ∧ IsIso G H := by
  classical
  have hPn : ∀ e ∈ H.arcs, (P e).Nodup := fun e he => (hP e he).1.2
  have hφne : ∀ e ∈ H.arcs, φ e.1 ≠ φ e.2 := fun e he h' =>
    H.loopless e he (hinj (H.arcs_sub e he).1 (H.arcs_sub e he).2 h')
  -- every vertex of a path is inner or an end
  have key1 : ∀ e ∈ H.arcs, ∀ v ∈ P e, v ∈ innerVerts (P e) ∨ v = φ e.1 ∨ v = φ e.2 := by
    intro e he v hv
    by_cases hi : v ∈ innerVerts (P e)
    · exact Or.inl hi
    · have := (mem_innerVerts_iff (hPn e he)).not.1 hi
      simp only [not_and, not_not] at this
      by_cases hs : StartsAt (P e) v
      · exact Or.inr (Or.inl (StartsAt.unique hs (hP e he).2.1))
      · exact Or.inr (Or.inr (EndsAt.unique (this hv hs) (hP e he).2.2))
  have key2 : ∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, ∀ v, v ∈ innerVerts (P e) → v ∈ innerVerts (P e') →
      e = e' := by
    intro e he e' he' v h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj e he e' he' hne) h1 h2
  have key3 : ∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, ∀ v, v ∈ innerVerts (P e) → v ∈ P e' →
      v ∈ innerVerts (P e') := by
    intro e he e' he' v h1 h2
    rcases key1 e' he' v h2 with h | h | h
    · exact h
    · exact absurd (h ▸ h1) (hφin e he _ (H.arcs_sub e' he').1)
    · exact absurd (h ▸ h1) (hφin e he _ (H.arcs_sub e' he').2)
  let inn : V → Prop := fun v => ∃ e ∈ H.arcs, v ∈ innerVerts (P e)
  let ρ : V → V := fun v => if h : inn v then φ (Classical.choose h).1 else v
  let r : V → ℕ := fun v => if h : inn v then (P (Classical.choose h)).idxOf v else 0
  have hρin : ∀ e ∈ H.arcs, ∀ v ∈ innerVerts (P e), ρ v = φ e.1 ∧ r v = (P e).idxOf v := by
    intro e he v hv
    have hi : inn v := ⟨e, he, hv⟩
    have hc := Classical.choose_spec hi
    have hce : Classical.choose hi = e := key2 _ hc.1 e he v hc.2 hv
    simp only [ρ, r, hi, hce, dite_true, and_self]
  have hρnot : ∀ v, ¬ inn v → ρ v = v ∧ r v = 0 := by
    intro v hv; simp only [ρ, r, hv, dite_false, and_self]
  have hφnot : ∀ x ∈ H.verts, ¬ inn (φ x) := by
    rintro x hx ⟨e, he, hxe⟩; exact hφin e he x hx hxe
  -- the arcs that enter subdivision vertices
  let A : Finset (V × V) := H.arcs.biUnion
    (fun e => ((listArcs (P e)).filter (fun a => a.2 ∈ innerVerts (P e))).toFinset)
  have hmemA : ∀ f, f ∈ A ↔ ∃ e ∈ H.arcs, f ∈ listArcs (P e) ∧ f.2 ∈ innerVerts (P e) := by
    intro f; simp [A]
  let S := subdivGraph H φ P
  have hAS : A ⊆ S.arcs := by
    intro f hf
    obtain ⟨e, he, hfe, -⟩ := (hmemA f).1 hf
    exact mem_subdivGraph_arcs.2 ⟨e, he, mem_listGraph_arcs.2
      ⟨hfe, ne_of_mem_listArcs_of_nodup (hPn e he) hfe⟩⟩
  have hin : ∀ g ∈ A, True → ∀ f ∈ S.arcs, f.2 = g.2 → f = g := by
    intro g hg _ f hf hfg
    obtain ⟨e, he, hge, hgi⟩ := (hmemA g).1 hg
    obtain ⟨e', he', hfe'⟩ := mem_subdivGraph_arcs.1 hf
    have hfe'' := (mem_listGraph_arcs.1 hfe').1
    have h2 : g.2 ∈ P e' := hfg ▸ snd_mem_of_mem_listArcs hfe''
    have := key2 e he e' he' g.2 hgi (key3 e he e' he' g.2 hgi h2)
    subst this
    obtain ⟨f1, f2⟩ := f
    obtain ⟨g1, g2⟩ := g
    simp only at hfg
    subst hfg
    rw [Paper.Lib.Stage3b2.listArcs_snd_unique (hPn e he) hfe'' hge]
  -- a tail of an arc of `P e` that is not inner is the first vertex
  have htail : ∀ e ∈ H.arcs, ∀ a b, (a, b) ∈ listArcs (P e) → a ∉ innerVerts (P e) → a = φ e.1 := by
    intro e he a b hab hai
    have ha := fst_mem_of_mem_listArcs hab
    rcases key1 e he a ha with h | h | h
    · exact absurd h hai
    · exact h
    · exfalso
      exact Paper.Lib.Stage3b2.listArcs_fst_ne_last (hPn e he) hab (h ▸ (hP e he).2.2)
  have hBC : ButterflyContracts S (quotBy S ρ) := by
    refine buttContracts_quotBy (fun _ => True) r ρ A.card S A rfl hAS
      (fun e _ hk => absurd trivial hk) (fun e he f hf hef => (hin e he trivial f (hAS hf) hef.symm).symm)
      hin (fun e _ hk => absurd trivial hk) (fun _ _ _ _ _ _ => trivial) ?_ ?_ ?_
    · rintro ⟨a, w⟩ hg
      obtain ⟨e, he, hge, hgi⟩ := (hmemA _).1 hg
      obtain ⟨i, hi, ha, hw⟩ := Paper.Lib.Stage3b2.mem_listArcs_iff.1 hge
      have hrw := (hρin e he w hgi).2
      simp only at hrw ⊢
      rw [hrw, ← hw, List.Nodup.idxOf_getElem (hPn e he)]
      by_cases hai : inn a
      · obtain ⟨e'', he'', hae''⟩ := hai
        have hai' := key3 e'' he'' e he a hae'' (fst_mem_of_mem_listArcs hge)
        rw [(hρin e he a hai').2, ← ha, List.Nodup.idxOf_getElem (hPn e he)]
        omega
      · rw [(hρnot a hai).2]; omega
    · rintro ⟨a, w⟩ hg
      obtain ⟨e, he, hge, hgi⟩ := (hmemA _).1 hg
      simp only
      rw [(hρin e he w hgi).1]
      by_cases hai : inn a
      · obtain ⟨e'', he'', hae''⟩ := hai
        have hai' := key3 e'' he'' e he a hae'' (fst_mem_of_mem_listArcs hge)
        rw [(hρin e he a hai').1]
      · rw [(hρnot a hai).1]
        exact (htail e he a w hge (fun h' => hai ⟨e, he, h'⟩)).symm
    · intro v _ hnoA
      by_cases hv : inn v
      · exfalso
        obtain ⟨e, he, hve⟩ := hv
        obtain ⟨hvP, hvs, -⟩ := (mem_innerVerts_iff (hPn e he)).1 hve
        obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvP
        have hi0 : i ≠ 0 := by
          rintro rfl; apply hvs
          rw [StartsAt, List.head?_eq_getElem?, List.getElem?_eq_getElem hi, hvi]
        have harc : ((P e)[i - 1], v) ∈ listArcs (P e) :=
          Paper.Lib.Stage3b2.mem_listArcs_iff.2 ⟨i - 1, by omega, rfl, by
            rw [← hvi]; congr 1; omega⟩
        exact hnoA _ ((hmemA _).2 ⟨e, he, harc, hve⟩) rfl
      · exact (hρnot v hv).1
  -- the quotient is a copy of `H`
  have hverts : (quotBy S ρ).verts = H.verts.image φ := by
    ext x
    rw [mem_quotBy_verts, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases mem_subdivGraph_verts.1 hy with ⟨z, hz, rfl⟩ | ⟨e, he, hye⟩
      · exact ⟨z, hz, ((hρnot _ (hφnot z hz)).1).symm⟩
      · rcases key1 e he y hye with h | rfl | rfl
        · exact ⟨e.1, (H.arcs_sub e he).1, ((hρin e he y h).1).symm⟩
        · exact ⟨e.1, (H.arcs_sub e he).1, ((hρnot _ (hφnot _ (H.arcs_sub e he).1)).1).symm⟩
        · exact ⟨e.2, (H.arcs_sub e he).2, ((hρnot _ (hφnot _ (H.arcs_sub e he).2)).1).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ z, mem_subdivGraph_verts.2 (Or.inl ⟨z, hz, rfl⟩), (hρnot _ (hφnot z hz)).1⟩
  have harcs : ∀ p q, (p, q) ∈ (quotBy S ρ).arcs ↔ ∃ e ∈ H.arcs, φ e.1 = p ∧ φ e.2 = q := by
    intro p q
    rw [mem_quotBy_arcs]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hxy, h1, h2⟩, hpq⟩
      obtain ⟨e, he, hxye⟩ := mem_subdivGraph_arcs.1 hxy
      have hxy' := (mem_listGraph_arcs.1 hxye).1
      have hρx : ρ x = φ e.1 := by
        by_cases hxi : x ∈ innerVerts (P e)
        · exact (hρin e he x hxi).1
        · rw [htail e he x y hxy' hxi]
          exact (hρnot _ (hφnot _ (H.arcs_sub e he).1)).1
      refine ⟨e, he, hρx ▸ h1, ?_⟩
      have hy := snd_mem_of_mem_listArcs hxy'
      rcases key1 e he y hy with hyi | hy1 | hy2
      · exfalso; apply hpq; rw [← h1, ← h2, hρx, (hρin e he y hyi).1]
      · exfalso
        exact Paper.Lib.Stage3b2.listArcs_snd_ne_head (hPn e he) hxy' (hy1 ▸ (hP e he).2.1)
      · rw [← h2, hy2]
        exact ((hρnot _ (hφnot _ (H.arcs_sub e he).2)).1).symm
    · rintro ⟨e, he, rfl, rfl⟩
      refine ⟨?_, hφne e he⟩
      have hend := (hP e he).2.2
      have hdecomp := EndsAt.eq_dropLast_append hend
      have hdl : (P e).dropLast ≠ [] := by
        intro h0
        rw [h0, List.nil_append] at hdecomp
        have hs := (hP e he).2.1
        rw [hdecomp] at hs
        simp [StartsAt] at hs
        exact hφne e he hs.symm
      obtain ⟨x, hx⟩ := exists_endsAt hdl
      have harc : (x, φ e.2) ∈ listArcs (P e) := by
        rw [hdecomp, mem_listArcs_append]
        exact Or.inr (Or.inr ⟨hx, rfl⟩)
      refine ⟨(x, φ e.2), mem_subdivGraph_arcs.2 ⟨e, he, mem_listGraph_arcs.2
        ⟨harc, ne_of_mem_listArcs_of_nodup (hPn e he) harc⟩⟩, ?_, ?_⟩
      · by_cases hxi : x ∈ innerVerts (P e)
        · exact (hρin e he x hxi).1
        · simp only
          rw [htail e he x _ harc hxi]
          exact (hρnot _ (hφnot _ (H.arcs_sub e he).1)).1
      · exact (hρnot _ (hφnot _ (H.arcs_sub e he).2)).1
  refine ⟨?_, quotBy S ρ, hBC, Function.invFunOn φ H.verts, ?_, ?_⟩
  · refine ⟨fun x hx => ?_, fun f hf => ?_⟩
    · rcases mem_subdivGraph_verts.1 hx with ⟨z, hz, rfl⟩ | ⟨e, he, hxe⟩
      · exact hφD z hz
      · exact IsPath.mem_verts (hP e he).1 hxe
    · obtain ⟨e, he, hfe⟩ := mem_subdivGraph_arcs.1 hf
      exact IsPath.mem_arcs (hP e he).1 (mem_listGraph_arcs.1 hfe).1
  · rw [hverts, Finset.coe_image]
    have hb := hinj.bijOn_image
    exact Set.BijOn.symm hb.invOn_invFunOn.symm hb
  · intro a ha b hb
    rw [hverts, Finset.mem_image] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    rw [hinj.leftInvOn_invFunOn ha', hinj.leftInvOn_invFunOn hb', harcs]
    constructor
    · rintro ⟨e, he, h1, h2⟩
      have e1 := hinj (H.arcs_sub e he).1 ha' h1
      have e2 := hinj (H.arcs_sub e he).2 hb' h2
      rw [← e1, ← e2]; exact he
    · intro h'; exact ⟨(a', b'), h', rfl, rfl⟩

/-- A digraph `D` that contains a subdivision of `H` contains `H` as a butterfly minor: in the
subgraph formed by the subdivision, every subdivision vertex has in-degree and out-degree one, and
suppressing these vertices (butterfly contracting the arc that enters each of them) gives a copy of
`H`. (The target type must be non-empty, since an isomorphism is a map into it.) -/
theorem isButterflyMinor_of_hasSubdivision [Nonempty W] {H : Digraph W} {D : Digraph V}
    (h : HasSubdivision H D) : IsButterflyMinor H D := by
  obtain ⟨φ, P, hinj, hφD, hP, hdisj, hφin⟩ := h
  obtain ⟨hS, G, hG, hiso⟩ := subdivGraph_contracts φ P hinj hφD hP hdisj hφin
  exact ⟨_, G, hS, hG, hiso⟩

/-- A digraph that is itself a subdivision of `H` (`IsSubdivisionOf`) is the subgraph formed by the
subdivision. -/
theorem eq_subdivGraph {H : Digraph W} {D : Digraph V} {φ : W → V} {P : W × W → List V}
    (hv : D.verts = H.verts.image φ ∪ H.arcs.biUnion (fun e => (P e).toFinset))
    (ha : D.arcs = H.arcs.biUnion (fun e => (listGraph (P e)).arcs)) : D = subdivGraph H φ P := by
  apply Paper.Lib.Digraph.ext'
  · ext x
    rw [mem_subdivGraph_verts, hv, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    simp only [List.mem_toFinset]
  · ext f
    rw [mem_subdivGraph_arcs, ha, Finset.mem_biUnion]

/-- A digraph that is a subdivision of `H` butterfly contracts (without deletions) to a copy of `H`:
suppressing the subdivision vertices. -/
theorem contracts_of_isSubdivisionOf [Nonempty W] {H : Digraph W} {D : Digraph V}
    (h : IsSubdivisionOf H D) : ∃ G : Digraph V, ButterflyContracts D G ∧ IsIso G H := by
  obtain ⟨φ, P, hinj, hφD, hP, hdisj, hφin, hv, ha⟩ := h
  obtain ⟨-, G, hG, hiso⟩ := subdivGraph_contracts φ P hinj hφD hP hdisj hφin
  rw [eq_subdivGraph hv ha]
  exact ⟨G, hG, hiso⟩

/-- A subdivision of `H` contains a subdivision of `H` (forgetting that there is nothing else). -/
theorem IsSubdivisionOf.hasSubdivision {H : Digraph W} {D : Digraph V} (h : IsSubdivisionOf H D) :
    HasSubdivision H D := by
  obtain ⟨φ, P, hinj, hφD, hP, hdisj, hφin, -, -⟩ := h
  exact ⟨φ, P, hinj, hφD, hP, hdisj, hφin⟩

end Subdiv

/-! ### Subpaths and the ordinary grid -/

section Grid

variable {V : Type} [DecidableEq V]

/-- The inner vertices of a subpath `L[a,b]` (with `a` preceding `b`) are the vertices strictly
between `a` and `b`. -/
theorem mem_innerVerts_subpath (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {L : List V}
    (hL : L.Nodup) {a b w : V} (hab : Precedes L a b) :
    w ∈ innerVerts (subpath L a b) ↔ Precedes L a w ∧ Precedes L w b := by
  have ha := Precedes.mem_left hab
  have hsub : (subpath L a b).Nodup := (subpath_sublist L a b).nodup hL
  rw [mem_innerVerts_iff hsub, mem_subpath_iff_precedes hL ha (Or.inr hab)]
  have hs := startsAt_subpath' hC hL ha (Or.inr hab)
  have he := endsAt_subpath' hC hL ha (Or.inr hab)
  constructor
  · rintro ⟨hw, hws, hwe⟩
    rcases hw with rfl | rfl | h
    · exact absurd hs hws
    · exact absurd he hwe
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr (Or.inr ⟨h1, h2⟩), fun h' => h1.1 (StartsAt.unique hs h'),
      fun h' => h2.1 (EndsAt.unique h' he)⟩

end Grid

/-- The arcs of the ordinary grid with return arcs. -/
theorem mem_ordGrid_arcs_cases {K q : ℕ} {π : ℕ → ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)}
    (he : e ∈ (ordGrid K q π).arcs) :
    (∃ r h, 1 ≤ r ∧ r ≤ K ∧ 1 ≤ h ∧ h < K ∧ e = ((r, h), (r, h + 1))) ∨
    (∃ r h, 1 ≤ r ∧ r < K ∧ 1 ≤ h ∧ h ≤ K ∧ e = ((r, h), (r + 1, h))) ∨
    (∃ x, x ∈ retRows K q ∧ 1 ≤ π x ∧ π x ≤ K ∧ e = ((x, K), (π x, 1))) := by
  simp only [ordGrid, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_Icc] at he
  obtain ⟨(((⟨⟨r, h⟩, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩ | ⟨⟨r, h⟩, ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, rfl⟩) |
    ⟨x, hx, rfl⟩)), -, h6, -⟩ := he
  · exact Or.inl ⟨r, h, h1, h2, h3, h5, rfl⟩
  · exact Or.inr (Or.inl ⟨r, h, h1, h5, h3, h4, rfl⟩)
  · exact Or.inr (Or.inr ⟨x, by simp only [retRows, Finset.mem_filter, Finset.mem_Icc]; exact hx,
      h6.1.1, h6.1.2, rfl⟩)

/-! ### Transport of a grid along a quotient map -/

section PathDigraph

variable {V : Type} [DecidableEq V]

/-- No arc of a list without repetitions enters its first entry. -/
theorem not_mem_listArcs_head {a : V} {t : List V} (h : (a :: t).Nodup) {w : V} :
    (w, a) ∉ listArcs (a :: t) := by
  intro he
  rcases t with _ | ⟨c, t⟩
  · simp at he
  · rw [listArcs_cons_cons, List.mem_cons] at he
    rcases he with he | he
    · simp only [Prod.mk.injEq] at he
      exact (List.nodup_cons.1 h).1 (he.2 ▸ List.mem_cons_self)
    · exact (List.nodup_cons.1 h).1 (snd_mem_of_mem_listArcs he)

/-- Every entry of a list without repetitions other than the first one is entered by an arc traversed by
the list (from a different entry). -/
theorem exists_arc_into {a v : V} {t : List V} (h : (a :: t).Nodup) (hv : v ∈ a :: t) (hva : v ≠ a) :
    ∃ w, (w, v) ∈ listArcs (a :: t) ∧ w ≠ v := by
  induction t generalizing a with
  | nil => simp at hv; exact absurd hv hva
  | cons c t ih =>
    rw [listArcs_cons_cons]
    by_cases hvc : v = c
    · subst hvc
      exact ⟨a, List.mem_cons_self, Ne.symm hva⟩
    · have hv' : v ∈ c :: t := by
        rcases List.mem_cons.1 hv with h' | h'
        · exact absurd h' hva
        · exact h'
      obtain ⟨w, hw, hwv⟩ := ih (List.nodup_cons.1 h).2 hv' hvc
      exact ⟨w, List.mem_cons_of_mem _ hw, hwv⟩

/-- The arcs traversed by the tail of a list without repetitions are those traversed by the list that do
not leave its first entry. -/
theorem mem_listArcs_tail_iff {a : V} {t : List V} (h : (a :: t).Nodup) {e : V × V} :
    e ∈ listArcs t ↔ e ∈ listArcs (a :: t) ∧ e.1 ≠ a := by
  rcases t with _ | ⟨c, t⟩
  · simp
  · rw [listArcs_cons_cons, List.mem_cons]
    constructor
    · intro he
      refine ⟨Or.inr he, fun h1 => (List.nodup_cons.1 h).1 (h1 ▸ fst_mem_of_mem_listArcs he)⟩
    · rintro ⟨he | he, h1⟩
      · exact absurd (by rw [he]) h1
      · exact he

/-- A list without repetitions is determined by the digraph `listGraph` that it forms: two such lists with
the same digraph are equal. This is a fact about the encoding of paths as lists (the paper regards a path
as the subgraph formed by its vertices and arcs, line 3226, and passes freely between the two), not a claim
of the paper: the first entry is the only vertex that no arc enters, and the rest follows by induction. It
is used to read a subpath off the claim `def_s3_grid.cell_subpath`, which describes the common path of a
row and a column as a digraph. -/
theorem eq_of_listGraph_eq : ∀ {L₁ L₂ : List V}, L₁.Nodup → L₂.Nodup →
    listGraph L₁ = listGraph L₂ → L₁ = L₂
  | [], L₂, _, _, h => by
    have := congrArg Digraph.verts h
    simp only [listGraph_verts, List.toFinset_nil] at this
    exact (List.toFinset_eq_empty_iff _).1 this.symm |>.symm
  | a :: t₁, [], _, _, h => by
    have := congrArg Digraph.verts h
    simp at this
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    have hV := congrArg Digraph.verts h
    have hA := congrArg Digraph.arcs h
    simp only [listGraph_verts] at hV
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ b :: t₂ := by
        rw [← List.mem_toFinset, ← hV]; simp
      obtain ⟨w, hw, hwa⟩ := exists_arc_into h₂ ha hne
      have : (w, a) ∈ (listGraph (b :: t₂)).arcs := mem_listGraph_arcs.2 ⟨hw, hwa⟩
      rw [← hA] at this
      exact not_mem_listArcs_head h₁ (mem_listGraph_arcs.1 this).1
    subst hab
    have ht : listGraph t₁ = listGraph t₂ := by
      apply Digraph.ext'
      · simp only [listGraph_verts]
        have e1 : t₁.toFinset = (a :: t₁).toFinset.erase a := by
          rw [List.toFinset_cons, Finset.erase_insert (by simpa using (List.nodup_cons.1 h₁).1)]
        have e2 : t₂.toFinset = (a :: t₂).toFinset.erase a := by
          rw [List.toFinset_cons, Finset.erase_insert (by simpa using (List.nodup_cons.1 h₂).1)]
        rw [e1, e2, hV]
      · ext e
        rw [mem_listGraph_arcs, mem_listGraph_arcs, mem_listArcs_tail_iff h₁, mem_listArcs_tail_iff h₂]
        have h1 : e ∈ listArcs (a :: t₁) ∧ e.1 ≠ e.2 ↔ e ∈ listArcs (a :: t₂) ∧ e.1 ≠ e.2 := by
          rw [← mem_listGraph_arcs, ← mem_listGraph_arcs, hA]
        tauto
    rw [eq_of_listGraph_eq (List.nodup_cons.1 h₁).2 (List.nodup_cons.1 h₂).2 ht]

end PathDigraph

section Transport

variable {V : Type} [DecidableEq V]

theorem dstut_eq_self : ∀ {l : List V}, l.Nodup → dstut l = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    have hab : a ≠ b := by intro hab; subst hab; simp at h
    simp only [dstut_cons_cons, hab, ↓reduceIte, dstut_eq_self h.of_cons]

theorem innerVerts_map {W : Type} [DecidableEq W] (f : V → W) (l : List V) :
    innerVerts (l.map f) = (innerVerts l).image f := by
  unfold innerVerts
  ext x
  simp only [List.drop_one, List.mem_toFinset, Finset.mem_image]
  rw [← List.map_tail, ← List.map_dropLast, List.mem_map]

theorem isIso_refl (G : Digraph V) : IsIso G G :=
  ⟨id, Set.bijOn_id _, fun _ _ _ _ => Iff.rfl⟩

/-- Two lists with exactly one common vertex `c` meet in the trivial path `c`. -/
theorem isPathDigraph_inter_of_singleton {L₁ L₂ : List V} {c : V}
    (h : L₁.toFinset ∩ L₂.toFinset = {c}) : IsPathDigraph ((listGraph L₁).inter (listGraph L₂)) := by
  refine ⟨[c], by simp, List.nodup_singleton c, ?_⟩
  apply Paper.Lib.Digraph.ext'
  · simp only [listGraph_verts, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    exact h.symm
  · ext ⟨a, b⟩
    simp only [Digraph.inter, Finset.mem_inter]
    constructor
    · intro hab
      simp [listGraph, listArcs] at hab
    · rintro ⟨h1, h2⟩
      exfalso
      have ha : a ∈ L₁.toFinset ∩ L₂.toFinset :=
        Finset.mem_inter.2 ⟨(listGraph L₁).arcs_sub _ h1 |>.1, (listGraph L₂).arcs_sub _ h2 |>.1⟩
      have hb : b ∈ L₁.toFinset ∩ L₂.toFinset :=
        Finset.mem_inter.2 ⟨(listGraph L₁).arcs_sub _ h1 |>.2, (listGraph L₂).arcs_sub _ h2 |>.2⟩
      rw [h, Finset.mem_singleton] at ha hb
      exact (listGraph L₁).loopless _ h1 (ha.trans hb.symm)


theorem mem_lastRowEnds {K q : ℕ} {U : ℕ → List V} {v : V} :
    v ∈ lastRowEnds K q U ↔ ∃ x ∈ retRows K q, (U x).getLast? = some v := by
  simp [lastRowEnds]

theorem mem_firstRowStarts {q : ℕ} {U : ℕ → List V} {v : V} :
    v ∈ firstRowStarts q U ↔ ∃ x ∈ Finset.Icc 1 q, (U x).head? = some v := by
  simp [firstRowStarts]

/-- Transport of a grid with a return linkage along a quotient map `ρ` that maps every row into
itself, fixes the vertices outside the rows, has contiguous images along the rows and the columns,
and maps all common vertices of `U_x` and `Z_y` to one vertex `c' x y` (distinct for distinct
columns): the lists of the images form, in the quotient digraph, a grid in which every row meets
every column in exactly one vertex, with a return linkage of the same pairing. -/
theorem transport_grid (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    {K q : ℕ} {F : Digraph V} {U Z : ℕ → List V} {R : Finset (List V)}
    {π : ℕ → ℕ} (ρ : V → V) (c' : ℕ → ℕ → V) (hK1 : 1 ≤ K) (hqK : 2 * q < K)
    (hUp : ∀ x ∈ Finset.Icc 1 K, IsPath F (U x))
    (hUd : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x ≠ x' →
      Disjoint (U x).toFinset (U x').toFinset)
    (hZp : ∀ y ∈ Finset.Icc 1 K, IsPath F (Z y))
    (hZd : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' →
      Disjoint (Z y).toFinset (Z y').toFinset)
    (hW2 : ∀ x ∈ Finset.Icc 1 K, ∀ y y', 1 ≤ y → y < y' → y' ≤ K →
      ∃ w w', w ∈ U x ∧ w ∈ Z y ∧ w' ∈ U x ∧ w' ∈ Z y' ∧ Precedes (U x) w w')
    (hW3 : ∀ y ∈ Finset.Icc 1 K, ∀ x x', 1 ≤ x → x < x' → x' ≤ K →
      ∃ w w', w ∈ U x ∧ w ∈ Z y ∧ w' ∈ U x' ∧ w' ∈ Z y ∧ Precedes (Z y) w w')
    (hZends : ∀ y ∈ Finset.Icc 1 K, (∃ v ∈ U 1, StartsAt (Z y) v) ∧ ∃ v ∈ U K, EndsAt (Z y) v)
    (hR : IsXYLinkage F (lastRowEnds K q U) (firstRowStarts q U) R) (hRc : R.card = q)
    (hRint : ∀ Q ∈ R, InternallyDisjoint Q (gridUnion K U Z))
    (hπ : IsRetPairing K q U R π)
    (hρU : ∀ x ∈ Finset.Icc 1 K, ∀ v ∈ U x, ρ v ∈ U x)
    (hρid : ∀ v, (∀ x ∈ Finset.Icc 1 K, v ∉ U x) → ρ v = v)
    (hcU : ∀ x ∈ Finset.Icc 1 K, Contig ((U x).map ρ))
    (hcZ : ∀ y ∈ Finset.Icc 1 K, Contig ((Z y).map ρ))
    (hc' : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ Z y → ρ w = c' x y)
    (hcex : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∃ w, w ∈ U x ∧ w ∈ Z y)
    (hcne : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y ≠ y' →
      c' x y ≠ c' x y') :
    IsCloseGridInput (quotBy F ρ) K q (fun x => qlist ρ (U x)) (fun y => qlist ρ (Z y))
        (R.image (qlist ρ)) ∧
      IsCrossingForm K (fun x => qlist ρ (U x)) (fun y => qlist ρ (Z y)) ∧
      IsRetPairing K q (fun x => qlist ρ (U x)) (R.image (qlist ρ)) π ∧
      (∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
        (qlist ρ (U x)).toFinset ∩ (qlist ρ (Z y)).toFinset = {c' x y}) := by
  classical
  have rowEq : ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, ∀ w, w ∈ U x → w ∈ U x' → x = x' := by
    intro x hx x' hx' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hUd x hx x' hx' hne) (List.mem_toFinset.2 h1)
      (List.mem_toFinset.2 h2)
  have colEq : ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, ∀ w, w ∈ Z y → w ∈ Z y' → y = y' := by
    intro y hy y' hy' w h1 h2
    by_contra hne
    exact Finset.disjoint_left.1 (hZd y hy y' hy' hne) (List.mem_toFinset.2 h1)
      (List.mem_toFinset.2 h2)
  -- `ρ v` lies on the row `x` only if `v` does
  have hρback : ∀ x ∈ Finset.Icc 1 K, ∀ v, ρ v ∈ U x → v ∈ U x := by
    intro x hx v hv
    by_cases hon : ∃ x'' ∈ Finset.Icc 1 K, v ∈ U x''
    · obtain ⟨x'', hx'', hvx⟩ := hon
      rwa [rowEq x hx x'' hx'' _ hv (hρU x'' hx'' v hvx)]
    · push Not at hon
      rwa [hρid v hon] at hv
  have hc'U : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, c' x y ∈ U x := by
    intro x hx y hy
    obtain ⟨w, hwU, hwZ⟩ := hcex x hx y hy
    rw [← hc' x hx y hy w hwU hwZ]; exact hρU x hx w hwU
  have hcross : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
      (qlist ρ (U x)).toFinset ∩ (qlist ρ (Z y)).toFinset = {c' x y} := by
    intro x hx y hy
    ext z
    rw [Finset.mem_inter, toFinset_qlist, toFinset_qlist, Finset.mem_image, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, ⟨w, hw, hwv⟩⟩
      rw [List.mem_toFinset] at hv hw
      have hwU : w ∈ U x := hρback x hx w (hwv ▸ hρU x hx v hv)
      rw [← hwv]; exact hc' x hx y hy w hwU hw
    · rintro rfl
      obtain ⟨w, hwU, hwZ⟩ := hcex x hx y hy
      exact ⟨⟨w, List.mem_toFinset.2 hwU, hc' x hx y hy w hwU hwZ⟩,
        ⟨w, List.mem_toFinset.2 hwZ, hc' x hx y hy w hwU hwZ⟩⟩
  -- the grid union shrinks
  have hgrid_sub : ∀ z ∈ (gridUnion K (fun x => qlist ρ (U x)) (fun y => qlist ρ (Z y))).verts,
      z ∈ (gridUnion K U Z).verts := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨v, hv, rfl⟩ := mem_qlist.1 (List.mem_toFinset.1 hzx)
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 (hρU x hx v hv)⟩)
    · obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨w, hw, rfl⟩ := mem_qlist.1 (List.mem_toFinset.1 hzy)
      by_cases hon : ∃ x ∈ Finset.Icc 1 K, w ∈ U x
      · obtain ⟨x, hx, hwx⟩ := hon
        exact Finset.mem_union_left _
          (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 (hρU x hx w hwx)⟩)
      · push Not at hon
        rw [hρid w hon]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hy, List.mem_toFinset.2 hw⟩)
  -- the return paths
  have hQpath : ∀ Q ∈ R, IsPath F Q := fun Q hQ => hR.1.1 Q hQ
  have hQends : ∀ Q ∈ R, ∃ a b x x'', x ∈ retRows K q ∧ (U x).getLast? = some a ∧ StartsAt Q a ∧
      x'' ∈ Finset.Icc 1 q ∧ (U x'').head? = some b ∧ EndsAt Q b := by
    intro Q hQ
    obtain ⟨⟨a, ha, hQa⟩, ⟨b, hb, hQb⟩⟩ := hR.2 Q hQ
    obtain ⟨x, hx, hxa⟩ := mem_lastRowEnds.1 ha
    obtain ⟨x'', hx'', hxb⟩ := mem_firstRowStarts.1 hb
    exact ⟨a, b, x, x'', hx, hxa, hQa, hx'', hxb, hQb⟩
  have hretK : ∀ x ∈ retRows K q, x ∈ Finset.Icc 1 K := fun x hx => (Finset.mem_filter.1 hx).1
  have hqK' : ∀ x ∈ Finset.Icc 1 q, x ∈ Finset.Icc 1 K := by
    intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  have hretq : ∀ x ∈ retRows K q, ∀ x'' ∈ Finset.Icc 1 q, x ≠ x'' := by
    intro x hx x'' hx''
    simp only [retRows, Finset.mem_filter, Finset.mem_Icc] at hx hx''
    omega
  -- a vertex of a return path on a row is one of its ends
  have hQrow : ∀ Q ∈ R, ∀ v ∈ Q, ∀ x ∈ Finset.Icc 1 K, v ∈ U x → StartsAt Q v ∨ EndsAt Q v := by
    intro Q hQ v hv x hx hvx
    exact (internallyDisjoint_iff (hQpath Q hQ).2).1 (hRint Q hQ) v hv
      (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hvx⟩))
  -- images of two return paths with a common vertex: the paths are equal
  have hQimg : ∀ Q₁ ∈ R, ∀ Q₂ ∈ R, ∀ v₁ ∈ Q₁, ∀ v₂ ∈ Q₂, ρ v₁ = ρ v₂ → Q₁ = Q₂ ∧ v₁ = v₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ v₁ hv₁ v₂ hv₂ hρv
    by_cases hon : ∃ x ∈ Finset.Icc 1 K, v₁ ∈ U x
    · obtain ⟨x, hx, hv₁x⟩ := hon
      have hv₂x : v₂ ∈ U x := hρback x hx v₂ (hρv ▸ hρU x hx v₁ hv₁x)
      obtain ⟨a₁, b₁, y₁, z₁, hy₁, hya₁, hQa₁, hz₁, hzb₁, hQb₁⟩ := hQends Q₁ hQ₁
      obtain ⟨a₂, b₂, y₂, z₂, hy₂, hya₂, hQa₂, hz₂, hzb₂, hQb₂⟩ := hQends Q₂ hQ₂
      have key : ∀ (Q : List V) (a b : V) (y z : ℕ), Q ∈ R → y ∈ retRows K q →
          (U y).getLast? = some a → StartsAt Q a → z ∈ Finset.Icc 1 q → (U z).head? = some b →
          EndsAt Q b → ∀ v ∈ Q, v ∈ U x →
          (v = a ∧ y = x ∧ (U x).getLast? = some v) ∨ (v = b ∧ z = x ∧ (U x).head? = some v) := by
        intro Q a b y z hQ hy hya hQa hz hzb hQb v hv hvx
        rcases hQrow Q hQ v hv x hx hvx with hs | he
        · have hva : v = a := StartsAt.unique hs hQa
          subst hva
          have hyx := rowEq y (hretK y hy) x hx v (List.mem_of_getLast? hya) hvx
          subst hyx
          exact Or.inl ⟨rfl, rfl, hya⟩
        · have hvb : v = b := EndsAt.unique he hQb
          subst hvb
          have hzx := rowEq z (hqK' z hz) x hx v (List.mem_of_mem_head? hzb) hvx
          subst hzx
          exact Or.inr ⟨rfl, rfl, hzb⟩
      have k₁ := key Q₁ a₁ b₁ y₁ z₁ hQ₁ hy₁ hya₁ hQa₁ hz₁ hzb₁ hQb₁ v₁ hv₁ hv₁x
      have k₂ := key Q₂ a₂ b₂ y₂ z₂ hQ₂ hy₂ hya₂ hQa₂ hz₂ hzb₂ hQb₂ v₂ hv₂ hv₂x
      rcases k₁ with ⟨rfl, rfl, h₁⟩ | ⟨rfl, rfl, h₁⟩ <;> rcases k₂ with ⟨rfl, h2, h₂⟩ | ⟨rfl, h2, h₂⟩
      · have : v₁ = v₂ := Option.some_injective _ (h₁.symm.trans h₂)
        subst this
        exact ⟨IsLinkage.eq_of_startsAt hld hR.1 hQ₁ hQ₂ hQa₁ hQa₂, rfl⟩
      · exact absurd h2.symm (hretq _ hy₁ _ hz₂)
      · exact absurd h2 (hretq _ hy₂ _ hz₁)
      · have : v₁ = v₂ := Option.some_injective _ (h₁.symm.trans h₂)
        subst this
        exact ⟨IsLinkage.eq_of_endsAt hld hR.1 hQ₁ hQ₂ hQb₁ hQb₂, rfl⟩
    · push Not at hon
      rw [hρid v₁ hon] at hρv
      have hon₂ : ∀ x ∈ Finset.Icc 1 K, v₂ ∉ U x := by
        intro x hx hv₂x
        exact hon x hx (hρv ▸ hρU x hx v₂ hv₂x)
      rw [hρid v₂ hon₂] at hρv
      subst hρv
      exact ⟨IsLinkage.eq_of_mem hR.1 hQ₁ hQ₂ hv₁ hv₂, rfl⟩
  have hQinj : ∀ Q ∈ R, ∀ v ∈ Q, ∀ w ∈ Q, ρ v = ρ w → v = w :=
    fun Q hQ v hv w hw h => (hQimg Q hQ Q hQ v hv w hw h).2
  have hQnodup : ∀ Q ∈ R, (Q.map ρ).Nodup := fun Q hQ =>
    List.Nodup.map_on (fun v hv w hw h => hQinj Q hQ v hv w hw h) (hQpath Q hQ).2
  have hqQ : ∀ Q ∈ R, qlist ρ Q = Q.map ρ := fun Q hQ => dstut_eq_self (hQnodup Q hQ)
  refine ⟨⟨⟨hK1, ⟨fun x hx => isPath_qlist hps (hUp x hx) (hcU x hx), ?_,
    fun y hy => isPath_qlist hps (hZp y hy) (hcZ y hy), ?_⟩, ?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩,
    ⟨fun x hx y hy => ⟨c' x y, hcross x hx y hy⟩, ?_⟩, ?_, hcross⟩
  · -- rows disjoint
    intro x hx x' hx' hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset] at hz hz'
    obtain ⟨v, hv, rfl⟩ := mem_qlist.1 hz
    obtain ⟨v', hv', hvv⟩ := mem_qlist.1 hz'
    exact hne (rowEq x hx x' hx' _ (hρU x hx v hv) (hvv ▸ hρU x' hx' v' hv'))
  · -- columns disjoint
    intro y hy y' hy' hne
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset] at hz hz'
    obtain ⟨w, hw, rfl⟩ := mem_qlist.1 hz
    obtain ⟨w', hw', hww⟩ := mem_qlist.1 hz'
    by_cases hon : ∃ x ∈ Finset.Icc 1 K, w ∈ U x
    · obtain ⟨x, hx, hwx⟩ := hon
      have hw'x : w' ∈ U x := hρback x hx w' (hww ▸ hρU x hx w hwx)
      exact hcne x hx y hy y' hy' hne
        ((hc' x hx y hy w hwx hw).symm.trans (hww ▸ hc' x hx y' hy' w' hw'x hw'))
    · push Not at hon
      have hon' : ∀ x ∈ Finset.Icc 1 K, w' ∉ U x := by
        intro x hx hw'x
        exact hon x hx (hρback x hx w (hww ▸ hρU x hx w' hw'x))
      rw [hρid w hon, hρid w' hon'] at hww
      subst hww
      exact hne (colEq y hy y' hy' _ hw hw')
  · -- (W1)
    intro x hx y hy
    exact isPathDigraph_inter_of_singleton (hcross x hx y hy)
  · -- (W2)
    intro x hx y y' h1 h2 h3
    have hy : y ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hy' : y' ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, h3⟩
    have hc1 : (qlist ρ (Z y)).toFinset ∩ (qlist ρ (U x)).toFinset = {c' x y} := by
      rw [Finset.inter_comm]; exact hcross x hx y hy
    have hc2 : (qlist ρ (Z y')).toFinset ∩ (qlist ρ (U x)).toFinset = {c' x y'} := by
      rw [Finset.inter_comm]; exact hcross x hx y' hy'
    refine ⟨isPathDigraph_inter_of_singleton hc1, isPathDigraph_inter_of_singleton hc2, ?_, ?_⟩
    · show Disjoint ((qlist ρ (Z y)).toFinset ∩ (qlist ρ (U x)).toFinset)
        ((qlist ρ (Z y')).toFinset ∩ (qlist ρ (U x)).toFinset)
      rw [hc1, hc2, Finset.disjoint_singleton]
      exact hcne x hx y hy y' hy' (by omega)
    · intro u hu hux v hv hvx
      have hu' : u = c' x y := by
        have : u ∈ (qlist ρ (Z y)).toFinset ∩ (qlist ρ (U x)).toFinset :=
          Finset.mem_inter.2 ⟨hu, List.mem_toFinset.2 hux⟩
        rwa [hc1, Finset.mem_singleton] at this
      have hv' : v = c' x y' := by
        have : v ∈ (qlist ρ (Z y')).toFinset ∩ (qlist ρ (U x)).toFinset :=
          Finset.mem_inter.2 ⟨hv, List.mem_toFinset.2 hvx⟩
        rwa [hc2, Finset.mem_singleton] at this
      subst hu' hv'
      obtain ⟨w, w', hwU, hwZ, hw'U, hw'Z, hp⟩ := hW2 x hx y y' h1 h2 h3
      rw [← hc' x hx y hy w hwU hwZ, ← hc' x hx y' hy' w' hw'U hw'Z]
      refine precedes_qlist ?_ hp
      rw [hc' x hx y hy w hwU hwZ, hc' x hx y' hy' w' hw'U hw'Z]
      exact hcne x hx y hy y' hy' (by omega)
  · -- (W3)
    intro y hy x x' h1 h2 h3
    have hx : x ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨h1, by omega⟩
    have hx' : x' ∈ Finset.Icc 1 K := Finset.mem_Icc.2 ⟨by omega, h3⟩
    have hc1 := hcross x hx y hy
    have hc2 := hcross x' hx' y hy
    have hne : c' x y ≠ c' x' y := by
      intro h; exact (show x ≠ x' by omega) (rowEq x hx x' hx' _ (hc'U x hx y hy) (h ▸ hc'U x' hx' y hy))
    refine ⟨isPathDigraph_inter_of_singleton hc1, isPathDigraph_inter_of_singleton hc2, ?_, ?_⟩
    · show Disjoint ((qlist ρ (U x)).toFinset ∩ (qlist ρ (Z y)).toFinset)
        ((qlist ρ (U x')).toFinset ∩ (qlist ρ (Z y)).toFinset)
      rw [hc1, hc2, Finset.disjoint_singleton]
      exact hne
    · intro u hu huy v hv hvy
      have hu' : u = c' x y := by
        have : u ∈ (qlist ρ (U x)).toFinset ∩ (qlist ρ (Z y)).toFinset :=
          Finset.mem_inter.2 ⟨hu, List.mem_toFinset.2 huy⟩
        rwa [hc1, Finset.mem_singleton] at this
      have hv' : v = c' x' y := by
        have : v ∈ (qlist ρ (U x')).toFinset ∩ (qlist ρ (Z y)).toFinset :=
          Finset.mem_inter.2 ⟨hv, List.mem_toFinset.2 hvy⟩
        rwa [hc2, Finset.mem_singleton] at this
      subst hu' hv'
      obtain ⟨w, w', hwU, hwZ, hw'U, hw'Z, hp⟩ := hW3 y hy x x' h1 h2 h3
      rw [← hc' x hx y hy w hwU hwZ, ← hc' x' hx' y hy w' hw'U hw'Z]
      refine precedes_qlist ?_ hp
      rw [hc' x hx y hy w hwU hwZ, hc' x' hx' y hy w' hw'U hw'Z]
      exact hne
  · -- the new return paths are paths
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    exact isPath_qlist hps (hQpath Q hQ)
      (contig_map_of_injOn (hQpath Q hQ).2 (fun v hv w hw h => hQinj Q hQ v hv w hw h))
  · -- pairwise disjoint
    intro Q₁' hQ₁' Q₂' hQ₂' hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₁')
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₂')
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset] at hz hz'
    obtain ⟨v₁, hv₁, rfl⟩ := mem_qlist.1 hz
    obtain ⟨v₂, hv₂, hvv⟩ := mem_qlist.1 hz'
    have := (hQimg Q₁ hQ₁ Q₂ hQ₂ v₁ hv₁ v₂ hv₂ hvv.symm).1
    subst this
    exact hne rfl
  · -- ends of the new return paths
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    obtain ⟨a, b, x, x'', hx, hxa, hQa, hx'', hxb, hQb⟩ := hQends Q hQ
    refine ⟨⟨ρ a, mem_lastRowEnds.2 ⟨x, hx, ?_⟩, ?_⟩, ⟨ρ b, mem_firstRowStarts.2 ⟨x'', hx'', ?_⟩, ?_⟩⟩
    · rw [getLast?_qlist, hxa]; rfl
    · rw [StartsAt, head?_qlist, hQa]; rfl
    · rw [head?_qlist, hxb]; rfl
    · rw [EndsAt, getLast?_qlist, hQb]; rfl
  · -- order
    rw [Finset.card_image_of_injOn, hRc]
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (IsPath.ne_nil (hQpath Q₁ hQ₁))
    have hv' : ρ v ∈ qlist ρ Q₂ := by
      have : ρ v ∈ qlist ρ Q₁ := mem_qlist.2 ⟨v, hv, rfl⟩
      rwa [heq] at this
    obtain ⟨w, hw, hwv⟩ := mem_qlist.1 hv'
    exact (hQimg Q₁ hQ₁ Q₂ hQ₂ v hv w hw hwv.symm).1
  · -- internally disjoint
    intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hQ'
    rw [InternallyDisjoint, hqQ Q hQ, innerVerts_map, Finset.disjoint_left]
    intro z hz hzg
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
    have hvg : v ∉ (gridUnion K U Z).verts := Finset.disjoint_left.1 (hRint Q hQ) hv
    have hon : ∀ x ∈ Finset.Icc 1 K, v ∉ U x := fun x hx hvx =>
      hvg (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx, List.mem_toFinset.2 hvx⟩))
    rw [hρid v hon] at hzg
    exact hvg (hgrid_sub v hzg)
  · -- columns start on the first row and end on the last row
    intro y hy
    obtain ⟨⟨v, hv1, hvs⟩, ⟨v', hvK, hve⟩⟩ := hZends y hy
    refine ⟨⟨ρ v, mem_qlist.2 ⟨v, hv1, rfl⟩, ?_⟩, ⟨ρ v', mem_qlist.2 ⟨v', hvK, rfl⟩, ?_⟩⟩
    · rw [StartsAt, head?_qlist, hvs]; rfl
    · rw [EndsAt, getLast?_qlist, hve]; rfl
  · -- the pairing
    intro x hx
    obtain ⟨hπx, Q, hQ, hQh, hQl⟩ := hπ x hx
    refine ⟨hπx, qlist ρ Q, Finset.mem_image.2 ⟨Q, hQ, rfl⟩, ?_, ?_⟩
    · rw [head?_qlist, getLast?_qlist, hQh]
    · rw [getLast?_qlist, head?_qlist, hQl]

end Transport

/-! ### Arcs of rows and of the union -/

section RowLemmas

variable {V : Type} [DecidableEq V]

/-- The arcs of the union of a grid and of return paths. -/
theorem mem_retUnion_arcs {K : ℕ} {U Z : ℕ → List V} {R : Finset (List V)} {f : V × V}
    (hf : f ∈ (retUnion K U Z R).arcs) :
    (∃ x ∈ Finset.Icc 1 K, f ∈ listArcs (U x)) ∨ (∃ y ∈ Finset.Icc 1 K, f ∈ listArcs (Z y)) ∨
      (∃ Q ∈ R, f ∈ listArcs Q) := by
  rcases Finset.mem_union.1 hf with hf | hf
  · rcases Finset.mem_union.1 hf with hf | hf
    · obtain ⟨x, hx, hfx⟩ := Finset.mem_biUnion.1 hf
      exact Or.inl ⟨x, hx, (mem_listGraph_arcs.1 hfx).1⟩
    · obtain ⟨y, hy, hfy⟩ := Finset.mem_biUnion.1 hf
      exact Or.inr (Or.inl ⟨y, hy, (mem_listGraph_arcs.1 hfy).1⟩)
  · obtain ⟨Q, hQ, hfQ⟩ := Finset.mem_biUnion.1 hf
    exact Or.inr (Or.inr ⟨Q, hQ, (mem_listGraph_arcs.1 hfQ).1⟩)

/-- An arc of a row is an arc of the union. -/
theorem mem_retUnion_arcs_of_row {K : ℕ} {U Z : ℕ → List V} {R : Finset (List V)} {x : ℕ}
    (hx : x ∈ Finset.Icc 1 K) (hn : (U x).Nodup) {f : V × V} (hf : f ∈ listArcs (U x)) :
    f ∈ (retUnion K U Z R).arcs :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨x, hx,
    mem_listGraph_arcs.2 ⟨hf, ne_of_mem_listArcs_of_nodup hn hf⟩⟩))

/-- The positions of the ends of an arc of a list without repetitions. -/
theorem idxOf_of_mem_listArcs {L : List V} (hL : L.Nodup) {e : V × V} (he : e ∈ listArcs L) :
    ∃ i, ∃ h : i + 1 < L.length, L[i] = e.1 ∧ L[i + 1] = e.2 ∧ L.idxOf e.1 = i ∧
      L.idxOf e.2 = i + 1 := by
  obtain ⟨i, hi, h1, h2⟩ := Paper.Lib.Stage3b2.mem_listArcs_iff.1 he
  refine ⟨i, hi, h1, h2, ?_, ?_⟩
  · rw [← h1, List.Nodup.idxOf_getElem hL]
  · rw [← h2, List.Nodup.idxOf_getElem hL]

/-- A vertex of the union of a grid and of return paths lies on a row, on a column or on a return
path. -/
theorem mem_retUnion_verts {K : ℕ} {U Z : ℕ → List V} {R : Finset (List V)} {v : V}
    (hv : v ∈ (retUnion K U Z R).verts) :
    (∃ x ∈ Finset.Icc 1 K, v ∈ U x) ∨ (∃ y ∈ Finset.Icc 1 K, v ∈ Z y) ∨ (∃ Q ∈ R, v ∈ Q) := by
  rcases Finset.mem_union.1 hv with hv | hv
  · rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.1 hv
      exact Or.inl ⟨x, hx, mem_listGraph_verts.1 hvx⟩
    · obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.1 hv
      exact Or.inr (Or.inl ⟨y, hy, mem_listGraph_verts.1 hvy⟩)
  · obtain ⟨Q, hQ, hvQ⟩ := Finset.mem_biUnion.1 hv
    exact Or.inr (Or.inr ⟨Q, hQ, mem_listGraph_verts.1 hvQ⟩)

/-- Integer bookkeeping for covering a list by consecutive segments: if `f 1 = 0` and `f K = n`, every
`t ≤ n` lies between `f h` and `f (h+1)` for some `1 ≤ h < K`. -/
theorem seg_cover_vert (f : ℕ → ℕ) {K n t : ℕ} (hK : 2 ≤ K) (h1 : f 1 = 0) (hKn : f K = n)
    (ht : t ≤ n) : ∃ h, 1 ≤ h ∧ h < K ∧ f h ≤ t ∧ t ≤ f (h + 1) := by
  classical
  have hex : ∃ h, t ≤ f (h + 1) := ⟨K - 1, by rw [show K - 1 + 1 = K by omega, hKn]; exact ht⟩
  have hspec : t ≤ f (Nat.find hex + 1) := Nat.find_spec hex
  have hle : Nat.find hex ≤ K - 1 :=
    Nat.find_min' hex (by rw [show K - 1 + 1 = K by omega, hKn]; exact ht)
  by_cases h0 : Nat.find hex = 0
  · rw [h0, h1] at hspec
    refine ⟨1, le_rfl, by omega, by rw [h1]; omega, by omega⟩
  · have hmin : ¬ t ≤ f (Nat.find hex - 1 + 1) := Nat.find_min hex (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact ⟨Nat.find hex, by omega, by omega, by omega, hspec⟩

/-- Integer bookkeeping for covering the arcs of a list by consecutive segments: if `f 1 = 0` and
`f K = n`, for every `t < n` there is `1 ≤ h < K` with `f h ≤ t` and `t + 1 ≤ f (h+1)`. -/
theorem seg_cover_arc (f : ℕ → ℕ) {K n t : ℕ} (hK : 2 ≤ K) (h1 : f 1 = 0) (hKn : f K = n)
    (ht : t < n) : ∃ h, 1 ≤ h ∧ h < K ∧ f h ≤ t ∧ t + 1 ≤ f (h + 1) := by
  classical
  have hex : ∃ h, t < f (h + 1) := ⟨K - 1, by rw [show K - 1 + 1 = K by omega, hKn]; exact ht⟩
  have hspec : t < f (Nat.find hex + 1) := Nat.find_spec hex
  have hle : Nat.find hex ≤ K - 1 :=
    Nat.find_min' hex (by rw [show K - 1 + 1 = K by omega, hKn]; exact ht)
  by_cases h0 : Nat.find hex = 0
  · rw [h0, h1] at hspec; omega
  · have hmin : ¬ t < f (Nat.find hex - 1 + 1) := Nat.find_min hex (by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    exact ⟨Nat.find hex, by omega, by omega, by omega, hspec⟩

/-- Two consecutive entries of a list between the positions of `u` and `v` form an arc of the
subpath `L[u,v]` (index form, for any list). -/
theorem mem_listArcs_subpath {L : List V} {u v : V} {i : ℕ} (hi : i + 1 < L.length)
    (h1 : L.idxOf u ≤ i) (h2 : i + 1 ≤ L.idxOf v) :
    (L[i], L[i + 1]) ∈ listArcs (subpath L u v) := by
  rw [Paper.Lib.Stage3b2.mem_listArcs_iff]
  refine ⟨i - L.idxOf u, ?_, ?_, ?_⟩
  · rw [subpath_def, List.length_take, List.length_drop]; omega
  · simp only [subpath_def, List.getElem_take, List.getElem_drop]; congr 1; omega
  · simp only [subpath_def, List.getElem_take, List.getElem_drop]; congr 1; omega

/-- A list without repetitions from `m 1` to `m K` is covered by its segments `L[m h, m (h+1)]`,
`1 ≤ h < K`: every vertex and every arc of it lies in one of them. -/
theorem list_seg_cover {L : List V} (hL : L.Nodup) (m : ℕ → V) {K : ℕ} (hK : 2 ≤ K)
    (hs : StartsAt L (m 1)) (he : EndsAt L (m K)) :
    (∀ w ∈ L, ∃ h, 1 ≤ h ∧ h < K ∧ w ∈ subpath L (m h) (m (h + 1))) ∧
    (∀ e ∈ listArcs L, ∃ h, 1 ≤ h ∧ h < K ∧ e ∈ listArcs (subpath L (m h) (m (h + 1)))) := by
  have hne : L ≠ [] := by intro h0; rw [h0] at hs; simp [StartsAt] at hs
  have hlen := List.length_pos_of_ne_nil hne
  have h1 : L.idxOf (m 1) = 0 := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hs
    rw [← hs]; exact List.idxOf_cons_self
  have hKl : L.idxOf (m K) = L.length - 1 := by
    rw [EndsAt, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at he
    rw [← Option.some.inj he, List.Nodup.idxOf_getElem hL]
  refine ⟨fun w hw => ?_, fun e hev => ?_⟩
  · obtain ⟨h, hh1, hhK, hf1, hf2⟩ := seg_cover_vert (fun h => L.idxOf (m h)) hK h1 hKl
      (t := L.idxOf w) (by have := List.idxOf_lt_length_of_mem hw; omega)
    exact ⟨h, hh1, hhK, (mem_subpath_iff hL).2 ⟨hw, hf1, hf2⟩⟩
  · obtain ⟨i, hi, he1, he2, -, -⟩ := idxOf_of_mem_listArcs hL hev
    obtain ⟨h, hh1, hhK, hf1, hf2⟩ := seg_cover_arc (fun h => L.idxOf (m h)) hK h1 hKl
      (t := i) (by omega)
    refine ⟨h, hh1, hhK, ?_⟩
    have := mem_listArcs_subpath hi hf1 hf2
    rwa [he1, he2] at this

/-- The arc entering an entry at a positive position. -/
theorem pred_mem_listArcs {L : List V} {i : ℕ} (hi : i < L.length) (h0 : i ≠ 0) :
    (L[i - 1], L[i]) ∈ listArcs L :=
  Paper.Lib.Stage3b2.mem_listArcs_iff.2 ⟨i - 1, by omega, rfl, by congr 1; omega⟩

/-- A map that sends every entry of a list without repetitions to the entry at a position given by
a monotone function has a contiguous image. -/
theorem contig_map_of_index {L : List V} (hL : L.Nodup) {ρ : V → V} (m : ℕ → ℕ)
    (hm : ∀ i j, i ≤ j → m i ≤ m j) (hml : ∀ i, i < L.length → m i < L.length)
    (hρ : ∀ i (hi : i < L.length), ρ L[i] = L[m i]'(hml i hi)) : Contig (L.map ρ) := by
  apply contig_of_getElem
  intro i j k hi hj hk hij hjk he
  simp only [List.length_map] at hi hj hk
  simp only [List.getElem_map, hρ] at he ⊢
  have hik : m i = m k := (List.Nodup.getElem_inj_iff hL).1 he
  have h1 := hm i j hij
  have h2 := hm j k hjk
  have : m j = m i := by omega
  simp only [this]

end RowLemmas

/-! ### Entries between two entries of a subpath -/

section Between

variable {V : Type} [DecidableEq V]

/-- The positions in a list without repetitions of the entries of an infix. -/
theorem idxOf_infix {M L : List V} (hM : M.Nodup) (hLM : L <:+: M) :
    ∃ k, ∀ n (hn : n < L.length), M.idxOf L[n] = n + k := by
  obtain ⟨k, -, hk⟩ := List.infix_iff_getElem?.1 hLM
  refine ⟨k, fun n hn => ?_⟩
  have h := hk n hn
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 h
  rw [← heq, List.Nodup.idxOf_getElem hM]

/-- An entry of an infix `L` of `M` between two entries of a subpath of `M` lies on the subpath. -/
theorem mem_subpath_of_between {M L : List V} (hM : M.Nodup) (hLM : L <:+: M) {a b : V}
    {i j k : ℕ} (hi : i < L.length) (hj : j < L.length) (hk : k < L.length) (hij : i ≤ j)
    (hjk : j ≤ k) (h1 : L[i] ∈ subpath M a b) (h2 : L[k] ∈ subpath M a b) : L[j] ∈ subpath M a b := by
  obtain ⟨s, hs⟩ := idxOf_infix hM hLM
  rw [mem_subpath_iff hM] at h1 h2 ⊢
  rw [hs i hi] at h1
  rw [hs k hk] at h2
  rw [hs j hj]
  exact ⟨hLM.subset (List.getElem_mem _), by omega, by omega⟩

end Between

end Paper.Lib.CloseGridContract
