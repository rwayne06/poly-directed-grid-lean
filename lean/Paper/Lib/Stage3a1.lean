import Paper.Defs.Stage3
import Paper.Defs.PrelimWL
import Paper.Defs.Prelim
import Paper.Lib.Paths
import Paper.Lib.Linkages

/-!
# Helpers for the proofs of Section 13, first part

General facts about lists, paths, subgraph intersections and the definitions of
`Paper.Defs.Stage3` (none of them states a claim of the paper).

Lemmas whose content includes a claim take that claim as an argument and are derived from it:
`listPrefixTo_facts` and `listSuffixFrom_facts` (`Q[st(Q),x]` and `Q[y,en(Q)]` are paths with these
ends), `endsAt_listPrefixTo`, `startsAt_listSuffixFrom` (their ends), `listPrefixTo_isSubgraph` and
`listSuffixFrom_isSubgraph` (they are subgraphs of `Q`) take `sec_prelim_digraphs.subpath_wd`, and so
does `liftPiece_move_facts`, which uses these ends; `temporal_ends` takes the content of `obs_full_linkage` and
`refPathOn_infix` the uniqueness clause of `def_s3_temporal.joins`. The first and last vertices of a
concatenation `Q₁ · Q₂` are part of the well-definedness claim `sec_prelim_digraphs.concat_wd`: the
lemmas that use them take that claim as the argument `hC` and derive them from it (`concat_endpoints`,
`startsAt_append_tail`, `endsAt_append_tail`), namely `startsAt_concatFrom`, `endsAt_concatFrom`,
`mem_listArcs_concatFrom`, `concatFrom_infix`, `piece_infix_concatFrom` (iterated concatenations),
`refPiece_even_spec`, `refPiece_matches`, `refPiece_isAltPieces`, `references_altPieces`,
`startsAt_refUpTo`, `temporal_refs_pieces`, `refPiece_facts`, `ref_piece_cases`, `refPathOn_infix` (the
references as alternating concatenations), `liftPiece_move_facts`, `concat3_facts` and `concat5_facts`. The vertices of a
concatenation (`mem_concatFrom`) and its non-emptiness (`concatFrom_ne_nil`, `refPiece_ne_nil`) are list
facts and are proved without the claim.
-/

namespace Paper.Lib.Stage3a1

open Paper.Defs

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V]

/-! ### Lists -/

/-- Index of an element of a list without repetitions in the reversed list. -/
theorem idxOf_reverse {l : List V} (hl : l.Nodup) {x : V} (hx : x ∈ l) :
    l.reverse.idxOf x = l.length - 1 - l.idxOf x := by
  have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  have hlr : l.length - 1 - l.idxOf x < l.reverse.length := by simp; omega
  have h1 : l.reverse[l.length - 1 - l.idxOf x] = x := by
    rw [List.getElem_reverse]
    have : l.length - 1 - (l.length - 1 - l.idxOf x) = l.idxOf x := by omega
    simp only [this, List.getElem_idxOf]
  have := List.Nodup.idxOf_getElem (List.nodup_reverse.2 hl) _ hlr
  rw [h1] at this; exact this

omit [DecidableEq V] in
/-- Elements of `a.zip b`. -/
theorem mem_zip_iff_getElem {a b : List V} {e : V × V} :
    e ∈ a.zip b ↔ ∃ i, ∃ (ha : i < a.length) (hb : i < b.length), e = (a[i], b[i]) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, lt_min_iff] at hi
    exact ⟨i, hi.1, hi.2, by simp⟩
  · rintro ⟨i, ha, hb, rfl⟩
    exact ⟨i, by simp [ha, hb], by simp⟩

/-- Two members of a list with the same index are equal. -/
theorem eq_of_idxOf_eq' {l : List V} {x y : V} (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have := List.getElem?_idxOf hx
  rw [h, List.getElem?_idxOf hy] at this
  exact (Option.some_injective _ this).symm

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
holds for all lists, and every proof that uses it has `concat_wd` among its hypotheses. -/
theorem concat_endpoints (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {Q₁ Q₂ : List V} {x : V}
    (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) :
    (∀ a, StartsAt Q₁ a → StartsAt (Q₁ ++ Q₂.tail) a) ∧
      ∀ b, EndsAt Q₂ b → EndsAt (Q₁ ++ Q₂.tail) b := by
  have hne₁ : Q₁ ≠ [] := Paper.Lib.EndsAt.ne_nil h₁
  have hne₂ : Q₂ ≠ [] := Paper.Lib.StartsAt.ne_nil h₂
  set n := Q₁.length - 1 with hn
  set T₁ := Q₁.zipIdx 0 with hT₁
  set T₂ := Q₂.zipIdx n with hT₂
  have hT₁e : EndsAt T₁ (x, n) := by
    have hQ := Paper.Lib.EndsAt.eq_dropLast_append h₁
    have hlen : Q₁.dropLast.length = n := by rw [List.length_dropLast]
    rw [hT₁, hQ, List.zipIdx_append, hlen]
    simp [EndsAt]
  have hT₂s : StartsAt T₂ (x, n) := by
    rw [hT₂, Paper.Lib.StartsAt.eq_cons h₂, List.zipIdx_cons]; rfl
  set G : Digraph (V × ℕ) := (listGraph T₁).union (listGraph T₂) with hG
  have hw₁ : IsWalk G T₁ := Paper.Lib.IsWalk.mono (Paper.Lib.isSubgraph_union_left _ _)
    (Paper.Lib.isPath_listGraph_of_nodup (by simpa [hT₁] using hne₁) (nodup_zipIdx _ _)).1
  have hw₂ : IsWalk G T₂ := Paper.Lib.IsWalk.mono (Paper.Lib.isSubgraph_union_right _ _)
    (Paper.Lib.isPath_listGraph_of_nodup (by simpa [hT₂] using hne₂) (nodup_zipIdx _ _)).1
  obtain ⟨-, hs, he⟩ := hC (V × ℕ) G T₁ T₂ (x, n) hw₁ hw₂ hT₁e hT₂s
  have hmap : (concat T₁ T₂).map Prod.fst = Q₁ ++ Q₂.tail := by
    rw [Paper.Lib.concat_eq, List.map_append, List.map_tail, hT₁, hT₂, List.zipIdx_map_fst,
      List.zipIdx_map_fst]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a', ha'⟩ := Paper.Lib.exists_startsAt (show T₁ ≠ [] by simpa [hT₁] using hne₁)
    have hfa : a'.1 = a := by
      have : (T₁.map Prod.fst).head? = some a'.1 := by rw [List.head?_map, ha']; rfl
      rw [hT₁, List.zipIdx_map_fst] at this
      exact Option.some_injective _ (this.symm.trans ha)
    have := hs a' ha'
    unfold StartsAt at this ⊢
    rw [← hmap, List.head?_map, this, ← hfa]; rfl
  · obtain ⟨b', hb'⟩ := Paper.Lib.exists_endsAt (show T₂ ≠ [] by simpa [hT₂] using hne₂)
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

/-- `Q₁ ++ tail Q₂` starts where `Q₁` starts (derived from the claim `sec_prelim_digraphs.concat_wd`, see
`concat_endpoints`, applied to `Q₁` and the list `en(Q₁) :: tail Q₂`, which has the same tail as `Q₂`). -/
theorem startsAt_append_tail (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {Q₁ : List V}
    {a : V} (h : StartsAt Q₁ a) (Q₂ : List V) : StartsAt (Q₁ ++ Q₂.tail) a := by
  obtain ⟨z, hz⟩ := Paper.Lib.exists_endsAt (Paper.Lib.StartsAt.ne_nil h)
  have := (concat_endpoints hC (Q₂ := z :: Q₂.tail) hz rfl).1 a h
  simpa using this

/-! ### Paths as subgraphs -/

omit [DecidableEq V] in
/-- The pairs traversed by a list without repetitions are not loops. -/
theorem fst_ne_snd_of_nodup {Y : List V} (hY : Y.Nodup) {e : V × V} (he : e ∈ listArcs Y) :
    e.1 ≠ e.2 := by
  have hs := (Paper.Lib.mem_listArcs.1 he).sublist
  have hn := hY.sublist hs
  simpa using hn

/-- A non-empty list without repetitions is a path of the subgraph it forms. -/
theorem isPath_listGraph_self {Y : List V} (hne : Y ≠ []) (hY : Y.Nodup) :
    IsPath (listGraph Y) Y := by
  refine ⟨?_, hY⟩
  rw [Paper.Lib.isWalk_iff_listArcs]
  exact ⟨hne, fun v hv => Paper.Lib.mem_listGraph_verts.2 hv,
    fun e he => Paper.Lib.mem_listGraph_arcs.2 ⟨he, fst_ne_snd_of_nodup hY he⟩⟩

/-- A non-empty list without repetitions whose subgraph lies in `H` is a path of `H`. -/
theorem isPath_of_listGraph_isSubgraph {Y : List V} {H : Digraph V} (hne : Y ≠ []) (hY : Y.Nodup)
    (h : (listGraph Y).IsSubgraph H) : IsPath H Y :=
  Paper.Lib.IsPath.mono h (isPath_listGraph_self hne hY)

/-- A path digraph has a vertex. -/
theorem IsPathDigraph.verts_nonempty {H : Digraph V} (h : IsPathDigraph H) : H.verts.Nonempty := by
  obtain ⟨Y, hne, -, rfl⟩ := h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil Y hne
  exact ⟨x, Paper.Lib.mem_listGraph_verts.2 hx⟩

/-- If `Q[u,v]` is not empty, then `u` lies on `Q`. -/
theorem mem_of_subpath_ne_nil {Q : List V} {u v : V} (h : subpath Q u v ≠ []) : u ∈ Q := by
  by_contra hu
  apply h
  rw [subpath, List.idxOf_eq_length_iff.2 hu, List.drop_length, List.take_nil]

/-- The vertex set of a subgraph intersection with a path. -/
theorem inter_listGraph_verts (X : Digraph V) (Q : List V) :
    (X.inter (listGraph Q)).verts = X.verts ∩ Q.toFinset := rfl

/-- A walk from a vertex of `S` to a vertex outside `S` has an arc leaving `S`. -/
theorem exists_arc_leaving {W : Type} {D : Digraph W} {S : Finset W} :
    ∀ {P : List W} {u v : W}, IsWalk D P → StartsAt P u → EndsAt P v → u ∈ S → v ∉ S →
      ∃ a ∈ S, ∃ b, b ∉ S ∧ (a, b) ∈ D.arcs
  | [], _, _, h, _, _, _, _ => absurd rfl h.1
  | [x], u, v, _, hu, hv, huS, hvS => by
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hu
    simp only [EndsAt, List.getLast?_singleton, Option.some.injEq] at hv
    subst hu; subst hv; exact absurd huS hvS
  | x :: y :: rest, u, v, hP, hu, hv, huS, hvS => by
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hu
    subst hu
    have harc : (x, y) ∈ D.arcs := (Paper.Lib.isWalk_cons_cons.1 hP).1
    by_cases hy : y ∈ S
    · exact exists_arc_leaving (Paper.Lib.isWalk_cons_cons.1 hP).2 (by simp [StartsAt])
        ((Paper.Lib.endsAt_cons_of_ne_nil (by simp)).1 hv) hy hvS
    · exact ⟨x, huS, y, hy, harc⟩

/-- Extending a temporal walk through `S_i, …, S_{i+n}` by one wait or move. -/
theorem temporalWalk_extend {p : WLData V} {Rs : Finset (List V)} {i n : ℕ} {X : ℕ → List V}
    {R' : List V} (hX : IsTemporalWalk p Rs i (i + n) X) (hR' : R' ∈ Rs)
    (hstep : R' = X (i + n + 1) ∨ (X (i + n + 1), R') ∈ (auxDigraph (p.S (i + n + 1)) Rs).arcs) :
    IsTemporalWalk p Rs i (i + n + 1) (fun g => if g ≤ i + n + 1 then X g else R') := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · have hg' := Finset.mem_Icc.1 hg
    by_cases h : g ≤ i + n + 1
    · simp only [h, ite_true]; exact hX.1 g (Finset.mem_Icc.2 ⟨hg'.1, h⟩)
    · simp only [h, ite_false]; exact hR'
  · have hg' := Finset.mem_Icc.1 hg
    by_cases h : g + 1 ≤ i + n + 1
    · have h2 : g ≤ i + n + 1 := by omega
      simp only [h, h2, ite_true]; exact hX.2 g (Finset.mem_Icc.2 ⟨hg'.1, by omega⟩)
    · have h2 : g = i + n + 1 := by omega
      subst h2
      simp only [h, le_refl, ite_true, ite_false]
      rcases hstep with h3 | h3
      · exact Or.inl h3
      · exact Or.inr h3

/-- The one-step temporal walk `(R, R')` through `S_i`. -/
theorem temporalWalk_single {p : WLData V} {Rs : Finset (List V)} {i : ℕ} {R R' : List V}
    (hR : R ∈ Rs) (hR' : R' ∈ Rs) (hstep : R' = R ∨ (R, R') ∈ (auxDigraph (p.S i) Rs).arcs) :
    IsTemporalWalk p Rs i i (fun g => if g ≤ i then R else R') := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · by_cases h : g ≤ i
    · simp only [h, ite_true]; exact hR
    · simp only [h, ite_false]; exact hR'
  · have : g = i := by simpa using hg
    subst this
    simp only [le_refl, ite_true, show ¬ (g + 1 ≤ g) by omega, ite_false]
    exact hstep

/-- Membership in `walkReach … (n+1)`. -/
theorem mem_walkReach_succ {p : WLData V} {Rs : Finset (List V)} {i n : ℕ} {R R' : List V} :
    R' ∈ walkReach p Rs i R (n + 1) ↔
      R' ∈ Rs ∧ ∃ X, IsTemporalWalk p Rs i (i + n) X ∧ X i = R ∧ X (i + n + 1) = R' := by
  simp [walkReach]

/-- `walkReach` is a set of references. -/
theorem walkReach_subset {p : WLData V} {Rs : Finset (List V)} {i : ℕ} {R : List V} (hR : R ∈ Rs) :
    ∀ n, walkReach p Rs i R n ⊆ Rs
  | 0 => by simp [walkReach, hR]
  | _ + 1 => fun _ hx => (mem_walkReach_succ.1 hx).1

/-- Elements of a segment lie on the reference. -/
theorem mem_of_mem_refSegment {R : List V} {S : Digraph V} {x : V} (h : x ∈ refSegment R S) :
    x ∈ R := List.mem_of_mem_filter h

/-- Inner vertices of `x :: Q.take (k+1)`: the first `k` entries of `Q`. -/
theorem innerVerts_cons_take {x : V} {Q : List V} {k : ℕ} (hk : k < Q.length) :
    innerVerts (x :: Q.take (k + 1)) = (Q.take k).toFinset := by
  unfold innerVerts
  simp only [List.drop_succ_cons, List.drop_zero]
  rw [List.dropLast_take]
  · congr 1
  · omega

omit [DecidableEq V] in
/-- The pairs traversed by a list, by index. -/
theorem mem_listArcs_iff_getElem' {l : List V} {e : V × V} :
    e ∈ listArcs l ↔ ∃ i, ∃ (h : i + 1 < l.length), e = (l[i], l[i + 1]) := by
  unfold listArcs
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_zip, List.length_tail, lt_min_iff] at hi
    exact ⟨i, by omega, by simp [List.getElem_zip, List.getElem_tail]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp; omega, by simp [List.getElem_zip, List.getElem_tail]⟩

/-- A digraph with one vertex and no arc is a path. -/
theorem isPathDigraph_of_card {H : Digraph V} (h1 : H.verts.card = 1) (h2 : H.arcs = ∅) :
    IsPathDigraph H := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
  refine ⟨[x], by simp, by simp, ?_⟩
  refine Paper.Lib.Digraph.ext' (by simp [hx]) ?_
  rw [h2]; ext e; simp [listGraph, listArcs]

/-- A decidable sufficient condition for `MeetsBefore Q (listGraph A) (listGraph B)`: both
intersections are single vertices `x`, `y`, and `x` comes before `y` on `Q`. -/
abbrev MBCheck (Q A B : List V) : Prop :=
  Q.Nodup ∧ ((listGraph A).inter (listGraph Q)).arcs = ∅ ∧
    ((listGraph B).inter (listGraph Q)).arcs = ∅ ∧
    ∃ x ∈ Q, ∃ y ∈ Q, A.toFinset ∩ Q.toFinset = {x} ∧ B.toFinset ∩ Q.toFinset = {y} ∧
      Q.idxOf x < Q.idxOf y

theorem meetsBefore_of_check {Q A B : List V} (h : MBCheck Q A B) :
    MeetsBefore Q (listGraph A) (listGraph B) := by
  obtain ⟨hQ, hA, hB, x, hxQ, y, hyQ, hx, hy, hlt⟩ := h
  have hxy : x ≠ y := fun h => by subst h; omega
  refine ⟨isPathDigraph_of_card (by show (A.toFinset ∩ Q.toFinset).card = 1; rw [hx]; rfl) hA,
    isPathDigraph_of_card (by show (B.toFinset ∩ Q.toFinset).card = 1; rw [hy]; rfl) hB, ?_, ?_⟩
  · show Disjoint (A.toFinset ∩ Q.toFinset) (B.toFinset ∩ Q.toFinset)
    rw [hx, hy]; simpa using hxy
  · intro u hu huQ v hv hvQ
    have hu' : u ∈ A.toFinset ∩ Q.toFinset := Finset.mem_inter.2 ⟨hu, List.mem_toFinset.2 huQ⟩
    have hv' : v ∈ B.toFinset ∩ Q.toFinset := Finset.mem_inter.2 ⟨hv, List.mem_toFinset.2 hvQ⟩
    rw [hx, Finset.mem_singleton] at hu'
    rw [hy, Finset.mem_singleton] at hv'
    subst hu'; subst hv'
    exact (Paper.Lib.precedes_iff_idxOf hQ).2 ⟨hxQ, hyQ, hlt⟩

theorem meetsInOrder_of_check {Q : List V} {f : ℕ → List V} {r : ℕ}
    (h : ∀ c ∈ Finset.Icc 1 r, ∀ c' ∈ Finset.Icc 1 r, c < c' → MBCheck Q (f c) (f c')) :
    MeetsInOrder Q (fun c => listGraph (f c)) r := fun c c' hc hcc' hc'r =>
  meetsBefore_of_check (h c (Finset.mem_Icc.2 ⟨hc, by omega⟩) c' (Finset.mem_Icc.2 ⟨by omega, hc'r⟩) hcc')

theorem gridW1_of_check {K : ℕ} {U Z : ℕ → List V}
    (h : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K,
      ((listGraph (U x)).inter (listGraph (Z y))).verts.card = 1 ∧
      ((listGraph (U x)).inter (listGraph (Z y))).arcs = ∅) : GridW1 K U Z :=
  fun x hx y hy => isPathDigraph_of_card (h x hx y hy).1 (h x hx y hy).2

theorem gridW2_of_check {K : ℕ} {U Z : ℕ → List V}
    (h : ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ y' ∈ Finset.Icc 1 K, y < y' →
      MBCheck (U x) (Z y) (Z y')) : GridW2 K U Z :=
  fun x hx y y' hy hyy' hy'K =>
    meetsBefore_of_check (h x hx y (Finset.mem_Icc.2 ⟨hy, by omega⟩) y' (Finset.mem_Icc.2 ⟨by omega, hy'K⟩) hyy')

theorem gridW3_of_check {K : ℕ} {U Z : ℕ → List V}
    (h : ∀ y ∈ Finset.Icc 1 K, ∀ x ∈ Finset.Icc 1 K, ∀ x' ∈ Finset.Icc 1 K, x < x' →
      MBCheck (Z y) (U x) (U x')) : GridW3 K U Z :=
  fun y hy x x' hx hxx' hx'K =>
    meetsBefore_of_check (h y hy x (Finset.mem_Icc.2 ⟨hx, by omega⟩) x' (Finset.mem_Icc.2 ⟨by omega, hx'K⟩) hxx')

omit [DecidableEq V] in
/-- `IsPath` unfolded to decidable conditions. -/
theorem isPath_iff_check {D : Digraph V} {Q : List V} :
    IsPath D Q ↔ (Q ≠ [] ∧ (∀ v ∈ Q, v ∈ D.verts) ∧ Q.IsChain (fun u v => (u, v) ∈ D.arcs)) ∧
      Q.Nodup := Iff.rfl



/-! ### Iterated concatenations `concatFrom` (as in `Paper.Lib.PrelimTextbookWL2`) -/

section ConcatFrom

variable {piece : ℕ → List V} {c : ℕ}

/-- Matching consecutive pieces: the last vertex of `piece k` is the first vertex of `piece (k+1)`,
for `c ≤ k < c + n`. -/
def Matches (piece : ℕ → List V) (c n : ℕ) : Prop :=
  ∀ k, c ≤ k → k < c + n → ∃ x, EndsAt (piece k) x ∧ StartsAt (piece (k + 1)) x

omit [DecidableEq V] in
theorem Matches.mono {n n' : ℕ} (h : Matches piece c n) (hn : n' ≤ n) : Matches piece c n' :=
  fun k h1 h2 => h k h1 (by omega)

omit [DecidableEq V] in
theorem concatFrom_zero (piece : ℕ → List V) (c : ℕ) : concatFrom piece c 0 = piece c := rfl

omit [DecidableEq V] in
theorem concatFrom_succ (piece : ℕ → List V) (c n : ℕ) :
    concatFrom piece c (n + 1) = concat (concatFrom piece c n) (piece (c + n + 1)) := rfl

/-- An iterated concatenation starts where its first piece starts (derived from the claim
`sec_prelim_digraphs.concat_wd`). -/
theorem startsAt_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {x : V}
    (h : StartsAt (piece c) x) (n : ℕ) : StartsAt (concatFrom piece c n) x := by
  induction n with
  | zero => exact h
  | succ n ih => exact startsAt_append_tail hC ih _

/-- An iterated concatenation of matching pieces ends where its last piece ends (derived from the claim
`sec_prelim_digraphs.concat_wd`). -/
theorem endsAt_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {n : ℕ}
    (hm : Matches piece c n) {y : V} (h : EndsAt (piece (c + n)) y) :
    EndsAt (concatFrom piece c n) y := by
  induction n generalizing y with
  | zero => exact h
  | succ n ih =>
    obtain ⟨x, hx1, hx2⟩ := hm (c + n) (by omega) (by omega)
    exact endsAt_append_tail hC (ih (hm.mono (by omega)) hx1) hx2 h

omit [DecidableEq V] in
/-- A list fact: an iterated concatenation whose first piece is non-empty is non-empty. -/
theorem concatFrom_ne_nil (h : piece c ≠ []) (n : ℕ) : concatFrom piece c n ≠ [] := by
  induction n with
  | zero => exact h
  | succ n ih => rw [concatFrom_succ, Paper.Lib.concat_eq]; exact List.append_ne_nil_of_left_ne_nil ih _

omit [DecidableEq V] in
/-- A list fact: the vertices of an iterated concatenation of matching pieces are those of the pieces
(the first vertex of each later piece, which is dropped, is the last vertex of the previous piece). -/
theorem mem_concatFrom {n : ℕ} (hm : Matches piece c n) {v : V} :
    v ∈ concatFrom piece c n ↔ ∃ k, c ≤ k ∧ k ≤ c + n ∧ v ∈ piece k := by
  induction n generalizing v with
  | zero =>
    simp only [concatFrom_zero, Nat.add_zero]
    exact ⟨fun h => ⟨c, le_rfl, le_rfl, h⟩, fun ⟨k, h1, h2, h3⟩ => by
      rwa [show k = c by omega] at h3⟩
  | succ n ih =>
    obtain ⟨x, hx1, hx2⟩ := hm (c + n) (by omega) (by omega)
    have hxm : x ∈ concatFrom piece c n :=
      (ih (hm.mono (by omega))).2 ⟨c + n, by omega, le_rfl, Paper.Lib.EndsAt.mem hx1⟩
    have hmem : ∀ w, w ∈ concat (concatFrom piece c n) (piece (c + n + 1)) ↔
        w ∈ concatFrom piece c n ∨ w ∈ piece (c + n + 1) := by
      intro w
      rw [Paper.Lib.concat_eq, List.mem_append, Paper.Lib.StartsAt.eq_cons hx2]
      simp only [List.tail_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hxm
        · exact Or.inr h
    rw [concatFrom_succ, hmem, ih (hm.mono (by omega))]
    constructor
    · rintro (⟨k, h1, h2, h3⟩ | h)
      · exact ⟨k, h1, by omega, h3⟩
      · exact ⟨c + n + 1, by omega, by omega, h⟩
    · rintro ⟨k, h1, h2, h3⟩
      rcases (by omega : k ≤ c + n ∨ k = c + n + 1) with hk | rfl
      · exact Or.inl ⟨k, h1, hk, h3⟩
      · exact Or.inr h3

/-- The arcs of an iterated concatenation of matching pieces are the arcs of the pieces (uses the last
vertex of the partial concatenations, derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem mem_listArcs_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {n : ℕ}
    (hm : Matches piece c n) {e : V × V} :
    e ∈ listArcs (concatFrom piece c n) ↔ ∃ k, c ≤ k ∧ k ≤ c + n ∧ e ∈ listArcs (piece k) := by
  induction n with
  | zero =>
    simp only [concatFrom_zero, Nat.add_zero]
    exact ⟨fun h => ⟨c, le_rfl, le_rfl, h⟩, fun ⟨k, h1, h2, h3⟩ => by
      rwa [show k = c by omega] at h3⟩
  | succ n ih =>
    obtain ⟨x, hx1, hx2⟩ := hm (c + n) (by omega) (by omega)
    rw [concatFrom_succ, Paper.Lib.mem_listArcs_concat (endsAt_concatFrom hC (hm.mono (by omega)) hx1)
      hx2, ih (hm.mono (by omega))]
    constructor
    · rintro (⟨k, h1, h2, h3⟩ | h)
      · exact ⟨k, h1, by omega, h3⟩
      · exact ⟨c + n + 1, by omega, by omega, h⟩
    · rintro ⟨k, h1, h2, h3⟩
      rcases (by omega : k ≤ c + n ∨ k = c + n + 1) with hk | rfl
      · exact Or.inl ⟨k, h1, hk, h3⟩
      · exact Or.inr h3

omit [DecidableEq V] in
/-- Splitting an iterated concatenation (for non-empty pieces). -/
theorem concatFrom_add {n k : ℕ} (hne : ∀ j, c ≤ j → j ≤ c + n + 1 + k → piece j ≠ []) :
    concatFrom piece c (n + 1 + k) =
      concat (concatFrom piece c n) (concatFrom piece (c + n + 1) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, concatFrom_succ,
      ih (fun j h1 h2 => hne j h1 (by omega)), concatFrom_succ,
      Paper.Lib.concat_assoc _ _ (concatFrom_ne_nil (hne _ (by omega) (by omega)) k)]
    congr 3
    omega

/-- A contiguous block of matching non-empty pieces is a contiguous part of a longer block (uses the first
and last vertices of iterated concatenations, derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem concatFrom_infix (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {d n e : ℕ} (hne : ∀ j, c ≤ j → j ≤ c + (d + e + n) → piece j ≠ [])
    (hm : Matches piece c (d + e + n)) :
    concatFrom piece (c + d) e <:+: concatFrom piece c (d + e + n) := by
  have hpre : ∀ (c' : ℕ), (∀ j, c' ≤ j → j ≤ c' + (e + n) → piece j ≠ []) →
      concatFrom piece c' e <+: concatFrom piece c' (e + n) := by
    intro c' hne'
    cases n with
    | zero => exact List.prefix_refl _
    | succ n =>
      rw [show e + (n + 1) = e + 1 + n by omega,
        concatFrom_add (fun j h1 h2 => hne' j h1 (by omega)), Paper.Lib.concat_eq]
      exact List.prefix_append _ _
  rcases d with _ | d
  · simpa using (hpre c (fun j h1 h2 => hne j h1 (by omega))).isInfix
  · rw [show d + 1 + e + n = d + 1 + (e + n) by omega,
      concatFrom_add (fun j h1 h2 => hne j h1 (by omega)), Paper.Lib.concat_eq]
    obtain ⟨x, hx1, hx2⟩ := hm (c + d) (by omega) (by omega)
    have hA := endsAt_concatFrom hC (hm.mono (by omega)) hx1
    have hB := startsAt_concatFrom hC hx2 (e + n)
    rw [Paper.Lib.EndsAt.eq_dropLast_append hA, List.append_assoc, List.singleton_append,
      ← Paper.Lib.StartsAt.eq_cons hB, show c + (d + 1) = c + d + 1 by omega]
    exact ((hpre (c + d + 1) (fun j h1 h2 => hne j (by omega) (by omega))).isInfix).trans
      (List.suffix_append _ _).isInfix

/-- A single piece is a contiguous part of the concatenation (via `concatFrom_infix`, which uses the claim
`sec_prelim_digraphs.concat_wd`). -/
theorem piece_infix_concatFrom (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {n k : ℕ} (hne : ∀ j, c ≤ j → j ≤ c + n → piece j ≠ [])
    (hm : Matches piece c n) (hk1 : c ≤ k) (hk2 : k ≤ c + n) :
    piece k <:+: concatFrom piece c n := by
  have := concatFrom_infix hC (c := c) (d := k - c) (e := 0) (n := n - (k - c)) (piece := piece)
    (fun j h1 h2 => hne j h1 (by omega)) (hm.mono (by omega))
  rw [show c + (k - c) = k by omega, show k - c + 0 + (n - (k - c)) = n by omega] at this
  exact this

end ConcatFrom

/-! ### The references as alternating concatenations -/

section References

open scoped Classical in
theorem startsAt_refPathFrom (R : Finset (List V)) (x : V) : StartsAt (refPathFrom R x) x := by
  unfold refPathFrom
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rfl

theorem refPathFrom_ne_nil (R : Finset (List V)) (x : V) : refPathFrom R x ≠ [] :=
  Paper.Lib.StartsAt.ne_nil (startsAt_refPathFrom R x)

open scoped Classical in
theorem refPathFrom_mem {R : Finset (List V)} {x : V} (h : x ∈ starts R) : refPathFrom R x ∈ R := by
  have h' := Paper.Lib.mem_starts.1 h
  unfold refPathFrom
  rw [dite_eq_left h']
  exact (Classical.choose_spec h').1

/-- The joining piece of `refStep`. -/
noncomputable def refStepP (p : WLData V) (g : ℕ) (R : List V) : List V :=
  match R.getLast? with
  | none => []
  | some x => refPathFrom (p.P g) x

/-- The cluster piece of `refStep`. -/
noncomputable def refStepL (p : WLData V) (L : ℕ → Finset (List V)) (g : ℕ) (R : List V) :
    List V :=
  match (refStepP p g R).getLast? with
  | none => []
  | some y => refPathFrom (L (g + 1)) y

theorem refStepP_eq {p : WLData V} {g : ℕ} {R : List V} {x : V} (h : EndsAt R x) :
    refStepP p g R = refPathFrom (p.P g) x := by
  unfold refStepP; rw [show R.getLast? = some x from h]

theorem refStepL_eq {p : WLData V} {L : ℕ → Finset (List V)} {g : ℕ} {R : List V} {y : V}
    (h : EndsAt (refStepP p g R) y) : refStepL p L g R = refPathFrom (L (g + 1)) y := by
  unfold refStepL; rw [show (refStepP p g R).getLast? = some y from h]

theorem refStepP_ne_nil {p : WLData V} {g : ℕ} {R : List V} (h : R ≠ []) : refStepP p g R ≠ [] := by
  obtain ⟨x, hx⟩ := Paper.Lib.exists_endsAt h
  rw [refStepP_eq hx]; exact refPathFrom_ne_nil _ _

theorem refStep_eq {p : WLData V} {L : ℕ → Finset (List V)} {g : ℕ} {R : List V} (h : R ≠ []) :
    refStep p L g R = concat (concat R (refStepP p g R)) (refStepL p L g R) := by
  obtain ⟨x, hx⟩ := Paper.Lib.exists_endsAt h
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (refStepP_ne_nil (p := p) (g := g) h)
  rw [refStepP_eq hx] at hy ⊢
  have hy' := hy
  rw [← refStepP_eq (p := p) (g := g) hx] at hy'
  rw [refStepL_eq hy']
  unfold refStep
  rw [show R.getLast? = some x from hx]
  dsimp only
  rw [show (refPathFrom (p.P g) x).getLast? = some y from hy]

/-- The pieces of the reference started with `Q`: `Q` itself, then alternately the joining
piece and the cluster piece of each step of `refUpTo`. -/
noncomputable def refPiece (p : WLData V) (L : ℕ → Finset (List V)) (Q : List V) (c : ℕ) :
    List V :=
  if c ≤ 1 then Q
  else if c % 2 = 0 then refStepP p (c / 2) (refUpTo p L 1 Q (c / 2 - 1))
  else refStepL p L ((c - 1) / 2) (refUpTo p L 1 Q ((c - 1) / 2 - 1))

theorem refPiece_one (p : WLData V) (L : ℕ → Finset (List V)) (Q : List V) :
    refPiece p L Q 1 = Q := by simp [refPiece]

theorem refPiece_even (p : WLData V) (L : ℕ → Finset (List V)) (Q : List V) (μ : ℕ) :
    refPiece p L Q (2 * μ + 2) = refStepP p (μ + 1) (refUpTo p L 1 Q μ) := by
  unfold refPiece
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2 <;> omega

theorem refPiece_odd (p : WLData V) (L : ℕ → Finset (List V)) (Q : List V) (μ : ℕ) :
    refPiece p L Q (2 * μ + 3) = refStepL p L (μ + 1) (refUpTo p L 1 Q μ) := by
  unfold refPiece
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2 <;> omega

theorem refUpTo_ne_nil {p : WLData V} {L : ℕ → Finset (List V)} {Q : List V} (hQ : Q ≠ []) :
    ∀ n, refUpTo p L 1 Q n ≠ []
  | 0 => hQ
  | n + 1 => by
    show refStep p L (1 + n) (refUpTo p L 1 Q n) ≠ []
    rw [refStep_eq (refUpTo_ne_nil hQ n)]
    simp [refUpTo_ne_nil hQ n]

theorem refUpTo_eq_concatFrom {p : WLData V} {L : ℕ → Finset (List V)} {Q : List V} (hQ : Q ≠ []) :
    ∀ n, refUpTo p L 1 Q n = concatFrom (refPiece p L Q) 1 (2 * n)
  | 0 => by simp [refUpTo, concatFrom_zero, refPiece_one]
  | n + 1 => by
    show refStep p L (1 + n) (refUpTo p L 1 Q n) = _
    rw [refStep_eq (refUpTo_ne_nil hQ n), show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      concatFrom_succ, concatFrom_succ, ← refUpTo_eq_concatFrom hQ n,
      show 1 + 2 * n + 1 = 2 * n + 2 by omega, show 1 + (2 * n + 1) + 1 = 2 * n + 3 by omega,
      refPiece_even, refPiece_odd, Nat.add_comm 1 n]

/-- The joining piece after the cluster piece `2μ-1` starts at its end (the end of a step of `refUpTo`
is the end of its last piece: derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem refPiece_even_spec (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {p : WLData V}
    {L : ℕ → Finset (List V)} {Q : List V} (hQ : Q ≠ []) (μ : ℕ) : ∃ x, EndsAt (refPiece p L Q (2 * μ + 1)) x ∧
      refPiece p L Q (2 * μ + 2) = refPathFrom (p.P (μ + 1)) x := by
  rw [refPiece_even]
  cases μ with
  | zero =>
    obtain ⟨x, hx⟩ := Paper.Lib.exists_endsAt hQ
    refine ⟨x, by simpa [refPiece_one] using hx, ?_⟩
    simp only [refUpTo]; exact refStepP_eq hx
  | succ μ =>
    have hT := refUpTo_ne_nil (p := p) (L := L) hQ μ
    obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (refStepP_ne_nil (p := p) (g := μ + 1) hT)
    obtain ⟨x, hx⟩ := Paper.Lib.exists_endsAt (refPathFrom_ne_nil (L (μ + 1 + 1)) y)
    have hL : refStepL p L (μ + 1) (refUpTo p L 1 Q μ) = refPathFrom (L (μ + 1 + 1)) y :=
      refStepL_eq hy
    refine ⟨x, ?_, ?_⟩
    · rw [show 2 * (μ + 1) + 1 = 2 * μ + 3 by omega, refPiece_odd, hL]; exact hx
    · apply refStepP_eq
      show EndsAt (refStep p L (1 + μ) (refUpTo p L 1 Q μ)) x
      rw [refStep_eq hT, Nat.add_comm 1 μ]
      obtain ⟨z, hz⟩ := Paper.Lib.exists_endsAt hT
      have hP : refStepP p (μ + 1) (refUpTo p L 1 Q μ) = refPathFrom (p.P (μ + 1)) z :=
        refStepP_eq hz
      refine endsAt_append_tail hC (x := y) ?_ ?_ ?_
      · exact endsAt_append_tail hC hz (by rw [hP]; exact startsAt_refPathFrom _ _) hy
      · rw [hL]; exact startsAt_refPathFrom _ _
      · rw [hL]; exact hx

/-- The cluster piece after the joining piece `2μ+2` starts at its end. -/
theorem refPiece_odd_spec {p : WLData V} {L : ℕ → Finset (List V)} {Q : List V} (hQ : Q ≠ [])
    (μ : ℕ) : ∃ y, EndsAt (refPiece p L Q (2 * μ + 2)) y ∧
      refPiece p L Q (2 * μ + 3) = refPathFrom (L (μ + 2)) y := by
  rw [refPiece_even, refPiece_odd]
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt
    (refStepP_ne_nil (p := p) (g := μ + 1) (refUpTo_ne_nil (p := p) (L := L) hQ μ))
  exact ⟨y, hy, refStepL_eq hy⟩

/-- A list fact: the pieces of a reference started with a non-empty list are non-empty. -/
theorem refPiece_ne_nil {p : WLData V} {L : ℕ → Finset (List V)} {Q : List V} (hQ : Q ≠ [])
    (c : ℕ) : refPiece p L Q c ≠ [] := by
  by_cases h1 : c ≤ 1
  · unfold refPiece; rw [ite_eq_left h1]; exact hQ
  · obtain ⟨μ, rfl | rfl⟩ : ∃ μ, c = 2 * μ + 2 ∨ c = 2 * μ + 3 := ⟨(c - 2) / 2, by omega⟩
    · rw [refPiece_even]
      exact refStepP_ne_nil (refUpTo_ne_nil hQ μ)
    · obtain ⟨y, -, hy⟩ := refPiece_odd_spec (p := p) (L := L) hQ μ
      rw [hy]; exact refPathFrom_ne_nil _ _

/-- Consecutive pieces of a reference match (derived from the claim `sec_prelim_digraphs.concat_wd`, through
`refPiece_even_spec`). -/
theorem refPiece_matches (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {p : WLData V}
    {L : ℕ → Finset (List V)} {Q : List V} (hQ : Q ≠ []) (n : ℕ) : Matches (refPiece p L Q) 1 n := by
  intro k hk _
  obtain ⟨μ, rfl | rfl⟩ : ∃ μ, k = 2 * μ + 1 ∨ k = 2 * μ + 2 := ⟨(k - 1) / 2, by omega⟩
  · obtain ⟨x, hx, hx'⟩ := refPiece_even_spec hC (p := p) (L := L) hQ μ
    exact ⟨x, hx, by rw [hx']; exact startsAt_refPathFrom _ _⟩
  · obtain ⟨y, hy, hy'⟩ := refPiece_odd_spec (p := p) (L := L) hQ μ
    exact ⟨y, hy, by rw [show 2 * μ + 2 + 1 = 2 * μ + 3 by omega, hy']; exact startsAt_refPathFrom _ _⟩

/-- Under the matching conditions of the linkages, the pieces of the reference started with
`Q ∈ 𝓛_1` alternate between the linkages `𝓛_μ` and `𝓟_μ` (uses the claim `sec_prelim_digraphs.concat_wd`,
through `refPiece_even_spec`). -/
theorem refPiece_isAltPieces (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {p : WLData V} {L : ℕ → Finset (List V)} {m : ℕ} {Q : List V}
    (hQ : Q ∈ L 1) (hQne : Q ≠ [])
    (hLP : ∀ g, 1 ≤ g → g < m → ends (L g) ⊆ starts (p.P g))
    (hPL : ∀ g, 1 ≤ g → g < m → ends (p.P g) ⊆ starts (L (g + 1))) :
    IsAltPieces L p.P m (refPiece p L Q) := by
  have ha : ∀ μ, μ + 1 ≤ m → refPiece p L Q (2 * μ + 1) ∈ L (μ + 1) := by
    intro μ hμ
    induction μ with
    | zero => simpa [refPiece_one] using hQ
    | succ μ ih =>
      have h1 := ih (by omega)
      obtain ⟨x, hx, hx'⟩ := refPiece_even_spec hC (p := p) (L := L) hQne μ
      have h2 : refPiece p L Q (2 * μ + 2) ∈ p.P (μ + 1) := by
        rw [hx']
        exact refPathFrom_mem (hLP (μ + 1) (by omega) (by omega)
          (Paper.Lib.mem_ends_of_endsAt h1 hx))
      obtain ⟨y, hy, hy'⟩ := refPiece_odd_spec (p := p) (L := L) hQne μ
      rw [show 2 * (μ + 1) + 1 = 2 * μ + 3 by omega, hy']
      exact refPathFrom_mem (hPL (μ + 1) (by omega) (by omega)
        (Paper.Lib.mem_ends_of_endsAt h2 hy))
  refine ⟨fun μ h1 h2 => ?_, fun μ h1 h2 => ?_, fun c h1 h2 => refPiece_matches hC hQne (2 * m) c h1
    (by omega)⟩
  · have := ha (μ - 1) (by omega)
    rwa [show 2 * (μ - 1) + 1 = 2 * μ - 1 by omega, show μ - 1 + 1 = μ by omega] at this
  · obtain ⟨x, hx, hx'⟩ := refPiece_even_spec hC (p := p) (L := L) hQne (μ - 1)
    have h3 := ha (μ - 1) (by omega)
    rw [show 2 * (μ - 1) + 2 = 2 * μ by omega, show μ - 1 + 1 = μ by omega] at hx'
    rw [show μ - 1 + 1 = μ by omega] at h3
    rw [hx']
    exact refPathFrom_mem (hLP μ h1 h2 (Paper.Lib.mem_ends_of_endsAt h3 hx))

/-- Every reference is an alternating concatenation of `𝓛_1, 𝓟_1, …, 𝓟_{m-1}, 𝓛_m` (uses the claim
`sec_prelim_digraphs.concat_wd`, through `refPiece_isAltPieces`). -/
theorem references_altPieces (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {p : WLData V} {L : ℕ → Finset (List V)} {m : ℕ} (hm : 1 ≤ m)
    (hne : ∀ R ∈ L 1, R ≠ [])
    (hLP : ∀ g, 1 ≤ g → g < m → ends (L g) ⊆ starts (p.P g))
    (hPL : ∀ g, 1 ≤ g → g < m → ends (p.P g) ⊆ starts (L (g + 1))) {R : List V}
    (hR : R ∈ references p L 1 m) :
    ∃ Q ∈ L 1, IsAltPieces L p.P m (refPiece p L Q) ∧
      R = concatRange (refPiece p L Q) 1 (2 * m - 1) := by
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hR
  refine ⟨Q, hQ, refPiece_isAltPieces hC hQ (hne Q hQ) hLP hPL, ?_⟩
  rw [refUpTo_eq_concatFrom (hne Q hQ), concatRange]
  congr 1; omega

/-- A reference starts where its first piece starts (derived from the claim
`sec_prelim_digraphs.concat_wd`: each step of `refUpTo` is a concatenation). -/
theorem startsAt_refUpTo (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {p : WLData V}
    {L : ℕ → Finset (List V)} {Q : List V} {x : V} (h : StartsAt Q x) :
    ∀ n, StartsAt (refUpTo p L 1 Q n) x
  | 0 => h
  | n + 1 => by
    show StartsAt (refStep p L (1 + n) (refUpTo p L 1 Q n)) x
    rw [refStep_eq (Paper.Lib.StartsAt.ne_nil (startsAt_refUpTo hC h n))]
    exact startsAt_append_tail hC (startsAt_append_tail hC (startsAt_refUpTo hC h n) _) _

end References

/-- Filtering a list without repetitions by a set that meets it exactly in a contiguous part. -/
theorem filter_eq_of_infix {Y R : List V} {S : Finset V} (hR : R.Nodup) (hY : Y <:+: R)
    (h : ∀ v ∈ R, v ∈ S ↔ v ∈ Y) : R.filter (fun v => decide (v ∈ S)) = Y := by
  obtain ⟨A, B, rfl⟩ := hY
  have hnd := hR
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, -, hAY⟩, -, hAYB⟩ := hnd
  rw [List.filter_append, List.filter_append]
  have h1 : A.filter (fun v => decide (v ∈ S)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha haS
    have := (h a (by simp [ha])).1 (by simpa using haS)
    exact hAY a ha a this rfl
  have h2 : Y.filter (fun v => decide (v ∈ S)) = Y := by
    rw [List.filter_eq_self]
    intro y hy
    simpa using (h y (by simp [hy])).2 hy
  have h3 : B.filter (fun v => decide (v ∈ S)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb hbS
    have := (h b (by simp [hb])).1 (by simpa using hbS)
    exact hAYB b (by simp [this]) b hb rfl
  rw [h1, h2, h3]; simp

/-- The ends of the linkages of the temporal setting, given the content of `obs:full-linkage`. -/
theorem temporal_ends {D : Digraph V} {p : WLData V} {w m : ℕ} {L : ℕ → Finset (List V)}
    (hT : TemporalSetting D p w m L)
    (hfull : ∀ (E : Digraph V) (X Y : Finset V) (s : ℕ) (R : Finset (List V)),
      X.card = s → Y.card = s → IsXYLinkage E X Y R → R.card = s → starts R = X ∧ ends R = Y) :
    (∀ μ, 1 ≤ μ → μ ≤ m → starts (L μ) = p.A μ ∧ ends (L μ) = p.B μ) ∧
    (∀ g, 1 ≤ g → g < m → starts (p.P g) = p.B g ∧ ends (p.P g) = p.A (g + 1)) := by
  obtain ⟨hm, hW, hL⟩ := hT
  refine ⟨fun μ h1 h2 => ?_, fun g h1 h2 => ?_⟩
  · have hc := hW.2.2.2.2.1 μ h1 h2
    exact hfull _ _ _ w _ hc.2.2.2.1 hc.2.2.2.2.1 (hL μ (Finset.mem_Icc.2 ⟨h1, h2⟩)).1
      (hL μ (Finset.mem_Icc.2 ⟨h1, h2⟩)).2
  · have hc := hW.2.2.2.2.1 g h1 (by omega)
    have hc' := hW.2.2.2.2.1 (g + 1) (by omega) (by omega)
    have hp := hW.2.2.2.2.2.2 g h1 h2
    exact hfull _ _ _ w _ hc.2.2.2.2.1 hc'.2.2.2.1 hp.1 hp.2.1

/-- The hypotheses of `lem:s3-parts`(iii) for the concatenation that defines the references. -/
theorem temporal_setup {D : Digraph V} {p : WLData V} {w m : ℕ} {L : ℕ → Finset (List V)}
    (hT : TemporalSetting D p w m L)
    (hLse : ∀ μ, 1 ≤ μ → μ ≤ m → starts (L μ) = p.A μ ∧ ends (L μ) = p.B μ)
    (hPse : ∀ g, 1 ≤ g → g < m → starts (p.P g) = p.B g ∧ ends (p.P g) = p.A (g + 1))
    (hspec : ∀ μ, 1 ≤ μ → μ ≤ m → p.part μ μ = p.S μ) :
    IsPartsConcatSetup p 1 m m w (fun μ => μ) (fun μ => μ) L p.P := by
  obtain ⟨hm, hW, hL⟩ := hT
  refine ⟨hm, le_rfl, le_rfl, fun μ _ _ => le_rfl, fun μ _ _ => rfl, fun μ h1 h2 => ?_,
    fun μ h1 h2 => ?_⟩
  · rw [hspec μ h1 h2]
    exact ⟨(hL μ (Finset.mem_Icc.2 ⟨h1, h2⟩)).1.1, (hL μ (Finset.mem_Icc.2 ⟨h1, h2⟩)).2⟩
  · refine ⟨subset_rfl, ?_, ?_⟩
    · rw [(hPse μ h1 h2).1, (hLse μ h1 (by omega)).2]
    · rw [(hPse μ h1 h2).2, (hLse (μ + 1) (by omega) (by omega)).1]

/-- Every reference, with its pieces (from the ends of the linkages; uses the claim
`sec_prelim_digraphs.concat_wd`, through `references_altPieces`). -/
theorem temporal_refs_pieces (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {D : Digraph V} {p : WLData V} {w m : ℕ} {L : ℕ → Finset (List V)}
    (hT : TemporalSetting D p w m L)
    (hLse : ∀ μ, 1 ≤ μ → μ ≤ m → starts (L μ) = p.A μ ∧ ends (L μ) = p.B μ)
    (hPse : ∀ g, 1 ≤ g → g < m → starts (p.P g) = p.B g ∧ ends (p.P g) = p.A (g + 1))
    {R : List V} (hR : R ∈ references p L 1 m) :
    ∃ Q ∈ L 1, Q ≠ [] ∧ IsAltPieces L p.P m (refPiece p L Q) ∧
      R = concatRange (refPiece p L Q) 1 (2 * m - 1) := by
  have hne : ∀ Q ∈ L 1, Q ≠ [] := fun Q hQ =>
    Paper.Lib.IsLinkage.ne_nil (hT.2.2 1 (Finset.mem_Icc.2 ⟨le_rfl, hT.1⟩)).1.1 hQ
  obtain ⟨Q, hQ, h1, h2⟩ := references_altPieces hC hT.1 hne
    (fun g h1 h2 => by rw [(hLse g h1 (by omega)).2, (hPse g h1 h2).1])
    (fun g h1 h2 => by rw [(hPse g h1 h2).2, (hLse (g + 1) (by omega) (by omega)).1]) hR
  exact ⟨Q, hQ, hne Q hQ, h1, h2⟩

/-- The pieces of a reference are contiguous parts of it, and its vertices and traversed arcs are those of
its pieces (uses the claim `sec_prelim_digraphs.concat_wd`: the pieces match and the partial
concatenations end where their last pieces end). -/
theorem refPiece_facts (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {p : WLData V} {L : ℕ → Finset (List V)} {m : ℕ} {Q : List V}
    (hQ : Q ≠ []) (hm : 1 ≤ m) :
    (∀ k, 1 ≤ k → k ≤ 2 * m - 1 →
      refPiece p L Q k <:+: concatRange (refPiece p L Q) 1 (2 * m - 1)) ∧
    (∀ v, v ∈ concatRange (refPiece p L Q) 1 (2 * m - 1) ↔
      ∃ k, 1 ≤ k ∧ k ≤ 2 * m - 1 ∧ v ∈ refPiece p L Q k) ∧
    (∀ e, e ∈ listArcs (concatRange (refPiece p L Q) 1 (2 * m - 1)) ↔
      ∃ k, 1 ≤ k ∧ k ≤ 2 * m - 1 ∧ e ∈ listArcs (refPiece p L Q k)) := by
  unfold concatRange
  refine ⟨fun k h1 h2 => ?_, fun v => ?_, fun e => ?_⟩
  · exact piece_infix_concatFrom hC (fun j _ _ => refPiece_ne_nil hQ j) (refPiece_matches hC hQ _) h1
      (by omega)
  · rw [mem_concatFrom (refPiece_matches hC hQ _)]
    constructor
    · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, by omega, h3⟩
    · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, by omega, h3⟩
  · rw [mem_listArcs_concatFrom hC (refPiece_matches hC hQ _)]
    constructor
    · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, by omega, h3⟩
    · rintro ⟨k, h1, h2, h3⟩; exact ⟨k, h1, by omega, h3⟩

/-- `Q[st(Q), x]` (`listPrefixTo Q x`) of a path `Q` is a path from `st(Q)` to `x` (derived from the claim
`sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`); it is an initial segment of `Q`. -/
theorem listPrefixTo_facts (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q : List V} {x : V} (hQ : IsPath D Q) (hx : x ∈ Q) :
    IsPath D (listPrefixTo Q x) ∧ (∀ a, StartsAt Q a → StartsAt (listPrefixTo Q x) a) ∧
      EndsAt (listPrefixTo Q x) x ∧ listPrefixTo Q x <+: Q := by
  obtain ⟨s, hs⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hsx : s = x ∨ Precedes Q s x := by
    by_cases h : s = x
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.StartsAt.precedes hs hx h)
  have he : listPrefixTo Q x = subpath Q s x := (Paper.Lib.subpath_eq_take hs x).symm
  obtain ⟨h1, h2, h3, -⟩ := hC V D Q s x hQ (Paper.Lib.StartsAt.mem hs) hsx
  refine ⟨by rw [he]; exact h1, fun a ha => ?_, by rw [he]; exact h3, List.take_prefix _ _⟩
  rw [Paper.Lib.StartsAt.unique ha hs, he]; exact h2

/-- `Q[y, en(Q)]` (`listSuffixFrom Q y`) of a path `Q` is a path from `y` to `en(Q)` (derived from the claim
`sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`); it is a final segment of `Q`. -/
theorem listSuffixFrom_facts (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q : List V} {y : V} (hQ : IsPath D Q) (hy : y ∈ Q) :
    IsPath D (listSuffixFrom Q y) ∧ StartsAt (listSuffixFrom Q y) y ∧
      (∀ b, EndsAt Q b → EndsAt (listSuffixFrom Q y) b) ∧ listSuffixFrom Q y <:+ Q := by
  obtain ⟨t, ht⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hyt : y = t ∨ Precedes Q y t := by
    by_cases h : y = t
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.EndsAt.precedes ht hy h)
  have he : listSuffixFrom Q y = subpath Q y t := (Paper.Lib.subpath_eq_drop hQ.2 ht hy).symm
  obtain ⟨h1, h2, h3, -⟩ := hC V D Q y t hQ hy hyt
  refine ⟨by rw [he]; exact h1, by rw [he]; exact h2, fun b hb => ?_, List.drop_suffix _ _⟩
  rw [Paper.Lib.EndsAt.unique hb ht, he]; exact h3

theorem liftPiece_wait {p : WLData V} {X J : ℕ → List V} {g : ℕ} (h : X (g + 1) = X g) :
    liftPiece p X J g = refSegment (X g) (p.S g) := by
  unfold liftPiece; rw [ite_eq_left h]

theorem liftPiece_move {p : WLData V} {X J : ℕ → List V} {g : ℕ} {x y : V} (h : X (g + 1) ≠ X g)
    (hx : StartsAt (J g) x) (hy : EndsAt (J g) y) :
    liftPiece p X J g = concat (concat (listPrefixTo (refSegment (X g) (p.S g)) x) (J g))
      (listSuffixFrom (refSegment (X (g + 1)) (p.S g)) y) := by
  unfold liftPiece
  rw [ite_eq_right h, show (J g).head? = some x from hx, show (J g).getLast? = some y from hy]

/-- A vertex of a hop on a reference is its start (on the first reference) or its end (on the
second). -/
theorem hop_mem_ref {S : Digraph V} {Rs : Finset (List V)} {R R' J : List V}
    (hJ : IsHop S Rs R R' J) (hdisj : ∀ U ∈ Rs, ∀ U' ∈ Rs, ∀ z, z ∈ U → z ∈ U' → U = U') {v : V}
    (hv : v ∈ J) {U : List V} (hU : U ∈ Rs) (hvU : v ∈ U) :
    (StartsAt J v ∧ U = R) ∨ (EndsAt J v ∧ U = R') := by
  obtain ⟨hR, hR', -, hP, ⟨x, hxR, hx⟩, ⟨y, hyR', hy⟩, hint⟩ := hJ
  rcases (Paper.Lib.internallyDisjoint_iff hP.2).1 (hint U hU) v hv
    (Paper.Lib.mem_listGraph_verts.2 hvU) with h | h
  · left
    refine ⟨h, ?_⟩
    have := Paper.Lib.StartsAt.unique h hx; subst this
    exact hdisj U hU R hR v hvU hxR
  · right
    refine ⟨h, ?_⟩
    have := Paper.Lib.EndsAt.unique h hy; subst this
    exact hdisj U hU R' hR' v hvU hyR'

/-- References with a common vertex are equal (from the linkage property). -/
theorem refs_eq_of_mem {E : Digraph V} {Rs : Finset (List V)} (h : IsLinkage E Rs) :
    ∀ U ∈ Rs, ∀ U' ∈ Rs, ∀ z, z ∈ U → z ∈ U' → U = U' :=
  fun _ hU _ hU' _ hz hz' => Paper.Lib.IsLinkage.eq_of_mem h hU hU' hz hz'

theorem mem_refSegment {R : List V} {S : Digraph V} {x : V} :
    x ∈ refSegment R S ↔ x ∈ R ∧ x ∈ S.verts := by
  simp [refSegment]

/-- The pieces of a lift: `T_i, M_i, T_{i+1}, …` (odd positions: the pieces `T_g` in the clusters,
even positions: the joining paths `M_g`). -/
noncomputable def liftSeq (p : WLData V) (X J : ℕ → List V) (i : ℕ) (c : ℕ) : List V :=
  if c % 2 = 1 then liftPiece p X J (i + (c + 1) / 2 - 1)
  else refPathOn (p.P (i + c / 2 - 1)) (X (i + c / 2))

theorem liftSeq_odd (p : WLData V) (X J : ℕ → List V) (i μ : ℕ) :
    liftSeq p X J i (2 * μ + 1) = liftPiece p X J (i + μ) := by
  unfold liftSeq; rw [ite_eq_left (by omega)]; congr 1; omega

theorem liftSeq_even (p : WLData V) (X J : ℕ → List V) (i μ : ℕ) :
    liftSeq p X J i (2 * μ + 2) = refPathOn (p.P (i + μ)) (X (i + μ + 1)) := by
  unfold liftSeq; rw [ite_eq_right (by omega)]; congr 2 <;> omega

theorem liftAux_eq_concatFrom (p : WLData V) (X J : ℕ → List V) (i : ℕ) :
    ∀ n, liftAux p X J i n = concatFrom (liftSeq p X J i) 1 (2 * n)
  | 0 => by
    have := liftSeq_odd p X J i 0
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at this
    rw [liftAux, Nat.mul_zero, concatFrom_zero, this]
  | n + 1 => by
    rw [liftAux, liftAux_eq_concatFrom p X J i n, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      concatFrom_succ, concatFrom_succ, show 1 + 2 * n + 1 = 2 * n + 2 by omega,
      show 1 + (2 * n + 1) + 1 = 2 * (n + 1) + 1 by omega, liftSeq_even, liftSeq_odd,
      show i + (n + 1) = i + n + 1 by omega]

theorem liftOf_eq_concatFrom (p : WLData V) (X J : ℕ → List V) (i j : ℕ) :
    liftOf p X J i j = concatFrom (liftSeq p X J i) 1 (2 * (j - i)) :=
  liftAux_eq_concatFrom p X J i (j - i)

theorem liftSeq_matches {p : WLData V} {X J : ℕ → List V} {i j : ℕ}
    (hT : ∀ g, i ≤ g → g < j →
      ∃ y, EndsAt (liftPiece p X J g) y ∧ StartsAt (refPathOn (p.P g) (X (g + 1))) y)
    (hM : ∀ g, i ≤ g → g < j →
      ∃ x, EndsAt (refPathOn (p.P g) (X (g + 1))) x ∧ StartsAt (liftPiece p X J (g + 1)) x) :
    Matches (liftSeq p X J i) 1 (2 * (j - i)) := by
  intro k hk1 hk2
  obtain ⟨μ, rfl | rfl⟩ : ∃ μ, k = 2 * μ + 1 ∨ k = 2 * μ + 2 := ⟨(k - 1) / 2, by omega⟩
  · rw [liftSeq_odd, show 2 * μ + 1 + 1 = 2 * μ + 2 by omega, liftSeq_even]
    exact hT (i + μ) (by omega) (by omega)
  · rw [liftSeq_even, show 2 * μ + 2 + 1 = 2 * (μ + 1) + 1 by omega, liftSeq_odd,
      show i + (μ + 1) = i + μ + 1 by omega]
    exact hM (i + μ) (by omega) (by omega)

/-! ### Cycles -/

section CycleFacts

variable {D : Digraph V} {C : List V}

theorem cycle_arc_succ (hC : IsCycle D C) (t : ℕ) (ht : t + 1 < C.length) :
    (C[t], C[t + 1]) ∈ (cycleGraph C).arcs :=
  (Paper.Lib.IsCycle.mem_cycleGraph_arcs hC).2 (Or.inl (mem_listArcs_iff_getElem'.2 ⟨t, ht, rfl⟩))

theorem cycle_arc_close (hC : IsCycle D C) :
    (C[C.length - 1]'(by have := hC.1; omega), C[0]'(by have := hC.1; omega)) ∈
      (cycleGraph C).arcs := by
  have h2 := hC.1
  have hl : C.getLast? = some (C[C.length - 1]'(by omega)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
  have hh : C.head? = some (C[0]'(by omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
  exact (Paper.Lib.IsCycle.mem_cycleGraph_arcs hC).2 (Or.inr ⟨hl, hh⟩)

theorem cycle_arc_cases (hC : IsCycle D C) {e : V × V} (he : e ∈ (cycleGraph C).arcs) :
    (∃ t, ∃ (ht : t + 1 < C.length), e = (C[t], C[t + 1])) ∨
      e = (C[C.length - 1]'(by have := hC.1; omega), C[0]'(by have := hC.1; omega)) := by
  have h2 := hC.1
  rcases (Paper.Lib.IsCycle.mem_cycleGraph_arcs hC).1 he with h | ⟨h1, h2'⟩
  · exact Or.inl (mem_listArcs_iff_getElem'.1 h)
  · right
    have hl : C.getLast? = some (C[C.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
    have hh : C.head? = some (C[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem]
    rw [hl] at h1; rw [hh] at h2'
    obtain ⟨a, b⟩ := e
    simp only [Option.some.injEq] at h1 h2'
    rw [h1, h2']

theorem cycle_mem_of_arc (_hC : IsCycle D C) {e : V × V} (he : e ∈ (cycleGraph C).arcs) :
    e.1 ∈ C ∧ e.2 ∈ C := by
  have := (cycleGraph C).arcs_sub e he
  rw [Paper.Lib.cycleGraph_verts, List.mem_toFinset, List.mem_toFinset] at this
  exact this

/-- A property that holds at a vertex of a cycle and passes along its arcs holds everywhere on it. -/
theorem cycle_closed (hC : IsCycle D C) (P : V → Prop) (hstart : ∃ v ∈ C, P v)
    (hcl : ∀ e ∈ (cycleGraph C).arcs, P e.1 → P e.2) : ∀ v ∈ C, P v := by
  have h2 := hC.1
  obtain ⟨v₀, hv₀, hP₀⟩ := hstart
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_iff_getElem.1 hv₀
  -- forward from `t₀`
  have hfw : ∀ s, ∀ (hs : t₀ + s < C.length), P (C[t₀ + s]) := by
    intro s
    induction s with
    | zero => intro _; exact hP₀
    | succ s ih =>
      intro hs
      exact hcl _ (cycle_arc_succ hC (t₀ + s) (by omega)) (ih (by omega))
  have hlast : P (C[C.length - 1]'(by omega)) := by
    have := hfw (C.length - 1 - t₀) (by omega)
    simp only [show t₀ + (C.length - 1 - t₀) = C.length - 1 by omega] at this; exact this
  have h0 : P (C[0]'(by omega)) := hcl _ (cycle_arc_close hC) hlast
  have hfw0 : ∀ s, ∀ (hs : s < C.length), P (C[s]) := by
    intro s
    induction s with
    | zero => intro _; exact h0
    | succ s ih =>
      intro hs
      exact hcl _ (cycle_arc_succ hC s (by omega)) (ih (by omega))
  intro v hv
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hv
  exact hfw0 s hs

/-- A potential that does not decrease along the arcs of a cycle is constant on it. -/
theorem cycle_const (hC : IsCycle D C) (f : V → ℕ) (hf : ∀ e ∈ (cycleGraph C).arcs, f e.1 ≤ f e.2) :
    ∀ u ∈ C, ∀ v ∈ C, f u = f v := by
  have h2 := hC.1
  have hge : ∀ v ∈ C, f (C[0]'(by omega)) ≤ f v :=
    cycle_closed hC (fun v => f (C[0]'(by omega)) ≤ f v) ⟨_, List.getElem_mem _, le_rfl⟩
      (fun e he h => le_trans h (hf e he))
  -- going backwards: every vertex is at most `f (C[0])`
  have hle : ∀ s, ∀ (hs : s < C.length), f (C[s]) ≤ f (C[C.length - 1]'(by omega)) := by
    intro s hs
    have key : ∀ k, ∀ (hk : s + k < C.length), f (C[s]) ≤ f (C[s + k]) := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro hk; exact le_trans (ih (by omega)) (hf _ (cycle_arc_succ hC (s + k) (by omega)))
    have := key (C.length - 1 - s) (by omega)
    simp only [show s + (C.length - 1 - s) = C.length - 1 by omega] at this; exact this
  have hcl := hf _ (cycle_arc_close hC)
  intro u hu v hv
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hu
  obtain ⟨s', hs', rfl⟩ := List.mem_iff_getElem.1 hv
  have := hle s hs; have := hle s' hs'
  have := hge _ (List.getElem_mem hs); have := hge _ (List.getElem_mem hs')
  simp only at hcl
  omega

/-- No potential increases strictly along all arcs of a cycle. -/
theorem cycle_not_strict (hC : IsCycle D C) (f : V → ℕ) (hf : ∀ e ∈ (cycleGraph C).arcs, f e.1 < f e.2) :
    False := by
  have h2 := hC.1
  have key : ∀ k, ∀ (hk : k < C.length), f (C[0]'(by omega)) + k ≤ f (C[k]) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hf _ (cycle_arc_succ hC k (by omega))
      have h2 := ih (by omega)
      simp only at h1
      omega
  have h1 := key (C.length - 1) (by omega)
  have h3 := hf _ (cycle_arc_close hC)
  simp only at h3
  omega

theorem cycle_succ (hC : IsCycle D C) {v : V} (hv : v ∈ C) : ∃ c, (v, c) ∈ (cycleGraph C).arcs := by
  have h2 := hC.1
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hv
  by_cases h : s + 1 < C.length
  · exact ⟨_, cycle_arc_succ hC s h⟩
  · have : s = C.length - 1 := by omega
    subst this
    exact ⟨_, cycle_arc_close hC⟩

theorem cycle_pred (hC : IsCycle D C) {v : V} (hv : v ∈ C) : ∃ c, (c, v) ∈ (cycleGraph C).arcs := by
  have h2 := hC.1
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hv
  cases s with
  | zero => exact ⟨_, cycle_arc_close hC⟩
  | succ s => exact ⟨_, cycle_arc_succ hC s hs⟩

/-- In a list without repetitions, consecutive entries have consecutive indices. -/
theorem idxOf_of_mem_listArcs {M : List V} (hM : M.Nodup) {e : V × V} (he : e ∈ listArcs M) :
    M.idxOf e.2 = M.idxOf e.1 + 1 := by
  obtain ⟨t, ht, rfl⟩ := mem_listArcs_iff_getElem'.1 he
  simp only
  rw [List.Nodup.idxOf_getElem hM, List.Nodup.idxOf_getElem hM]

/-- No cycle has all its arcs on the members of a family of pairwise disjoint lists without
repetitions. -/
theorem cycle_not_in_family (hC : IsCycle D C) (F : List V → Prop) (hnd : ∀ M, F M → M.Nodup)
    (hdisj : ∀ M M', F M → F M' → ∀ z, z ∈ M → z ∈ M' → M = M')
    (harc : ∀ e ∈ (cycleGraph C).arcs, ∃ M, F M ∧ e ∈ listArcs M) : False := by
  have h2 := hC.1
  obtain ⟨M₀, hM₀, he₀⟩ := harc _ (cycle_arc_succ hC 0 (by omega))
  have hC0 : C[0] ∈ M₀ := Paper.Lib.fst_mem_of_mem_listArcs he₀
  have hall : ∀ e ∈ (cycleGraph C).arcs, e.1 ∈ M₀ → e ∈ listArcs M₀ := by
    intro e he h1
    obtain ⟨M, hM, heM⟩ := harc e he
    rw [hdisj M M₀ hM hM₀ e.1 (Paper.Lib.fst_mem_of_mem_listArcs heM) h1] at heM
    exact heM
  have hin : ∀ v ∈ C, v ∈ M₀ := cycle_closed hC (fun v => v ∈ M₀) ⟨_, List.getElem_mem _, hC0⟩
    (fun e he h1 => Paper.Lib.snd_mem_of_mem_listArcs (hall e he h1))
  exact cycle_not_strict hC (fun v => M₀.idxOf v) (fun e he => by
    have := idxOf_of_mem_listArcs (hnd M₀ hM₀) (hall e he (hin _ (cycle_mem_of_arc hC he).1))
    omega)

end CycleFacts

/-- `Q[st(Q), x]` (`listPrefixTo Q x`) of a list `Q` without repetitions ends at `x` (derived from the
claim `sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`, applied to `Q` as a path of the
digraph `listGraph Q` that it forms). -/
theorem endsAt_listPrefixTo (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {Q : List V} {x : V}
    (hQ : Q.Nodup) (hx : x ∈ Q) : EndsAt (listPrefixTo Q x) x :=
  (listPrefixTo_facts hC (Paper.Lib.isPath_listGraph_of_nodup (List.ne_nil_of_mem hx) hQ) hx).2.2.1

/-- `Q[y, en(Q)]` (`listSuffixFrom Q y`) of a list `Q` without repetitions starts at `y` (derived from
the claim `sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`, applied to `Q` as a path of the
digraph `listGraph Q` that it forms). -/
theorem startsAt_listSuffixFrom (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {Q : List V}
    {y : V} (hQ : Q.Nodup) (hy : y ∈ Q) : StartsAt (listSuffixFrom Q y) y :=
  (listSuffixFrom_facts hC (Paper.Lib.isPath_listGraph_of_nodup (List.ne_nil_of_mem hy) hQ) hy).2.1

/-- The vertices and arcs of `Q[st(Q), x]` (`listPrefixTo Q x`) are vertices and arcs of the path `Q`
(derived from the claim `sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem listPrefixTo_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q : List V} {x : V} (hQ : IsPath D Q) (hx : x ∈ Q) :
    (listGraph (listPrefixTo Q x)).IsSubgraph (listGraph Q) := by
  obtain ⟨s, hs⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hsx : s = x ∨ Precedes Q s x := by
    by_cases h : s = x
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.StartsAt.precedes hs hx h)
  rw [show listPrefixTo Q x = subpath Q s x from (Paper.Lib.subpath_eq_take hs x).symm]
  exact (hC V D Q s x hQ (Paper.Lib.StartsAt.mem hs) hsx).2.2.2

/-- The vertices and arcs of `Q[y, en(Q)]` (`listSuffixFrom Q y`) are vertices and arcs of the path `Q`
(derived from the claim `sec_prelim_digraphs.subpath_wd`, taken as the argument `hC`). -/
theorem listSuffixFrom_isSubgraph (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {D : Digraph V}
    {Q : List V} {y : V} (hQ : IsPath D Q) (hy : y ∈ Q) :
    (listGraph (listSuffixFrom Q y)).IsSubgraph (listGraph Q) := by
  obtain ⟨t, ht⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hyt : y = t ∨ Precedes Q y t := by
    by_cases h : y = t
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.EndsAt.precedes ht hy h)
  rw [show listSuffixFrom Q y = subpath Q y t from (Paper.Lib.subpath_eq_drop hQ.2 ht hy).symm]
  exact (hC V D Q y t hQ hy hyt).2.2.2

/-- Vertices and traversed arcs of the piece `T_g` of a move (uses the end of `X_g[st, x]` and the start
of `X_{g+1}[y, en]`, derived from the claim `sec_prelim_digraphs.subpath_wd`, and the end of a
concatenation, derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem liftPiece_move_facts (hS : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {p : WLData V} {X J : ℕ → List V} {g : ℕ} {x y : V}
    (hnd : (refSegment (X g) (p.S g)).Nodup) (hnd' : (refSegment (X (g + 1)) (p.S g)).Nodup)
    (hw : X (g + 1) ≠ X g) (hx : StartsAt (J g) x) (hy : EndsAt (J g) y)
    (hxS : x ∈ refSegment (X g) (p.S g)) (hyS : y ∈ refSegment (X (g + 1)) (p.S g)) :
    (∀ v, v ∈ liftPiece p X J g ↔ v ∈ listPrefixTo (refSegment (X g) (p.S g)) x ∨ v ∈ J g ∨
      v ∈ listSuffixFrom (refSegment (X (g + 1)) (p.S g)) y) ∧
    (∀ e, e ∈ listArcs (liftPiece p X J g) ↔
      e ∈ listArcs (listPrefixTo (refSegment (X g) (p.S g)) x) ∨ e ∈ listArcs (J g) ∨
      e ∈ listArcs (listSuffixFrom (refSegment (X (g + 1)) (p.S g)) y)) := by
  rw [liftPiece_move hw hx hy]
  have h1 := endsAt_listPrefixTo hS hnd hxS
  have h2 := startsAt_listSuffixFrom hS hnd' hyS
  have h3 : EndsAt (concat (listPrefixTo (refSegment (X g) (p.S g)) x) (J g)) y :=
    endsAt_append_tail hC h1 hx hy
  refine ⟨fun v => ?_, fun e => ?_⟩
  · rw [Paper.Lib.mem_concat h3 h2, Paper.Lib.mem_concat h1 hx, or_assoc]
  · rw [Paper.Lib.mem_listArcs_concat h3 h2, Paper.Lib.mem_listArcs_concat h1 hx, or_assoc]

/-- The vertices and traversed arcs of a reference lie on paths of the linkages `𝓛_μ` and
`𝓟_μ` (uses the claim `sec_prelim_digraphs.concat_wd`, through `temporal_refs_pieces` and
`refPiece_facts`). -/
theorem ref_piece_cases (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {D : Digraph V} {p : WLData V} {w m : ℕ} {L : ℕ → Finset (List V)}
    (hT : TemporalSetting D p w m L)
    (hLse : ∀ μ, 1 ≤ μ → μ ≤ m → starts (L μ) = p.A μ ∧ ends (L μ) = p.B μ)
    (hPse : ∀ g, 1 ≤ g → g < m → starts (p.P g) = p.B g ∧ ends (p.P g) = p.A (g + 1))
    {R : List V} (hR : R ∈ references p L 1 m) :
    (∀ v ∈ R, (∃ μ, 1 ≤ μ ∧ μ ≤ m ∧ ∃ Y ∈ L μ, v ∈ Y) ∨
      (∃ μ, 1 ≤ μ ∧ μ < m ∧ ∃ M ∈ p.P μ, v ∈ M)) ∧
    (∀ e ∈ listArcs R, (∃ μ, 1 ≤ μ ∧ μ ≤ m ∧ ∃ Y ∈ L μ, e ∈ listArcs Y) ∨
      (∃ μ, 1 ≤ μ ∧ μ < m ∧ ∃ M ∈ p.P μ, e ∈ listArcs M)) := by
  obtain ⟨Q, -, hQne, hpieces, hRe⟩ := temporal_refs_pieces hC hT hLse hPse hR
  obtain ⟨-, hmem, harc⟩ := refPiece_facts hC (p := p) (L := L) hQne hT.1
  have hcase : ∀ k, 1 ≤ k → k ≤ 2 * m - 1 →
      (∃ μ, 1 ≤ μ ∧ μ ≤ m ∧ refPiece p L Q k ∈ L μ) ∨
      (∃ μ, 1 ≤ μ ∧ μ < m ∧ refPiece p L Q k ∈ p.P μ) := by
    intro k h1 h2
    obtain ⟨μ, rfl | rfl⟩ : ∃ μ, k = 2 * μ - 1 ∨ k = 2 * μ := ⟨(k + 1) / 2, by omega⟩
    · exact Or.inl ⟨μ, by omega, by omega, hpieces.1 μ (by omega) (by omega)⟩
    · exact Or.inr ⟨μ, by omega, by omega, hpieces.2.1 μ (by omega) (by omega)⟩
  refine ⟨fun v hv => ?_, fun e he => ?_⟩
  · rw [hRe] at hv
    obtain ⟨k, h1, h2, hk⟩ := (hmem v).1 hv
    rcases hcase k h1 h2 with ⟨μ, a, b, c⟩ | ⟨μ, a, b, c⟩
    · exact Or.inl ⟨μ, a, b, _, c, hk⟩
    · exact Or.inr ⟨μ, a, b, _, c, hk⟩
  · rw [hRe] at he
    obtain ⟨k, h1, h2, hk⟩ := (harc e).1 he
    rcases hcase k h1 h2 with ⟨μ, a, b, c⟩ | ⟨μ, a, b, c⟩
    · exact Or.inl ⟨μ, a, b, _, c, hk⟩
    · exact Or.inr ⟨μ, a, b, _, c, hk⟩

/-- `refPathOn` is a contiguous part of the reference, given the uniqueness of `def:s3-temporal`
(the claim `def_s3_temporal.joins`) as a hypothesis (also uses the claim `sec_prelim_digraphs.concat_wd`,
through `temporal_refs_pieces` and `refPiece_facts`). -/
theorem refPathOn_infix (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {D : Digraph V} {p : WLData V} {w m : ℕ} {L : ℕ → Finset (List V)}
    (hT : TemporalSetting D p w m L)
    (hLse : ∀ μ, 1 ≤ μ → μ ≤ m → starts (L μ) = p.A μ ∧ ends (L μ) = p.B μ)
    (hPse : ∀ g, 1 ≤ g → g < m → starts (p.P g) = p.B g ∧ ends (p.P g) = p.A (g + 1))
    {R : List V} (hR : R ∈ references p L 1 m) {g : ℕ} (hg1 : 1 ≤ g) (hgm : g < m)
    (huniq : ∀ M ∈ p.P g, (∀ v ∈ M, v ∈ R) → M = refPathOn (p.P g) R) :
    refPathOn (p.P g) R <:+: R := by
  obtain ⟨Q, -, hQne, hpieces, hRe⟩ := temporal_refs_pieces hC hT hLse hPse hR
  obtain ⟨hinf, hmem, -⟩ := refPiece_facts hC (p := p) (L := L) hQne hT.1
  have h1 := huniq _ (hpieces.2.1 g hg1 hgm) (fun v hv => by
    rw [hRe]; exact (hmem v).2 ⟨2 * g, by omega, by omega, hv⟩)
  rw [← h1, hRe]; exact hinf (2 * g) (by omega) (by omega)

theorem mem_linkGraph_verts' {Rs : Finset (List V)} {v : V} :
    v ∈ (linkGraph Rs).verts ↔ ∃ Q ∈ Rs, v ∈ Q := by
  simp [linkGraph, Paper.Lib.Digraph.biUnion_verts]

theorem mem_part_verts' {p : WLData V} {i j : ℕ} {v : V} :
    v ∈ (p.part i j).verts ↔
      (∃ h, i ≤ h ∧ h ≤ j ∧ v ∈ (p.S h).verts) ∨ (∃ g, i ≤ g ∧ g < j ∧ ∃ Q ∈ p.P g, v ∈ Q) := by
  simp only [WLData.part, Paper.Lib.Digraph.union_verts, Paper.Lib.Digraph.biUnion_verts,
    Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, linkGraph, Paper.Lib.mem_listGraph_verts,
    Finset.mem_Ico, and_assoc]
  constructor
  · rintro (⟨h, h1, h2, h3⟩ | ⟨Q, ⟨g, h1, h2, h3⟩, h4⟩)
    · exact Or.inl ⟨h, h1, h2, h3⟩
    · exact Or.inr ⟨g, h1, h2, Q, h3, h4⟩
  · rintro (⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, h3, h4⟩)
    · exact Or.inl ⟨h, h1, h2, h3⟩
    · exact Or.inr ⟨Q, ⟨g, h1, h2, h3⟩, h4⟩

theorem part_verts_mono {p : WLData V} {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j ≤ j') {v : V}
    (hv : v ∈ (p.part i j).verts) : v ∈ (p.part i' j').verts := by
  rcases mem_part_verts'.1 hv with ⟨h, h1, h2, h3⟩ | ⟨g, h1, h2, Q, h3, h4⟩
  · exact mem_part_verts'.2 (Or.inl ⟨h, by omega, by omega, h3⟩)
  · exact mem_part_verts'.2 (Or.inr ⟨g, by omega, by omega, Q, h3, h4⟩)

theorem startsAt_or_endsAt_of_not_inner {Q : List V} (hQ : Q.Nodup) {x : V} (hx : x ∈ Q)
    (h : x ∉ innerVerts Q) : StartsAt Q x ∨ EndsAt Q x := by
  by_contra hc
  rw [not_or] at hc
  exact h ((Paper.Lib.mem_innerVerts_iff hQ).2 ⟨hx, hc.1, hc.2⟩)

/-- The entries of a list without repetitions other than the first and the last are inner. -/
theorem getElem_mem_innerVerts {M : List V} (hM : M.Nodup) {t : ℕ} (ht0 : 0 < t)
    (ht : t + 1 < M.length) : M[t] ∈ innerVerts M := by
  rw [Paper.Lib.mem_innerVerts_iff hM]
  refine ⟨List.getElem_mem _, fun h => ?_, fun h => ?_⟩
  · rw [StartsAt, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at h
    have := (List.Nodup.getElem_inj_iff hM).1 h
    omega
  · rw [EndsAt, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at h
    have := (List.Nodup.getElem_inj_iff hM).1 h
    omega

theorem startsAt_getElem_zero {M : List V} (h : 0 < M.length) : StartsAt M (M[0]) := by
  rw [StartsAt, List.head?_eq_getElem?, List.getElem?_eq_getElem]

theorem endsAt_getElem_last {M : List V} (h : 0 < M.length) : EndsAt M (M[M.length - 1]) := by
  rw [EndsAt, List.getLast?_eq_getElem?, List.getElem?_eq_getElem]

/-- In a list without repetitions, the successor of an entry is determined. -/
theorem listArcs_succ_eq {M : List V} (hM : M.Nodup) {s : ℕ} (hs : s + 1 < M.length) {c : V}
    (h : (M[s], c) ∈ listArcs M) : c = M[s + 1] := by
  obtain ⟨t, ht, he⟩ := mem_listArcs_iff_getElem'.1 h
  simp only [Prod.mk.injEq] at he
  have := (List.Nodup.getElem_inj_iff hM).1 he.1
  subst this; exact he.2

/-- In a list without repetitions, the predecessor of an entry is determined. -/
theorem listArcs_pred_eq {M : List V} (hM : M.Nodup) {s : ℕ} (hs : s < M.length) (hs0 : 0 < s)
    {c : V} (h : (c, M[s]) ∈ listArcs M) : c = M[s - 1] := by
  obtain ⟨t, ht, he⟩ := mem_listArcs_iff_getElem'.1 h
  simp only [Prod.mk.injEq] at he
  have := (List.Nodup.getElem_inj_iff hM).1 he.2
  have ht' : t = s - 1 := by omega
  subst ht'; exact he.1

theorem subpath_eq_of_infix {Q Y : List V} (hQ : Q.Nodup) (hY : Y <:+: Q) {u v : V} (hu : u ∈ Y)
    (hv : v ∈ Y) : subpath Q u v = subpath Y u v := by
  obtain ⟨A, B, rfl⟩ := hY
  have hnd := hQ
  rw [List.append_assoc, List.nodup_append] at hnd
  have huA : u ∉ A := fun h => hnd.2.2 u h u (List.mem_append_left _ hu) rfl
  have hvA : v ∉ A := fun h => hnd.2.2 v h v (List.mem_append_left _ hv) rfl
  have hidx : ∀ x, x ∉ A → x ∈ Y → (A ++ Y ++ B).idxOf x = A.length + Y.idxOf x := by
    intro x hxA hxY
    rw [List.append_assoc, List.idxOf_append_of_notMem hxA, List.idxOf_append_of_mem hxY]
  have hiu : Y.idxOf u < Y.length := List.idxOf_lt_length_of_mem hu
  have hiv : Y.idxOf v < Y.length := List.idxOf_lt_length_of_mem hv
  simp only [subpath]
  rw [hidx u huA hu, hidx v hvA hv, List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append_of_le_length hiu.le,
    show A.length + Y.idxOf v + 1 - (A.length + Y.idxOf u) = Y.idxOf v + 1 - Y.idxOf u by omega,
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- Cutting the first and the last piece of a five-fold concatenation. -/
theorem infix_concat5 {A w1 b c d w5 B : List V} (hw5 : w5 ≠ []) :
    concat (concat (concat (concat w1 b) c) d) w5 <:+:
      concat (concat (concat (concat (A ++ w1) b) c) d) (w5 ++ B) := by
  obtain ⟨z, w5', rfl⟩ := List.exists_cons_of_ne_nil hw5
  refine ⟨A, B, ?_⟩
  simp [List.append_assoc]

/-- Vertices and traversed arcs of a concatenation of three matching walks (uses the end of `a · b`,
derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem concat3_facts (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {a b c : List V} {x y : V} (ha : EndsAt a x) (hb : StartsAt b x)
    (hb' : EndsAt b y) (hc : StartsAt c y) :
    (∀ z, z ∈ concat (concat a b) c ↔ z ∈ a ∨ z ∈ b ∨ z ∈ c) ∧
    (∀ e, e ∈ listArcs (concat (concat a b) c) ↔
      e ∈ listArcs a ∨ e ∈ listArcs b ∨ e ∈ listArcs c) := by
  have hab : EndsAt (concat a b) y := endsAt_append_tail hC ha hb hb'
  refine ⟨fun z => ?_, fun e => ?_⟩
  · rw [Paper.Lib.mem_concat hab hc, Paper.Lib.mem_concat ha hb, or_assoc]
  · rw [Paper.Lib.mem_listArcs_concat hab hc, Paper.Lib.mem_listArcs_concat ha hb, or_assoc]

/-- Vertices and traversed arcs of a concatenation of five matching walks (uses the ends of the partial
concatenations, derived from the claim `sec_prelim_digraphs.concat_wd`). -/
theorem concat5_facts (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    {a b c d e : List V} {x₁ x₂ x₃ x₄ : V} (ha : EndsAt a x₁)
    (hb : StartsAt b x₁) (hb' : EndsAt b x₂) (hc : StartsAt c x₂) (hc' : EndsAt c x₃)
    (hd : StartsAt d x₃) (hd' : EndsAt d x₄) (he : StartsAt e x₄) :
    (∀ z, z ∈ concat (concat (concat (concat a b) c) d) e ↔
      z ∈ a ∨ z ∈ b ∨ z ∈ c ∨ z ∈ d ∨ z ∈ e) ∧
    (∀ f, f ∈ listArcs (concat (concat (concat (concat a b) c) d) e) ↔
      f ∈ listArcs a ∨ f ∈ listArcs b ∨ f ∈ listArcs c ∨ f ∈ listArcs d ∨ f ∈ listArcs e) := by
  have h1 : EndsAt (concat a b) x₂ := endsAt_append_tail hC ha hb hb'
  have h2 : EndsAt (concat (concat a b) c) x₃ := endsAt_append_tail hC h1 hc hc'
  have h3 : EndsAt (concat (concat (concat a b) c) d) x₄ := endsAt_append_tail hC h2 hd hd'
  refine ⟨fun z => ?_, fun f => ?_⟩
  · rw [Paper.Lib.mem_concat h3 he, Paper.Lib.mem_concat h2 hd, Paper.Lib.mem_concat h1 hc,
      Paper.Lib.mem_concat ha hb]
    tauto
  · rw [Paper.Lib.mem_listArcs_concat h3 he, Paper.Lib.mem_listArcs_concat h2 hd,
      Paper.Lib.mem_listArcs_concat h1 hc, Paper.Lib.mem_listArcs_concat ha hb]
    tauto

/-- A decidable form of "an `X`-`Y`-linkage of `S`". -/
abbrev LinkCheck (S : Digraph V) (X Y : Finset V) (R : Finset (List V)) : Prop :=
  (∀ Q ∈ R, ((Q ≠ [] ∧ (∀ v ∈ Q, v ∈ S.verts) ∧ Q.IsChain (fun a b => (a, b) ∈ S.arcs)) ∧ Q.Nodup) ∧
    (∃ x ∈ X, Q.head? = some x) ∧ (∃ y ∈ Y, Q.getLast? = some y)) ∧
  (∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset)

theorem isXYLinkage_of_check {S : Digraph V} {X Y : Finset V} {R : Finset (List V)}
    (h : LinkCheck S X Y R) : IsXYLinkage S X Y R :=
  ⟨⟨fun Q hQ => (h.1 Q hQ).1, fun Q hQ Q' hQ' hne => h.2 Q hQ Q' hQ' hne⟩,
    fun Q hQ => (h.1 Q hQ).2⟩

/-- Well-linkedness from an explicit choice of linkages, checked on all pairs of subsets. -/
theorem wellLinkedTo_of_check {S : Digraph V} {A B : Finset V}
    (f : Finset V → Finset V → Finset (List V))
    (h : ∀ X ∈ A.powerset, ∀ Y ∈ B.powerset, X.card = Y.card →
      LinkCheck S X Y (f X Y) ∧ (f X Y).card = X.card) : WellLinkedTo S A B := by
  intro X hX Y hY hc
  obtain ⟨h1, h2⟩ := h X (Finset.mem_powerset.2 hX) Y (Finset.mem_powerset.2 hY) hc
  exact ⟨f X Y, isXYLinkage_of_check h1, h2⟩

/-- In a digraph all of whose vertices lie on pairwise disjoint references, the hops are the arcs
between distinct references. -/
theorem isHop_iff_arc {S : Digraph V} {Rs : Finset (List V)} {R R' J : List V}
    (hcover : ∀ v ∈ S.verts, ∃ U ∈ Rs, v ∈ U)
    (hdisj : ∀ U ∈ Rs, ∀ U' ∈ Rs, ∀ z, z ∈ U → z ∈ U' → U = U') :
    IsHop S Rs R R' J ↔
      R ∈ Rs ∧ R' ∈ Rs ∧ R ≠ R' ∧ ∃ x ∈ R, ∃ y ∈ R', J = [x, y] ∧ (x, y) ∈ S.arcs := by
  constructor
  · rintro ⟨hR, hR', hne, hJ, ⟨x, hxR, hx⟩, ⟨y, hyR', hy⟩, hint⟩
    refine ⟨hR, hR', hne, x, hxR, y, hyR', ?_⟩
    obtain ⟨Q, rfl⟩ : ∃ Q, J = x :: Q := ⟨J.tail, Paper.Lib.StartsAt.eq_cons hx⟩
    match Q, hy, hJ with
    | [], hy, _ =>
      simp only [EndsAt, List.getLast?_singleton, Option.some.injEq] at hy
      subst hy; exact absurd (hdisj R hR R' hR' x hxR hyR') hne
    | [z], hy, hJ =>
      simp only [EndsAt, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      exact ⟨rfl, (Paper.Lib.isPath_pair.1 hJ)⟩
    | z :: z' :: T, hy, hJ =>
      exfalso
      have hz : z ∈ S.verts := Paper.Lib.IsPath.mem_verts hJ (by simp)
      obtain ⟨U, hU, hzU⟩ := hcover z hz
      have hzin : z ∈ innerVerts (x :: z :: z' :: T) := by
        rw [Paper.Lib.mem_innerVerts_iff hJ.2]
        refine ⟨by simp, fun h => ?_, fun h => ?_⟩
        · simp only [StartsAt, List.head?_cons, Option.some.injEq] at h
          have := hJ.2; simp only [List.nodup_cons, List.mem_cons] at this; exact this.1 (Or.inl h)
        · have h' : EndsAt (z :: z' :: T) z := (Paper.Lib.endsAt_cons_of_ne_nil (by simp)).1 h
          have h'' : EndsAt (z' :: T) z := (Paper.Lib.endsAt_cons_of_ne_nil (by simp)).1 h'
          have := hJ.2
          simp only [List.nodup_cons, List.mem_cons] at this
          exact this.2.1 (List.mem_cons.1 (Paper.Lib.EndsAt.mem h''))
      exact Finset.disjoint_left.1 (hint U hU) hzin (Paper.Lib.mem_listGraph_verts.2 hzU)
  · rintro ⟨hR, hR', hne, x, hxR, y, hyR', rfl, hxy⟩
    refine ⟨hR, hR', hne, Paper.Lib.isPath_pair.2 hxy, ⟨x, hxR, rfl⟩, ⟨y, hyR', rfl⟩, fun U _ => ?_⟩
    unfold InternallyDisjoint; simp

/-- A set closed under the arcs contains every walk that starts in it. -/
theorem walk_closed_set {G : Digraph V} {T : Finset V}
    (hcl : ∀ e ∈ G.arcs, e.1 ∈ T → e.2 ∈ T) :
    ∀ {Q : List V} {x : V}, IsWalk G Q → StartsAt Q x → x ∈ T → ∀ v ∈ Q, v ∈ T
  | [], _, hQ, _, _ => absurd rfl hQ.1
  | [a], x, _, hx, hxT => by
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hx
    subst hx; intro v hv; simp at hv; subst hv; exact hxT
  | a :: b :: T', x, hQ, hx, hxT => by
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hx
    subst hx
    have hab := (Paper.Lib.isWalk_cons_cons.1 hQ).1
    have hbT := hcl _ hab hxT
    have ih := walk_closed_set hcl (Paper.Lib.isWalk_cons_cons.1 hQ).2 (by simp [StartsAt]) hbT
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hxT
    · exact ih v hv

/-! ### The instance of `fig:s3-hops` -/

/-- The three references of the instance (vertices `0, …, 15`). -/
def hopsR1 : List ℕ := [0, 1, 2, 3]
/-- See `hopsR1`. -/
def hopsR2 : List ℕ := [4, 5, 6, 7, 8, 9, 10, 11]
/-- See `hopsR1`. -/
def hopsR3 : List ℕ := [12, 13, 14, 15]

/-- The arcs of the cluster: the references, the four hops of the figure, and one arc from
`R²` back to `R²` (needed for well-linkedness; it is not a hop). -/
def hopsArcs : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (12, 13),
    (13, 14), (14, 15), (6, 13), (1, 7), (9, 2), (14, 10), (10, 5)}

/-- The cluster of the instance. -/
def hopsS : Digraph ℕ where
  verts := Finset.range 16
  arcs := hopsArcs
  arcs_sub := by decide
  loopless := by decide

/-- The paths used for well-linkedness. -/
def hopsPath : ℕ → ℕ → List ℕ
  | 0, 3 => [0, 1, 2, 3]
  | 0, 11 => [0, 1, 7, 8, 9, 10, 11]
  | 0, 15 => [0, 1, 7, 8, 9, 10, 5, 6, 13, 14, 15]
  | 4, 3 => [4, 5, 6, 7, 8, 9, 2, 3]
  | 4, 11 => [4, 5, 6, 7, 8, 9, 10, 11]
  | 4, 15 => [4, 5, 6, 13, 14, 15]
  | 12, 3 => [12, 13, 14, 10, 5, 6, 7, 8, 9, 2, 3]
  | 12, 11 => [12, 13, 14, 10, 11]
  | 12, 15 => [12, 13, 14, 15]
  | _, _ => []

/-- The interfaces. -/
def hopsA : Finset ℕ := {0, 4, 12}
/-- See `hopsA`. -/
def hopsB : Finset ℕ := {3, 11, 15}

/-- The linkage chosen for `X ⊆ A`, `Y ⊆ B`: the order-preserving matching. -/
def hopsF (X Y : Finset ℕ) : Finset (List ℕ) :=
  ((hopsA ×ˢ hopsB).filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y ∧
    (X.filter (· < e.1)).card = (Y.filter (· < e.2)).card)).image (fun e => hopsPath e.1 e.2)

theorem hops_wl : WellLinkedTo hopsS hopsA hopsB :=
  wellLinkedTo_of_check hopsF (by decide)

end Paper.Lib.Stage3a1
