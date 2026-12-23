import Paper.Lib.WebContract
import Paper.Defs.Time

/-!
# Split webs with a minimal horizontal linkage lift from butterfly minors

Helpers for the proof of `Paper.Statements.sec_intro.webs_questions.q64_remark` (the remark of
[HKMM26b, Section 6] for Question 6.4, restricted to `c ≥ h`, lines 328-330). None of these
statements is a claim of the paper. Line 330 gives the argument in the cylindrical grid: keep `h` of
the horizontal paths of the web of [HKMM26b, Observation 6.1]; they form a linkage that is minimal
with respect to the vertical paths, hence weakly `h`-minimal by [HKMM26b, Observation 2.6]. Neither
the paper nor [HKMM26b] argues the step from the butterfly minor (the grid) to the digraph `D` that
contains it. This file supplies that step for the minimality of the horizontal linkage, which is
then turned into weak minimality in `D` itself by Observation 2.6.

The main result is `HasSplitWebMin.of_isButterflyMinor`: if `M` is a butterfly minor of `D` and `M`
has a split web (`Paper.Lib.WebSplit.IsSplitWeb`) with `a` horizontal and `b` vertical paths whose
horizontal linkage is minimal with respect to the union of its vertical paths (`IsMinimalWrt`, the
notion of `def:minimal`, which is word for word [HKMM26b, Definition 2.4]), then so has `D`
(`HasSplitWebMin`). `HasSplitWebMin.toHKMM` converts the split web into a `2`-horizontal web of
[HKMM26b]. By the definition of butterfly minors (`def:butterfly`), the result is the composition
of three steps.

* Isomorphisms (`HasSplitWebMin.of_isIso`), and more generally maps `g` that are injective on the
  vertices and send arcs to arcs (`HasSplitWebMin.of_map`): all paths are mapped vertex by vertex. A
  rerouting linkage of the mapped paths that avoids an arc `g x g y` is pulled back along the inverse
  of `g` to a rerouting linkage of the original paths that avoids `xy` (`isMinimalWrt_map`).
* One butterfly contraction (`HasSplitWebMin.of_contract`, `isMinimalWrt_lift`). Let `uv` be a
  contractible arc of `F` and `G` the contraction, in which the merged vertex is named `u`. Every path
  of `G` is lifted as in `Paper.Lib.WebContract` (`lift`): the merged vertex becomes a block `[u]`,
  `[v]` or `[u, v]`, and every arc `xy` of `G` becomes one fixed arc `sig F u v x y` of `F`, the same
  for all paths. So every arc other than `uv` of the union of the lifted paths is the fixed lift of the
  merged pair of its ends. Let `r` (`rdrop`) be `u` if `uv` is the only arc of `F` leaving `u`, and `v`
  otherwise (then `uv` is the only arc entering `v`). No lifted path starts or ends at `r`, so a path
  from the starts to the ends of the lifted linkage that passes through `r` traverses the arc `uv`.
  The projection `projL` drops `r` from a list and renames `v` into `u`; it maps a rerouting linkage
  of the lifted paths that avoids an arc `e'` to a rerouting linkage of the paths of `G` with the same
  order that avoids the arc `ē` of `G`, where `e' = sig ē`, or, if `e' = uv`, `ē` is the arc of the
  horizontal path entering `u` (first case) or leaving `u` (second case) whose lift goes through `uv`.
  This contradicts the minimality in `G`. A choice of the lifted arcs that depends on the path can
  break minimality; the fixed lift `sig` is what makes the projection avoid `ē`.
* Subgraphs (`HasSplitWebMin.mono`): minimality does not involve the ambient digraph.

The lifted paths are paths of `F` by the definitions of walks and paths (consecutive entries are arcs,
no repeated entry); no claim of Section 3 is used.
-/

namespace Paper.Lib.WebMinimal

open Paper.Defs Paper.Lib Paper.Lib.WebSplit Paper.Lib.WebContract

/-! ### Split webs with a minimal horizontal linkage -/

section Def

variable {V : Type} [DecidableEq V]

/-- `D` has a split web (`Paper.Lib.WebSplit.IsSplitWeb`) with `a` horizontal and `b` vertical paths
whose horizontal linkage is minimal (`IsMinimalWrt`, the notion of `def:minimal` and of
[HKMM26b, Definition 2.4]) with respect to the union of its vertical paths. -/
def HasSplitWebMin (D : Digraph V) (a b : ℕ) : Prop :=
  ∃ (H1 H2 : Fin a → List V) (V1 V2 : Fin b → List V), IsSplitWeb D H1 H2 V1 V2 ∧
    IsMinimalWrt (linkGraph (Finset.univ.image fun j => V1 j ++ V2 j))
      (Finset.univ.image fun i => H1 i ++ H2 i)

/-- **Subgraphs.** Minimality does not involve the ambient digraph. -/
theorem HasSplitWebMin.mono {F D : Digraph V} (hFD : F.IsSubgraph D) {a b : ℕ}
    (h : HasSplitWebMin F a b) : HasSplitWebMin D a b := by
  obtain ⟨H1, H2, V1, V2, hw, hmin⟩ := h
  exact ⟨H1, H2, V1, V2, hw.mono hFD, hmin⟩

/-- **Conversion.** A split web with a minimal horizontal linkage gives a `2`-horizontal web of
[HKMM26b] with `a` horizontal and `b` vertical paths whose horizontal linkage is minimal with respect
to its vertical paths. -/
theorem HasSplitWebMin.toHKMM {D : Digraph V} {a b : ℕ} (h : HasSplitWebMin D a b) :
    ∃ 𝓗 𝓥 : Finset (List V), IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 ∧
      IsMinimalWrt (linkGraph 𝓥) 𝓗 ∧ 𝓗.card = a ∧ 𝓥.card = b := by
  obtain ⟨H1, H2, V1, V2, hw, hmin⟩ := h
  exact ⟨_, _, hw.isTwoHorizontalWeb, hmin,
    card_image_of_pairwise_disjoint (fun i => by simp [(hw.1 i).2.1]) hw.2.2.1,
    card_image_of_pairwise_disjoint (fun j => by simp [(hw.2.1 j).2.1]) hw.2.2.2.1⟩

end Def

/-! ### The projection of a list through the merged vertex -/

section Proj

variable {V : Type} [DecidableEq V] {u v r : V}

/-- The projection of a list of `F` to the contraction of `uv`: the entry `r` (one of `u`, `v`) is
dropped, and `v` is renamed `u`. -/
def projL (u v r : V) (Q : List V) : List V := (Q.filter fun z => z ≠ r).map (mergeInto u v)

/-- The entries of the projection: the merged entries other than `r`. -/
theorem mem_projL {Q : List V} {z : V} :
    z ∈ projL u v r Q ↔ ∃ y ∈ Q, y ≠ r ∧ mergeInto u v y = z := by
  simp [projL, List.mem_map, List.mem_filter, and_assoc]

/-- The merging is injective on the entries other than `r`. -/
theorem merge_inj (hr : r = u ∨ r = v) {x y : V} (hx : x ≠ r) (hy : y ≠ r)
    (h : mergeInto u v x = mergeInto u v y) : x = y := by
  unfold mergeInto at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · subst h1 h
    rcases hr with rfl | rfl
    · exact absurd rfl hy
    · exact absurd rfl hx
  · subst h2 h
    rcases hr with rfl | rfl
    · exact absurd rfl hx
    · exact absurd rfl hy
  · exact h

/-- The projection of a list without repetition has no repetition. -/
theorem projL_nodup (hr : r = u ∨ r = v) {Q : List V} (hQ : Q.Nodup) : (projL u v r Q).Nodup := by
  unfold projL
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hQ.filter _)
  rw [List.mem_filter, decide_eq_true_eq] at hx hy
  exact merge_inj hr hx.2 hy.2 hxy

/-- If the first entry is not `r`, the projection starts at its merged image. -/
theorem projL_head? {Q : List V} {s : V} (hs : Q.head? = some s) (hsr : s ≠ r) :
    (projL u v r Q).head? = some (mergeInto u v s) := by
  obtain ⟨Q₀, rfl⟩ : ∃ Q₀, Q = s :: Q₀ := ⟨_, StartsAt.eq_cons hs⟩
  simp [projL, hsr]

/-- If the last entry is not `r`, the projection ends at its merged image. -/
theorem projL_getLast? {Q : List V} {t : V} (ht : Q.getLast? = some t) (htr : t ≠ r) :
    (projL u v r Q).getLast? = some (mergeInto u v t) := by
  obtain ⟨Q₀, rfl⟩ : ∃ Q₀, Q = Q₀ ++ [t] := ⟨_, EndsAt.eq_dropLast_append ht⟩
  simp [projL, List.filter_append, htr]

/-- The projection of a non-empty list in which `r` occurs only next to the other vertex of `uv`
is non-empty. -/
theorem projL_ne_nil (huv : u ≠ v) {Q : List V} (hQ : Q ≠ [])
    (hQr : r ∈ Q → (u, v) ∈ listArcs Q) : projL u v r Q ≠ [] := by
  intro h0
  have hnil : ∀ z ∈ Q, z = r := by
    intro z hz
    by_contra hzr
    have : mergeInto u v z ∈ projL u v r Q := mem_projL.2 ⟨z, hz, hzr, rfl⟩
    rw [h0] at this; simp at this
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil Q hQ
  have hrQ : r ∈ Q := hnil z hz ▸ hz
  have huv' := hQr hrQ
  have hu := hnil u (fst_mem_of_mem_listArcs huv')
  have hv := hnil v (snd_mem_of_mem_listArcs huv')
  exact huv (hu.trans hv.symm)

/-- The pairs of consecutive entries of the projection are the merged arcs of `Q` other than `uv`,
provided that `r` occurs in `Q` only next to the other vertex of `uv`. -/
theorem listArcs_projL (huv : u ≠ v) (hr : r = u ∨ r = v) {Q : List V} (hQ : Q.Nodup)
    (hQr : r ∈ Q → (u, v) ∈ listArcs Q) {e : V × V} (he : e ∈ listArcs (projL u v r Q)) :
    ∃ f ∈ listArcs Q, f ≠ (u, v) ∧ e = (mergeInto u v f.1, mergeInto u v f.2) := by
  by_cases hrQ : r ∈ Q
  · obtain ⟨A, B, hAB⟩ := mem_listArcs_iff_infix.1 (hQr hrQ)
    have hQ' : Q = A ++ u :: v :: B := by rw [← hAB]; simp
    subst hQ'
    have hnd := hQ
    rw [List.nodup_append] at hnd
    obtain ⟨hA, hB', hAB'⟩ := hnd
    have huA : u ∉ A := fun h' => hAB' u h' u List.mem_cons_self rfl
    have hvA : v ∉ A := fun h' => hAB' v h' v (by simp) rfl
    have hu₂ : u ∉ v :: B := (List.nodup_cons.1 hB').1
    have hvB : v ∉ B := (List.nodup_cons.1 (List.nodup_cons.1 hB').2).1
    have huB : u ∉ B := fun h' => hu₂ (List.mem_cons_of_mem _ h')
    have hrA : r ∉ A := by rcases hr with rfl | rfl <;> assumption
    have hrB : r ∉ B := by rcases hr with rfl | rfl <;> assumption
    have hfA : A.filter (fun z => z ≠ r) = A :=
      List.filter_eq_self.2 fun z hz => by
        rw [decide_eq_true_eq]; rintro rfl; exact hrA hz
    have hfB : B.filter (fun z => z ≠ r) = B :=
      List.filter_eq_self.2 fun z hz => by
        rw [decide_eq_true_eq]; rintro rfl; exact hrB hz
    have hmA : A.map (mergeInto u v) = A := by
      conv_rhs => rw [← List.map_id A]
      exact List.map_congr_left fun z hz => merge_of_ne fun h' => hvA (h' ▸ hz)
    have hmB : B.map (mergeInto u v) = B := by
      conv_rhs => rw [← List.map_id B]
      exact List.map_congr_left fun z hz => merge_of_ne fun h' => hvB (h' ▸ hz)
    have hproj : projL u v r (A ++ u :: v :: B) = (A ++ [u]) ++ B := by
      unfold projL
      rw [List.filter_append, hfA, List.filter_cons, List.filter_cons, hfB]
      rcases hr with rfl | rfl
      · simp [huv.symm, hmA, hmB, merge_v]
      · simp [huv, hmA, hmB, merge_u]
    rw [hproj] at he
    have hinf1 : A ++ [u] <:+: A ++ u :: v :: B := ⟨[], v :: B, by simp⟩
    have hinf2 : v :: B <:+: A ++ u :: v :: B := ⟨A ++ [u], [], by simp⟩
    rcases mem_listArcs_append.1 he with he | he | ⟨h1, h2⟩
    · refine ⟨e, listArcs_subset_of_infix hinf1 he, ?_, ?_⟩
      · rintro rfl
        have := snd_mem_of_mem_listArcs he
        simp only [List.mem_append, List.mem_singleton] at this
        rcases this with h' | h'
        · exact hvA h'
        · exact huv h'.symm
      · have h1 := fst_mem_of_mem_listArcs he
        have h2 := snd_mem_of_mem_listArcs he
        have hnv : ∀ z ∈ A ++ [u], z ≠ v := by
          intro z hz h'
          subst h'
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | hz
          · exact hvA hz
          · exact huv hz.symm
        rw [merge_of_ne (hnv _ h1), merge_of_ne (hnv _ h2)]
    · refine ⟨e, listArcs_subset_of_infix
        (List.IsInfix.trans ⟨[v], [], by simp⟩ hinf2) he, ?_, ?_⟩
      · rintro rfl; exact huB (fst_mem_of_mem_listArcs he)
      · have h1 := fst_mem_of_mem_listArcs he
        have h2 := snd_mem_of_mem_listArcs he
        rw [merge_of_ne fun h' => hvB (by rw [← h']; exact h1),
          merge_of_ne fun h' => hvB (by rw [← h']; exact h2)]
    · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at h1
      obtain ⟨B', rfl⟩ : ∃ B', B = e.2 :: B' := ⟨_, StartsAt.eq_cons h2⟩
      refine ⟨(v, e.2), listArcs_subset_of_infix hinf2 (by simp), fun h' => huv
        (Prod.ext_iff.1 h').1.symm, ?_⟩
      rw [merge_v, merge_of_ne fun h' => hvB (by rw [← h']; exact List.mem_cons_self), h1]
  · have hf : Q.filter (fun z => z ≠ r) = Q :=
      List.filter_eq_self.2 fun z hz => by
        rw [decide_eq_true_eq]; rintro rfl; exact hrQ hz
    unfold projL at he
    rw [hf, listArcs_map_eq] at he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    refine ⟨f, hf, ?_, rfl⟩
    rintro rfl
    rcases hr with rfl | rfl
    · exact hrQ (fst_mem_of_mem_listArcs hf)
    · exact hrQ (snd_mem_of_mem_listArcs hf)

omit [DecidableEq V] in
/-- An entry other than the last one has a successor. -/
theorem exists_succ_of_ne_getLast {Q : List V} {x t : V} (hx : x ∈ Q) (ht : Q.getLast? = some t)
    (hxt : x ≠ t) : ∃ z, (x, z) ∈ listArcs Q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  cases B with
  | nil => simp at ht; exact absurd ht hxt
  | cons b B => exact ⟨b, mem_listArcs_iff_infix.2 ⟨A, B, by simp⟩⟩

omit [DecidableEq V] in
/-- An entry other than the first one has a predecessor. -/
theorem exists_pred_of_ne_head {Q : List V} {x s : V} (hx : x ∈ Q) (hs : Q.head? = some s)
    (hxs : x ≠ s) : ∃ z, (z, x) ∈ listArcs Q := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hA : A ≠ [] := by rintro rfl; simp at hs; exact hxs hs
  obtain ⟨z, hz⟩ := exists_endsAt hA
  obtain ⟨A', rfl⟩ : ∃ A', A = A' ++ [z] := ⟨_, EndsAt.eq_dropLast_append hz⟩
  exact ⟨z, mem_listArcs_iff_infix.2 ⟨A', B, by simp⟩⟩

end Proj

/-! ### One butterfly contraction: the lifted paths through the merged vertex -/

section Contract

variable {V : Type} [DecidableEq V] {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs}

/-- The vertex dropped by the projection: `u` if `uv` is the only arc leaving `u`, `v` otherwise. No
lifted path starts or ends at it, and a path of the union of the lifted paths through it traverses
`uv`. -/
def rdrop (F : Digraph V) (u v : V) : V := if CaseA F u v then u else v

/-- `rdrop` is `u` or `v`. -/
theorem rdrop_eq : rdrop F u v = u ∨ rdrop F u v = v := by
  unfold rdrop; split_ifs <;> simp

/-- `rdrop` is `u` if `uv` is the only arc leaving `u`. -/
theorem rdrop_of_caseA (hA : CaseA F u v) : rdrop F u v = u := ite_eq_left hA

/-- `rdrop` is `v` otherwise. -/
theorem rdrop_of_not_caseA (hA : ¬ CaseA F u v) : rdrop F u v = v := ite_eq_right hA

/-- The first entry of a list without repetition has no predecessor. -/
theorem predOf_eq_none_of_head? {P : List V} (hnd : P.Nodup) (hP : P.head? = some u) :
    predOf u P = none := by
  rcases hp : predOf u P with _ | a
  · rfl
  · exfalso
    have harc := predOf_sound hp
    obtain ⟨P₀, rfl⟩ : ∃ P₀, P = u :: P₀ := ⟨_, StartsAt.eq_cons hP⟩
    exact (List.nodup_cons.1 hnd).1 (snd_mem_tail_of_mem_listArcs harc)

/-- The last entry of a list without repetition has no successor. -/
theorem succOf_eq_none_of_getLast? {P : List V} (hnd : P.Nodup) (hP : P.getLast? = some u) :
    succOf u P = none := by
  rcases hp : succOf u P with _ | b
  · rfl
  · exfalso
    have harc := succOf_sound hp
    obtain ⟨P₀, rfl⟩ : ∃ P₀, P = P₀ ++ [u] := ⟨_, EndsAt.eq_dropLast_append hP⟩
    have huP : u ∉ P₀ := fun h' => (List.nodup_append.1 hnd).2.2 u h' u (by simp) rfl
    rcases mem_listArcs_append.1 harc with h' | h' | ⟨h1, -⟩
    · exact huP (fst_mem_of_mem_listArcs h')
    · simp at h'
    · exact huP (List.mem_of_getLast? h1)

/-- The arcs traversed by the lift of a path: the arc `uv` inside the block `[u, v]` of the merged
vertex, or the fixed lift `sig F u v x y` of an arc `xy` of the path. -/
theorem listArcs_lift' (hc : IsContractibleArc F u v) {P : List V}
    (hP : IsPath (contract F u v h) P) {e : V × V} (he : e ∈ listArcs (lift F u v P)) :
    (e = (u, v) ∧ u ∈ P ∧ alphaP F u v P ≠ betaP F u v P) ∨
      ∃ x y, (x, y) ∈ listArcs P ∧ e = sig F u v x y := by
  rcases mem_listArcs_flatMap (blockFn_ne_nil P) he with ⟨w, hw, hw'⟩ | ⟨x, y, hxy, h1, h2⟩
  · left
    have he' := listArcs_blockFn hw'
    refine ⟨he', ?_⟩
    by_cases hwu : w = u
    · subst hwu
      refine ⟨hw, fun hab => ?_⟩
      rw [blockFn_self] at hw'
      unfold blk at hw'
      rw [ite_eq_left hab] at hw'
      simp at hw'
    · rw [blockFn_of_ne hwu] at hw'
      simp at hw'
  · right
    obtain ⟨j1, j2⟩ := blockFn_join hc (IsPath.nodup hP) hxy
    rw [j1, Option.some.injEq] at h1
    rw [j2, Option.some.injEq] at h2
    exact ⟨x, y, hxy, Prod.ext h1.symm h2.symm⟩

/-- The first vertex of a lifted path is not `rdrop` and merges into the first vertex of the path. -/
theorem head_lift (hc : IsContractibleArc F u v) {P : List V} (hP : IsPath (contract F u v h) P)
    {s : V} (hs : (lift F u v P).head? = some s) :
    s ≠ rdrop F u v ∧ P.head? = some (mergeInto u v s) := by
  have huv : u ≠ v := F.loopless _ h
  obtain ⟨w, hw⟩ := exists_startsAt (IsPath.ne_nil hP)
  have hwv : w ≠ v :=
    (ne_v_of_mem_contract_verts (IsPath.mem_verts hP (List.mem_of_mem_head? hw))).1
  unfold lift at hs
  rw [head?_flatMap (blockFn_ne_nil P) hw] at hs
  by_cases hwu : w = u
  · subst hwu
    rw [blockFn_self, blk_head? hc, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, ?_⟩
    · unfold rdrop
      split_ifs with hA
      · simp only [alphaP, predOf_eq_none_of_head? (IsPath.nodup hP) hw, Option.elim,
          hub_of_caseA hA]
        exact huv.symm
      · rw [alphaP_of_not_caseA hc hA]; exact huv
    · rcases alphaP_eq (F := F) (u := w) (v := v) P with h' | h' <;> rw [h']
      · rw [merge_u]; exact hw
      · rw [merge_v]; exact hw
  · rw [blockFn_of_ne hwu] at hs
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, by rw [merge_of_ne hwv]; exact hw⟩
    rcases rdrop_eq (F := F) (u := u) (v := v) with h' | h' <;> rw [h'] <;> assumption

/-- The last vertex of a lifted path is not `rdrop` and merges into the last vertex of the path. -/
theorem getLast_lift (hc : IsContractibleArc F u v) {P : List V} (hP : IsPath (contract F u v h) P)
    {t : V} (ht : (lift F u v P).getLast? = some t) :
    t ≠ rdrop F u v ∧ P.getLast? = some (mergeInto u v t) := by
  have huv : u ≠ v := F.loopless _ h
  obtain ⟨w, hw⟩ := exists_endsAt (IsPath.ne_nil hP)
  have hwv : w ≠ v :=
    (ne_v_of_mem_contract_verts (IsPath.mem_verts hP (List.mem_of_getLast? hw))).1
  unfold lift at ht
  rw [getLast?_flatMap (blockFn_ne_nil P) hw] at ht
  by_cases hwu : w = u
  · subst hwu
    rw [blockFn_self, blk_getLast? hc, Option.some.injEq] at ht
    subst ht
    refine ⟨?_, ?_⟩
    · unfold rdrop
      split_ifs with hA
      · rw [betaP_of_caseA hA]; exact huv.symm
      · simp only [betaP, succOf_eq_none_of_getLast? (IsPath.nodup hP) hw, Option.elim,
          hub_of_not_caseA hA]
        exact huv
    · rcases betaP_eq (F := F) (u := w) (v := v) P with h' | h' <;> rw [h']
      · rw [merge_u]; exact hw
      · rw [merge_v]; exact hw
  · rw [blockFn_of_ne hwu] at ht
    simp only [List.getLast?_singleton, Option.some.injEq] at ht
    subst ht
    refine ⟨?_, by rw [merge_of_ne hwv]; exact hw⟩
    rcases rdrop_eq (F := F) (u := u) (v := v) with h' | h' <;> rw [h'] <;> assumption

variable {𝓟 : Finset (List V)}

/-- An arc of the union of the lifted paths is an arc of `F`; it is `uv` or the fixed lift of its
merged pair, which is an arc of the union of the paths of the contraction. -/
theorem lift_arc (hc : IsContractibleArc F u v) (hP : ∀ P ∈ 𝓟, IsPath (contract F u v h) P)
    {f : V × V} (hf : f ∈ (linkGraph (𝓟.image (lift F u v))).arcs) :
    f ∈ F.arcs ∧ (f = (u, v) ∨
      ((mergeInto u v f.1, mergeInto u v f.2) ∈ (linkGraph 𝓟).arcs ∧
        f = sig F u v (mergeInto u v f.1) (mergeInto u v f.2))) := by
  obtain ⟨Q, hQ, hfQ⟩ := mem_linkGraph_arcs.1 hf
  obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hQ
  have hfl := (mem_listGraph_arcs.1 hfQ).1
  refine ⟨IsPath.mem_arcs (isPath_lift hc (hP P hPm)) hfl, ?_⟩
  rcases listArcs_lift hc (IsPath.nodup (hP P hPm)) hfl with rfl | ⟨x, y, hxy, rfl⟩
  · exact Or.inl rfl
  · right
    obtain ⟨m1, m2⟩ := merge_sig (IsPath.mem_arcs (hP P hPm) hxy)
    rw [m1, m2]
    exact ⟨mem_linkGraph_arcs.2 ⟨P, hPm, mem_listGraph_arcs.2
      ⟨hxy, IsWalk.fst_ne_snd (hP P hPm).1 hxy⟩⟩, rfl⟩

/-- The fixed lift of an arc of the union of the paths is an arc of the union of the lifted paths. -/
theorem sig_mem_linkGraph_lift (hc : IsContractibleArc F u v)
    (hP : ∀ P ∈ 𝓟, IsPath (contract F u v h) P) {x y : V} (hxy : (x, y) ∈ (linkGraph 𝓟).arcs) :
    sig F u v x y ∈ (linkGraph (𝓟.image (lift F u v))).arcs := by
  obtain ⟨P, hPm, hxyP⟩ := mem_linkGraph_arcs.1 hxy
  have hxy' := (mem_listGraph_arcs.1 hxyP).1
  have hsF : sig F u v x y ∈ F.arcs := sig_mem_arcs (IsPath.mem_arcs (hP P hPm) hxy')
  exact mem_linkGraph_arcs.2 ⟨lift F u v P, Finset.mem_image_of_mem _ hPm,
    mem_listGraph_arcs.2 ⟨sig_mem_listArcs_lift hc (IsPath.nodup (hP P hPm)) hxy',
      F.loopless _ hsF⟩⟩

/-- If the block of a path through `u` is `[u, v]`, the arc `uv` is an arc of the union of the lifted
paths. -/
theorem uv_mem_linkGraph_lift (huv : u ≠ v) {P : List V} (hPm : P ∈ 𝓟) (hu : u ∈ P)
    (hne : alphaP F u v P ≠ betaP F u v P) :
    (u, v) ∈ (linkGraph (𝓟.image (lift F u v))).arcs :=
  mem_linkGraph_arcs.2 ⟨lift F u v P, Finset.mem_image_of_mem _ hPm,
    mem_listGraph_arcs.2 ⟨uv_mem_listArcs_lift hu hne, huv⟩⟩

/-- A vertex of the union of the lifted paths merges into a vertex of the union of the paths. -/
theorem lift_vert (hP : ∀ P ∈ 𝓟, IsPath (contract F u v h) P) {z : V}
    (hz : z ∈ (linkGraph (𝓟.image (lift F u v))).verts) :
    mergeInto u v z ∈ (linkGraph 𝓟).verts := by
  rw [linkGraph_verts, mem_linkVerts] at hz
  obtain ⟨Q, hQ, hzQ⟩ := hz
  obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hQ
  exact mem_linkVerts_of_mem hPm (merge_mem_of_mem_lift (hP P hPm) hzQ)

/-- A start of the lifted linkage is not `rdrop` and merges into a start of the linkage. -/
theorem lift_starts (hc : IsContractibleArc F u v) (hP : ∀ P ∈ 𝓟, IsPath (contract F u v h) P)
    {s : V} (hs : s ∈ starts (𝓟.image (lift F u v))) :
    s ≠ rdrop F u v ∧ mergeInto u v s ∈ starts 𝓟 := by
  obtain ⟨Q, hQ, hsQ⟩ := mem_starts.1 hs
  obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hQ
  obtain ⟨h1, h2⟩ := head_lift hc (hP P hPm) hsQ
  exact ⟨h1, mem_starts_of_startsAt hPm h2⟩

/-- An end of the lifted linkage is not `rdrop` and merges into an end of the linkage. -/
theorem lift_ends (hc : IsContractibleArc F u v) (hP : ∀ P ∈ 𝓟, IsPath (contract F u v h) P)
    {t : V} (ht : t ∈ ends (𝓟.image (lift F u v))) :
    t ≠ rdrop F u v ∧ mergeInto u v t ∈ ends 𝓟 := by
  obtain ⟨Q, hQ, htQ⟩ := mem_ends.1 ht
  obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hQ
  obtain ⟨h1, h2⟩ := getLast_lift hc (hP P hPm) htQ
  exact ⟨h1, mem_ends_of_endsAt hPm h2⟩

/-- Lifting is injective on a linkage of the contraction. -/
theorem card_image_lift (hL : IsLinkage (contract F u v h) 𝓟) :
    (𝓟.image (lift F u v)).card = 𝓟.card := by
  refine Finset.card_image_of_injOn fun P₁ h₁ P₂ h₂ h12 => ?_
  have hP₁ := hL.1 P₁ h₁
  have hP₂ := hL.1 P₂ h₂
  obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _
    (flatMap_ne_nil (blockFn_ne_nil (F := F) (u := u) (v := v) P₁) (IsPath.ne_nil hP₁))
  have hz₂ : z ∈ lift F u v P₂ := by
    have : z ∈ lift F u v P₁ := hz
    rwa [show lift F u v P₁ = lift F u v P₂ from h12] at this
  exact IsLinkage.eq_of_mem hL h₁ h₂ (merge_mem_of_mem_lift hP₁ hz) (merge_mem_of_mem_lift hP₂ hz₂)

/-- **Minimality lifts through one butterfly contraction.** Let `𝓗` be a linkage and `𝓦` a family of
paths of the contraction of the contractible arc `uv` of `F`, with `𝓗` minimal with respect to `𝓦`.
Then the lifted linkage is minimal with respect to the lifted family. A rerouting linkage `L'` of the
lifted paths that avoids an arc `e'` projects (`projL`) to a rerouting linkage of the paths of the
contraction that avoids the arc `ē` of which `e'` is the fixed lift (if `e' = uv`: the arc entering
`u`, or the arc leaving `u`, of the path whose lift traverses `uv`); every arc other than `uv` of the
union of the lifted paths is the fixed lift `sig` of its merged pair, independently of the path. -/
theorem isMinimalWrt_lift (hc : IsContractibleArc F u v) {𝓗 𝓦 : Finset (List V)}
    (hH : IsLinkage (contract F u v h) 𝓗) (hW : ∀ P ∈ 𝓦, IsPath (contract F u v h) P)
    (hmin : IsMinimalWrt (linkGraph 𝓦) 𝓗) :
    IsMinimalWrt (linkGraph (𝓦.image (lift F u v))) (𝓗.image (lift F u v)) := by
  have huv : u ≠ v := F.loopless _ h
  have hHp : ∀ P ∈ 𝓗, IsPath (contract F u v h) P := hH.1
  have hr : rdrop F u v = u ∨ rdrop F u v = v := rdrop_eq
  rintro e' he'H he'W ⟨L', ⟨⟨hL'p, hL'd⟩, hL'xy⟩, hL'c⟩
  -- the arcs of the paths of `L'`
  have harc : ∀ Q' ∈ L', ∀ f ∈ listArcs Q', f ≠ e' ∧ f ∈ F.arcs ∧ (f = (u, v) ∨
      ((mergeInto u v f.1, mergeInto u v f.2) ∈ (linkUnion 𝓗 (linkGraph 𝓦)).arcs ∧
        f = sig F u v (mergeInto u v f.1) (mergeInto u v f.2))) := by
    intro Q' hQ' f hf
    have hf' := IsPath.mem_arcs (hL'p Q' hQ') hf
    simp only [Digraph.deleteArc_arcs, Finset.mem_erase, linkUnion, Digraph.union_arcs,
      Finset.mem_union] at hf'
    obtain ⟨hne, hf'⟩ := hf'
    refine ⟨hne, ?_⟩
    simp only [linkUnion, Digraph.union_arcs, Finset.mem_union]
    rcases hf' with hf' | hf'
    · obtain ⟨h1, h2⟩ := lift_arc hc hHp hf'
      exact ⟨h1, h2.imp_right fun h3 => ⟨Or.inl h3.1, h3.2⟩⟩
    · obtain ⟨h1, h2⟩ := lift_arc hc hW hf'
      exact ⟨h1, h2.imp_right fun h3 => ⟨Or.inr h3.1, h3.2⟩⟩
  -- a path of `L'` through `rdrop` traverses `uv`
  have hP2 : ∀ Q' ∈ L', rdrop F u v ∈ Q' → (u, v) ∈ listArcs Q' := by
    intro Q' hQ' hrQ
    obtain ⟨⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := hL'xy Q' hQ'
    by_cases hA : CaseA F u v
    · have hru := rdrop_of_caseA hA
      rw [hru] at hrQ
      have ht' := (lift_ends hc hHp ht).1
      rw [hru] at ht'
      obtain ⟨z, hz⟩ := exists_succ_of_ne_getLast hrQ hQt fun h' => ht' h'.symm
      have := hA _ (harc Q' hQ' _ hz).2.1 rfl
      rwa [this] at hz
    · have hrv := rdrop_of_not_caseA hA
      rw [hrv] at hrQ
      have hs' := (lift_starts hc hHp hs).1
      rw [hrv] at hs'
      obtain ⟨z, hz⟩ := exists_pred_of_ne_head hrQ hQs fun h' => hs' h'.symm
      have := hc.2.resolve_left hA _ (harc Q' hQ' _ hz).2.1 rfl
      rwa [this] at hz
  -- the arc `ē` of the contraction that the projection avoids
  obtain ⟨eb, hebH, hebW, havoid⟩ : ∃ eb, eb ∈ (linkGraph 𝓗).arcs ∧ eb ∉ (linkGraph 𝓦).arcs ∧
      ∀ Q' ∈ L', ∀ f ∈ listArcs Q', f ≠ (u, v) →
        (mergeInto u v f.1, mergeInto u v f.2) ≠ eb := by
    obtain ⟨Q0, hQ0, he'Q0⟩ := mem_linkGraph_arcs.1 he'H
    obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.1 hQ0
    have hP0p := hHp P0 hP0
    rcases listArcs_lift' hc hP0p (mem_listGraph_arcs.1 he'Q0).1 with ⟨rfl, -, hne0⟩ |
      ⟨x0, y0, hxy0, rfl⟩
    · by_cases hA : CaseA F u v
      · -- `uv` is the only arc leaving `u`: `ē` is the arc of `P0` entering `u`
        have hα : alphaP F u v P0 = u := (alphaP_betaP_of_ne hc hne0).1
        obtain ⟨x, hxu, hαx⟩ := exists_pred_of_alphaP_ne_hub (P := P0)
          (by rw [hα, hub_of_caseA hA]; exact huv)
        have hαu : alpha F u v x = u := hαx ▸ hα
        refine ⟨(x, u), mem_linkGraph_arcs.2 ⟨P0, hP0, mem_listGraph_arcs.2
          ⟨hxu, IsWalk.fst_ne_snd hP0p.1 hxu⟩⟩, ?_, ?_⟩
        · intro hW'
          obtain ⟨W0, hW0, hxuW⟩ := mem_linkGraph_arcs.1 hW'
          have hxuW' := (mem_listGraph_arcs.1 hxuW).1
          have h1 : alphaP F u v W0 = u :=
            (alphaP_of_mem_listArcs (IsPath.nodup (hW W0 hW0)) hxuW').trans hαu
          have h2 := betaP_of_caseA hA W0
          exact he'W (uv_mem_linkGraph_lift huv hW0 (snd_mem_of_mem_listArcs hxuW')
            (by rw [h1, h2]; exact huv))
        · intro Q' hQ' f hf hfuv heq
          obtain ⟨-, -, hf3⟩ := harc Q' hQ' f hf
          rcases hf3 with hf3 | ⟨-, hf3⟩
          · exact hfuv hf3
          simp only [Prod.mk.injEq] at heq
          rw [heq.1, heq.2] at hf3
          have hfs : f = (x, u) := by rw [hf3]; simp [sig, hαu]
          rw [hfs] at hf
          have hrQ : rdrop F u v ∈ Q' := by
            rw [rdrop_of_caseA hA]; exact snd_mem_of_mem_listArcs hf
          exact (harc Q' hQ' _ (hP2 Q' hQ' hrQ)).1 rfl
      · -- `uv` is the only arc entering `v`: `ē` is the arc of `P0` leaving `u`
        have hβ : betaP F u v P0 = v := (alphaP_betaP_of_ne hc hne0).2
        obtain ⟨y, huy, hβy⟩ := exists_succ_of_betaP_ne_hub (P := P0)
          (by rw [hβ, hub_of_not_caseA hA]; exact huv.symm)
        have hβv : beta F u v y = v := hβy ▸ hβ
        have hyu : y ≠ u := fun h' => ne_of_mem_listArcs_nodup (IsPath.nodup hP0p) huy h'.symm
        refine ⟨(u, y), mem_linkGraph_arcs.2 ⟨P0, hP0, mem_listGraph_arcs.2
          ⟨huy, IsWalk.fst_ne_snd hP0p.1 huy⟩⟩, ?_, ?_⟩
        · intro hW'
          obtain ⟨W0, hW0, huyW⟩ := mem_linkGraph_arcs.1 hW'
          have huyW' := (mem_listGraph_arcs.1 huyW).1
          have h1 : betaP F u v W0 = v :=
            (betaP_of_mem_listArcs (IsPath.nodup (hW W0 hW0)) huyW').trans hβv
          have h2 := alphaP_of_not_caseA hc hA W0
          exact he'W (uv_mem_linkGraph_lift huv hW0 (fst_mem_of_mem_listArcs huyW')
            (by rw [h1, h2]; exact huv))
        · intro Q' hQ' f hf hfuv heq
          obtain ⟨-, -, hf3⟩ := harc Q' hQ' f hf
          rcases hf3 with hf3 | ⟨-, hf3⟩
          · exact hfuv hf3
          simp only [Prod.mk.injEq] at heq
          rw [heq.1, heq.2] at hf3
          have hfs : f = (v, y) := by rw [hf3]; simp [sig, hyu, hβv]
          rw [hfs] at hf
          have hrQ : rdrop F u v ∈ Q' := by
            rw [rdrop_of_not_caseA hA]; exact fst_mem_of_mem_listArcs hf
          exact (harc Q' hQ' _ (hP2 Q' hQ' hrQ)).1 rfl
    · -- `e'` is the fixed lift of the arc `ē = x0 y0` of `P0`
      refine ⟨(x0, y0), mem_linkGraph_arcs.2 ⟨P0, hP0, mem_listGraph_arcs.2
        ⟨hxy0, IsWalk.fst_ne_snd hP0p.1 hxy0⟩⟩, fun hW' => he'W (sig_mem_linkGraph_lift hc hW hW'),
        ?_⟩
      intro Q' hQ' f hf hfuv heq
      obtain ⟨hfe, -, hf3⟩ := harc Q' hQ' f hf
      rcases hf3 with hf3 | ⟨-, hf3⟩
      · exact hfuv hf3
      simp only [Prod.mk.injEq] at heq
      rw [heq.1, heq.2] at hf3
      exact hfe hf3
  -- the projection of `L'` contradicts the minimality of `𝓗`
  apply hmin eb hebH hebW
  refine ⟨L'.image (projL u v (rdrop F u v)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
    have hQ'p := hL'p Q' hQ'
    refine ⟨isWalk_iff_listArcs.2 ⟨projL_ne_nil huv (IsPath.ne_nil hQ'p) (hP2 Q' hQ'), ?_, ?_⟩,
      projL_nodup hr (IsPath.nodup hQ'p)⟩
    · intro z hz
      obtain ⟨y, hy, -, rfl⟩ := mem_projL.1 hz
      have hy' := IsPath.mem_verts hQ'p hy
      simp only [Digraph.deleteArc_verts, linkUnion, Digraph.union_verts, Finset.mem_union] at hy' ⊢
      rcases hy' with hy' | hy'
      · exact Or.inl (lift_vert hHp hy')
      · exact Or.inr (lift_vert hW hy')
    · intro e he
      obtain ⟨f, hf, hfuv, rfl⟩ := listArcs_projL huv hr (IsPath.nodup hQ'p) (hP2 Q' hQ') he
      obtain ⟨-, -, hf3⟩ := harc Q' hQ' f hf
      rcases hf3 with hf3 | ⟨hf3, -⟩
      · exact absurd hf3 hfuv
      simp only [Digraph.deleteArc_arcs, Finset.mem_erase]
      exact ⟨havoid Q' hQ' f hf hfuv, hf3⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨Q₁', hQ₁', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₁)
    obtain ⟨Q₂', hQ₂', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₂)
    have hne' : Q₁' ≠ Q₂' := fun h' => hne (by rw [h'])
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [List.mem_toFinset] at hz₁ hz₂
    obtain ⟨y₁, hy₁, hy₁r, rfl⟩ := mem_projL.1 hz₁
    obtain ⟨y₂, hy₂, hy₂r, hy⟩ := mem_projL.1 hz₂
    obtain rfl := merge_inj hr hy₂r hy₁r hy
    exact Finset.disjoint_left.1 (hL'd hQ₁' hQ₂' hne') (List.mem_toFinset.2 hy₁)
      (List.mem_toFinset.2 hy₂)
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := hL'xy Q' hQ'
    obtain ⟨hs1, hs2⟩ := lift_starts hc hHp hs
    obtain ⟨ht1, ht2⟩ := lift_ends hc hHp ht
    exact ⟨⟨_, hs2, projL_head? hQs hs1⟩, ⟨_, ht2, projL_getLast? hQt ht1⟩⟩
  · rw [Finset.card_image_of_injOn, hL'c, card_image_lift hH]
    intro Q₁ hQ₁ Q₂ hQ₂ h12
    by_contra hne
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _
      (projL_ne_nil huv (IsPath.ne_nil (hL'p Q₁ hQ₁)) (hP2 Q₁ hQ₁))
    have hz₂ : z ∈ projL u v (rdrop F u v) Q₂ := by
      have h12' : projL u v (rdrop F u v) Q₁ = projL u v (rdrop F u v) Q₂ := h12
      rwa [← h12']
    obtain ⟨y₁, hy₁, hy₁r, rfl⟩ := mem_projL.1 hz
    obtain ⟨y₂, hy₂, hy₂r, hy⟩ := mem_projL.1 hz₂
    obtain rfl := merge_inj hr hy₂r hy₁r hy
    exact Finset.disjoint_left.1 (hL'd hQ₁ hQ₂ hne) (List.mem_toFinset.2 hy₁)
      (List.mem_toFinset.2 hy₂)

end Contract

section ContractWeb

variable {V : Type} [DecidableEq V] {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs}

/-- **One butterfly contraction.** If the contraction of a contractible arc `uv` of `F` has a split
web with a minimal horizontal linkage, then so has `F` (the lifted web, `isSplitWeb_lift`). -/
theorem HasSplitWebMin.of_contract (hc : IsContractibleArc F u v) {a b : ℕ}
    (hG : HasSplitWebMin (contract F u v h) a b) : HasSplitWebMin F a b := by
  obtain ⟨H1, H2, V1, V2, hw, hmin⟩ := hG
  refine ⟨_, _, _, _, isSplitWeb_lift hc hw, ?_⟩
  have e1 : (Finset.univ.image fun i => (H1 i).flatMap (blockFn F u v (H1 i ++ H2 i)) ++
      (H2 i).flatMap (blockFn F u v (H1 i ++ H2 i))) =
      (Finset.univ.image fun i => H1 i ++ H2 i).image (lift F u v) := by
    rw [Finset.image_image]
    congr 1
    funext i
    exact List.flatMap_append.symm
  have e2 : (Finset.univ.image fun j => (V1 j).flatMap (blockFn F u v (V1 j ++ V2 j)) ++
      (V2 j).flatMap (blockFn F u v (V1 j ++ V2 j))) =
      (Finset.univ.image fun j => V1 j ++ V2 j).image (lift F u v) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact List.flatMap_append.symm
  rw [e1, e2]
  refine isMinimalWrt_lift hc (isLinkage_image (fun i => (hw.1 i).1) hw.2.2.1) ?_ hmin
  intro P hP
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hP
  exact (hw.2.1 j).1

/-- **Sequences of butterfly contractions.** -/
theorem HasSplitWebMin.of_butterflyContracts {F G : Digraph V} (hFG : ButterflyContracts F G)
    {a b : ℕ} (hG : HasSplitWebMin G a b) : HasSplitWebMin F a b := by
  induction hFG with
  | refl F => exact hG
  | step F G u v h hc _ ih => exact HasSplitWebMin.of_contract hc (ih hG)

end ContractWeb

/-! ### Maps that are injective on the vertices and preserve arcs; isomorphisms -/

section Maps

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- A split web is carried along a map `g` from `M` to `G` that is injective on the vertices of `M`,
maps vertices to vertices and arcs to arcs (the split-web part of
`Paper.Lib.WebContract.HasSplitWebCert.of_map`). -/
theorem isSplitWeb_map {M : Digraph W} {G : Digraph V} (g : W → V)
    (hinj : Set.InjOn g M.verts) (hv : ∀ x ∈ M.verts, g x ∈ G.verts)
    (ha : ∀ x y, (x, y) ∈ M.arcs → (g x, g y) ∈ G.arcs) {a b : ℕ}
    {H1 H2 : Fin a → List W} {V1 V2 : Fin b → List W} (hw : IsSplitWeb M H1 H2 V1 V2) :
    IsSplitWeb G (fun i => (H1 i).map g) (fun i => (H2 i).map g) (fun j => (V1 j).map g)
      (fun j => (V2 j).map g) := by
  obtain ⟨hH, hV, hHd, hVd, hS⟩ := hw
  have hpath : ∀ {P : List W}, IsPath M P → IsPath G (P.map g) := by
    intro P hP
    obtain ⟨hne, hPv, hPa⟩ := isWalk_iff_listArcs.1 hP.1
    refine ⟨isWalk_iff_listArcs.2 ⟨by simpa using hne, fun z hz => ?_, fun e he => ?_⟩,
      List.Nodup.map_on (fun x hx y hy hxy => hinj (hPv x hx) (hPv y hy) hxy) hP.2⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      exact hv x (hPv x hx)
    · rw [listArcs_map_eq] at he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.1 he
      exact ha x y (hPa _ hxy)
  have hcommon : ∀ {P Q : List W}, (∀ x ∈ P, x ∈ M.verts) → (∀ x ∈ Q, x ∈ M.verts) → ∀ z,
      z ∈ P.map g → z ∈ Q.map g → ∃ x ∈ P, x ∈ Q ∧ z = g x := by
    intro P Q hP hQ z hzP hzQ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hzP
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hzQ
    exact ⟨x, hx, (hinj (hQ y hy) (hP x hx) hxy) ▸ hy, rfl⟩
  have hHv : ∀ i, ∀ x ∈ H1 i ++ H2 i, x ∈ M.verts := fun i x hx => IsPath.mem_verts (hH i).1 hx
  have hVv : ∀ j, ∀ x ∈ V1 j ++ V2 j, x ∈ M.verts := fun j x hx => IsPath.mem_verts (hV j).1 hx
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun j => ⟨?_, ?_, ?_⟩, fun i i' hii' => ?_,
      fun j j' hjj' => ?_, fun i j => ⟨?_, ?_, ?_⟩⟩
  · beta_reduce; rw [← List.map_append]; exact hpath (hH i).1
  · simpa using (hH i).2.1
  · simpa using (hH i).2.2
  · beta_reduce; rw [← List.map_append]; exact hpath (hV j).1
  · simpa using (hV j).2.1
  · simpa using (hV j).2.2
  · beta_reduce; rw [← List.map_append, ← List.map_append, Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset] at hz hz'
    obtain ⟨x, hx, hx', -⟩ := hcommon (hHv i) (hHv i') z hz hz'
    exact Finset.disjoint_left.1 (hHd i i' hii') (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hx')
  · beta_reduce; rw [← List.map_append, ← List.map_append, Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset] at hz hz'
    obtain ⟨x, hx, hx', -⟩ := hcommon (hVv j) (hVv j') z hz hz'
    exact Finset.disjoint_left.1 (hVd j j' hjj') (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hx')
  · obtain ⟨x, hx1, hx2⟩ := (hS i j).1
    exact ⟨g x, List.mem_map_of_mem hx1, List.mem_map_of_mem hx2⟩
  · intro z hz hzH
    beta_reduce at hz hzH ⊢
    rw [← List.map_append] at hzH
    obtain ⟨x, hx, hxH, rfl⟩ := hcommon (fun x hx => hVv j x (List.mem_append_right _ hx)) (hHv i)
      z hz hzH
    exact List.mem_map_of_mem ((hS i j).2.1 x hx hxH)
  · obtain ⟨x, hx1, hx2⟩ := (hS i j).2.2
    exact ⟨g x, List.mem_map_of_mem hx1, List.mem_map_of_mem hx2⟩

/-- **Minimality is carried along maps that are injective on the vertices.** A rerouting linkage of
the mapped paths is pulled back along the inverse of `g` on `V(M)`. -/
theorem isMinimalWrt_map {M : Digraph W} (g : W → V) (hinj : Set.InjOn g M.verts)
    {𝓗 𝓦 : Finset (List W)} (hH : IsLinkage M 𝓗) (hW : ∀ P ∈ 𝓦, IsPath M P)
    (hmin : IsMinimalWrt (linkGraph 𝓦) 𝓗) :
    IsMinimalWrt (linkGraph (𝓦.image (List.map g))) (𝓗.image (List.map g)) := by
  have hHp : ∀ P ∈ 𝓗, IsPath M P := hH.1
  rintro e' he'H he'W ⟨L', ⟨⟨hL'p, hL'd⟩, hL'xy⟩, hL'c⟩
  -- the arcs of the union of the mapped paths
  have harcs : ∀ {𝓟 : Finset (List W)}, (∀ P ∈ 𝓟, IsPath M P) → ∀ {f : V × V},
      f ∈ (linkGraph (𝓟.image (List.map g))).arcs → ∃ x y, (x, y) ∈ (linkGraph 𝓟).arcs ∧
        x ∈ M.verts ∧ y ∈ M.verts ∧ f = (g x, g y) := by
    intro 𝓟 hP f hf
    obtain ⟨Q, hQ, hfQ⟩ := mem_linkGraph_arcs.1 hf
    obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hQ
    have hfl := (mem_listGraph_arcs.1 hfQ).1
    rw [listArcs_map_eq] at hfl
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.1 hfl
    exact ⟨x, y, mem_linkGraph_arcs.2 ⟨P, hPm, mem_listGraph_arcs.2
      ⟨hxy, IsWalk.fst_ne_snd (hP P hPm).1 hxy⟩⟩,
      IsPath.mem_verts (hP P hPm) (fst_mem_of_mem_listArcs hxy),
      IsPath.mem_verts (hP P hPm) (snd_mem_of_mem_listArcs hxy), rfl⟩
  have hverts : ∀ {𝓟 : Finset (List W)}, (∀ P ∈ 𝓟, IsPath M P) → ∀ {z : V},
      z ∈ (linkGraph (𝓟.image (List.map g))).verts → ∃ x ∈ (linkGraph 𝓟).verts,
        x ∈ M.verts ∧ z = g x := by
    intro 𝓟 hP z hz
    rw [linkGraph_verts, mem_linkVerts] at hz
    obtain ⟨Q, hQ, hzQ⟩ := hz
    obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hzQ
    exact ⟨x, mem_linkVerts_of_mem hPm hx, IsPath.mem_verts (hP P hPm) hx, rfl⟩
  -- the arc `ē` of `M` that is mapped to `e'`
  obtain ⟨x0, y0, hxy0, hx0, hy0, rfl⟩ := harcs hHp he'H
  have : Nonempty W := ⟨x0⟩
  set gi := Function.invFunOn g M.verts with hgi
  have hgig : ∀ x ∈ M.verts, gi (g x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  -- every vertex of the union of the mapped paths is the image of a vertex of `M`
  have hUv : ∀ z ∈ (linkUnion (𝓗.image (List.map g)) (linkGraph (𝓦.image (List.map g)))).verts,
      gi z ∈ (linkUnion 𝓗 (linkGraph 𝓦)).verts ∧ g (gi z) = z := by
    intro z hz
    simp only [linkUnion, Digraph.union_verts, Finset.mem_union] at hz ⊢
    rcases hz with hz | hz
    · obtain ⟨x, hx, hxM, rfl⟩ := hverts hHp hz
      rw [hgig x hxM]; exact ⟨Or.inl hx, rfl⟩
    · obtain ⟨x, hx, hxM, rfl⟩ := hverts hW hz
      rw [hgig x hxM]; exact ⟨Or.inr hx, rfl⟩
  have hL'v : ∀ Q' ∈ L', ∀ z ∈ Q', gi z ∈ (linkUnion 𝓗 (linkGraph 𝓦)).verts ∧ g (gi z) = z :=
    fun Q' hQ' z hz => by
      have hz' := IsPath.mem_verts (hL'p Q' hQ') hz
      rw [Digraph.deleteArc_verts] at hz'
      exact hUv z hz'
  have hmapmap : ∀ Q' ∈ L', (Q'.map gi).map g = Q' := by
    intro Q' hQ'
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Q']
    exact List.map_congr_left fun z hz => (hL'v Q' hQ' z hz).2
  apply hmin (x0, y0) hxy0
  · intro hW'
    obtain ⟨W0, hW0, hW0'⟩ := mem_linkGraph_arcs.1 hW'
    have hl := (mem_listGraph_arcs.1 hW0').1
    refine he'W (mem_linkGraph_arcs.2 ⟨W0.map g, Finset.mem_image_of_mem _ hW0,
      mem_listGraph_arcs.2 ⟨?_, ?_⟩⟩)
    · rw [listArcs_map_eq]; exact List.mem_map_of_mem (f := Prod.map g g) hl
    · exact fun h' => (mem_listGraph_arcs.1 hW0').2 (hinj hx0 hy0 h')
  refine ⟨L'.image (List.map gi), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
    have hQ'p := hL'p Q' hQ'
    obtain ⟨hne, -, hQ'a⟩ := isWalk_iff_listArcs.1 hQ'p.1
    refine ⟨isWalk_iff_listArcs.2 ⟨by simpa using hne, fun z hz => ?_, fun e he => ?_⟩, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      exact (hL'v Q' hQ' y hy).1
    · rw [listArcs_map_eq] at he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
      have hf' := hQ'a f hf
      simp only [Digraph.deleteArc_arcs, Finset.mem_erase, linkUnion, Digraph.union_arcs,
        Finset.mem_union] at hf'
      obtain ⟨hfe, hf'⟩ := hf'
      simp only [Digraph.deleteArc_arcs, Finset.mem_erase, linkUnion, Digraph.union_arcs,
        Finset.mem_union, Prod.map]
      have key : ∀ {𝓟 : Finset (List W)}, (∀ P ∈ 𝓟, IsPath M P) →
          f ∈ (linkGraph (𝓟.image (List.map g))).arcs →
          (gi f.1, gi f.2) ≠ (x0, y0) ∧ (gi f.1, gi f.2) ∈ (linkGraph 𝓟).arcs := by
        intro 𝓟 hP hfP
        obtain ⟨x, y, hxy, hx, hy, rfl⟩ := harcs hP hfP
        simp only [hgig x hx, hgig y hy]
        refine ⟨fun h' => hfe ?_, hxy⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        rfl
      rcases hf' with hf' | hf'
      · exact ⟨(key hHp hf').1, Or.inl (key hHp hf').2⟩
      · exact ⟨(key hW hf').1, Or.inr (key hW hf').2⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hQ'p.2
      rw [← (hL'v Q' hQ' x hx).2, ← (hL'v Q' hQ' y hy).2, hxy]
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    obtain ⟨Q₁', hQ₁', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₁)
    obtain ⟨Q₂', hQ₂', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ₂)
    have hne' : Q₁' ≠ Q₂' := fun h' => hne (by rw [h'])
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [List.mem_toFinset] at hz₁ hz₂
    obtain ⟨y₁, hy₁, rfl⟩ := List.mem_map.1 hz₁
    obtain ⟨y₂, hy₂, hy⟩ := List.mem_map.1 hz₂
    have : y₂ = y₁ := by
      rw [← (hL'v Q₂' hQ₂' y₂ hy₂).2, ← (hL'v Q₁' hQ₁' y₁ hy₁).2, hy]
    subst this
    exact Finset.disjoint_left.1 (hL'd hQ₁' hQ₂' hne') (List.mem_toFinset.2 hy₁)
      (List.mem_toFinset.2 hy₂)
  · intro Q hQ
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨⟨s, hs, hQs⟩, ⟨t, ht, hQt⟩⟩ := hL'xy Q' hQ'
    obtain ⟨Ps, hPs, hPss⟩ := mem_starts.1 hs
    obtain ⟨P, hPm, rfl⟩ := Finset.mem_image.1 hPs
    obtain ⟨Pt, hPt, hPtt⟩ := mem_ends.1 ht
    obtain ⟨P', hP'm, rfl⟩ := Finset.mem_image.1 hPt
    obtain ⟨s0, hs0⟩ := exists_startsAt (IsPath.ne_nil (hHp P hPm))
    obtain ⟨t0, ht0⟩ := exists_endsAt (IsPath.ne_nil (hHp P' hP'm))
    have hs' : s = g s0 := by
      have : (P.map g).head? = some (g s0) := by
        rw [List.head?_map]; exact congrArg (Option.map g) hs0
      exact Option.some_injective _ (hPss.symm.trans this)
    have ht' : t = g t0 := by
      have : (P'.map g).getLast? = some (g t0) := by
        rw [List.getLast?_map]; exact congrArg (Option.map g) ht0
      exact Option.some_injective _ (hPtt.symm.trans this)
    refine ⟨⟨s0, mem_starts_of_startsAt hPm hs0, ?_⟩, ⟨t0, mem_ends_of_endsAt hP'm ht0, ?_⟩⟩
    · show (Q'.map gi).head? = some s0
      rw [List.head?_map, show Q'.head? = some s from hQs, hs']
      simp [hgig s0 (IsPath.mem_verts (hHp P hPm) (List.mem_of_mem_head? hs0))]
    · show (Q'.map gi).getLast? = some t0
      rw [List.getLast?_map, show Q'.getLast? = some t from hQt, ht']
      simp [hgig t0 (IsPath.mem_verts (hHp P' hP'm) (List.mem_of_getLast? ht0))]
  · rw [Finset.card_image_of_injOn, hL'c, Finset.card_image_of_injOn]
    · intro P₁ h₁ P₂ h₂ h12
      have h12' : P₁.map g = P₂.map g := h12
      have hl : ∀ P ∈ 𝓗, (P.map g).map gi = P := by
        intro P hP
        rw [List.map_map]
        conv_rhs => rw [← List.map_id P]
        exact List.map_congr_left fun z hz => hgig z (IsPath.mem_verts (hHp P hP) hz)
      rw [← hl P₁ h₁, ← hl P₂ h₂, h12']
    · intro Q₁ h₁ Q₂ h₂ h12
      have h12' : Q₁.map gi = Q₂.map gi := h12
      rw [← hmapmap Q₁ h₁, ← hmapmap Q₂ h₂, h12']

/-- **Maps.** A split web with a minimal horizontal linkage is carried along a map `g` from `M` to `G`
that is injective on the vertices of `M`, maps vertices to vertices and arcs to arcs. -/
theorem HasSplitWebMin.of_map {M : Digraph W} {G : Digraph V} (g : W → V)
    (hinj : Set.InjOn g M.verts) (hv : ∀ x ∈ M.verts, g x ∈ G.verts)
    (ha : ∀ x y, (x, y) ∈ M.arcs → (g x, g y) ∈ G.arcs) {a b : ℕ}
    (hM : HasSplitWebMin M a b) : HasSplitWebMin G a b := by
  obtain ⟨H1, H2, V1, V2, hw, hmin⟩ := hM
  refine ⟨_, _, _, _, isSplitWeb_map g hinj hv ha hw, ?_⟩
  have e1 : (Finset.univ.image fun i => (H1 i).map g ++ (H2 i).map g) =
      (Finset.univ.image fun i => H1 i ++ H2 i).image (List.map g) := by
    rw [Finset.image_image]
    congr 1
    funext i
    exact (List.map_append ..).symm
  have e2 : (Finset.univ.image fun j => (V1 j).map g ++ (V2 j).map g) =
      (Finset.univ.image fun j => V1 j ++ V2 j).image (List.map g) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact (List.map_append ..).symm
  rw [e1, e2]
  refine isMinimalWrt_map g hinj (isLinkage_image (fun i => (hw.1 i).1) hw.2.2.1) ?_ hmin
  intro P hP
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hP
  exact (hw.2.1 j).1

/-- **Isomorphisms.** If `G` is isomorphic to `M` and `M` has a split web with a minimal horizontal
linkage, then so has `G` (carried along the inverse of the isomorphism). -/
theorem HasSplitWebMin.of_isIso {G : Digraph V} {M : Digraph W} (hiso : IsIso G M) {a b : ℕ}
    (hM : HasSplitWebMin M a b) : HasSplitWebMin G a b := by
  obtain ⟨f, hbij, harc⟩ := hiso
  by_cases hne : Nonempty V
  · set g : W → V := Function.invFunOn f G.verts with hg
    have hinv : Set.InvOn g f G.verts M.verts := hbij.invOn_invFunOn
    have hgv : ∀ y ∈ M.verts, g y ∈ G.verts := fun y hy => hbij.surjOn.mapsTo_invFunOn hy
    have hfg : ∀ y ∈ M.verts, f (g y) = y := fun y hy => hinv.2 hy
    refine HasSplitWebMin.of_map g hinv.2.injOn hgv (fun x y hxy => ?_) hM
    have hx := (M.arcs_sub _ hxy).1
    have hy := (M.arcs_sub _ hxy).2
    rw [harc _ (hgv x hx) _ (hgv y hy), hfg x hx, hfg y hy]
    exact hxy
  · -- no vertices: `M` has no vertices, so there are no paths
    have hMv : ∀ x, x ∉ M.verts := fun x hx => by
      obtain ⟨y, -, -⟩ := hbij.surjOn hx
      exact hne ⟨y⟩
    obtain ⟨H1, H2, V1, V2, hw, -⟩ := hM
    have ha0 : a = 0 := by
      by_contra ha
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hw.1 ⟨0, by omega⟩).2.1
      exact hMv x (IsPath.mem_verts (hw.1 _).1 (List.mem_append_left _ hx))
    have hb0 : b = 0 := by
      by_contra hb
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hw.2.1 ⟨0, by omega⟩).2.1
      exact hMv x (IsPath.mem_verts (hw.2.1 _).1 (List.mem_append_left _ hx))
    subst ha0 hb0
    refine ⟨fun _ => [], fun _ => [], fun _ => [], fun _ => [], ⟨fun i => i.elim0,
      fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩, ?_⟩
    intro e he
    obtain ⟨Q, hQ, -⟩ := mem_linkGraph_arcs.1 he
    simp at hQ

end Maps

/-- **Butterfly minors.** If `M` is a butterfly minor of `D` and `M` has a split web with `a`
horizontal and `b` vertical paths whose horizontal linkage is minimal with respect to its vertical
paths, then so has `D`. -/
theorem HasSplitWebMin.of_isButterflyMinor {V W : Type} [DecidableEq V] [DecidableEq W]
    {M : Digraph W} {D : Digraph V} {a b : ℕ} (hM : IsButterflyMinor M D)
    (h : HasSplitWebMin M a b) : HasSplitWebMin D a b := by
  obtain ⟨F, G, hFD, hFG, hiso⟩ := hM
  exact HasSplitWebMin.mono hFD
    (HasSplitWebMin.of_butterflyContracts hFG (HasSplitWebMin.of_isIso hiso h))

end Paper.Lib.WebMinimal
