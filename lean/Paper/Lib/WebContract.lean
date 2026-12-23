import Paper.Defs.Butterfly
import Paper.Lib.WebSplit

/-!
# Split webs with arc-cut certificates lift from butterfly minors

Helpers for the claims about Question 6.4 of [HKMM26b] (lines 328-330). None of these statements is
a claim of the paper: the paper states nothing about lifting paths through butterfly contractions.

Use in the proofs. The lifting of paths through one butterfly contraction (`lift`, `blk`, `sig`, `hub`,
`isPath_lift`, `isSplitWeb_lift` and the lemmas about them) is used by `Paper.Lib.WebMinimal`, which
lifts a split web together with the minimality of its horizontal paths, for the proof of
`Paper.Statements.sec_intro.webs_questions.q64_remark`. The lifting of the arc-cut certificates
(`preim`, `hasCutCert_lift` and the lemmas `HasSplitWebCert.of_*`) belongs to the certificate route
described in `Paper.Lib.WebSplit`, which no proof uses.

The main result is `HasSplitWebCert.of_isButterflyMinor`: if `M` is a butterfly minor of `D` and `M`
has a split web with `a` horizontal and `b` vertical paths and an arc-cut certificate of size `c`
(`Paper.Lib.WebSplit.HasSplitWebCert`), then so has `D`. By the definition of butterfly minors
(`def:butterfly`), it is the composition of three steps.

* Isomorphisms (`HasSplitWebCert.of_isIso`), and more generally maps that are injective on the vertices
  and send arcs to arcs (`HasSplitWebCert.of_map`): all paths are mapped vertex by vertex, and the set
  `S` of a certificate is replaced by its image.
* One butterfly contraction (`HasSplitWebCert.of_contract`). Let `uv` be a contractible arc of `F` and
  `G` the contraction, in which the merged vertex is named `u` (`contract`). Every path `P` of `G` is
  lifted to the path `lift F u v P` of `F` that replaces the vertex `u` by a block `blk F u v P`, which is
  `[u]`, `[v]` or `[u, v]`: it starts with the vertex `alphaP` that the arc of `P` entering `u` lifts to
  and ends with the vertex `betaP` that the arc of `P` leaving `u` lifts to. Each arc `xy` of `G` lifts
  to one fixed arc `sig F u v x y` of `F` (whose ends merge into `x` and `y`), independent of the path.
  The block of every path through `u` contains the vertex `hub` (`v` if `uv` is the only arc leaving
  `u`, `u` otherwise), so that two lifted pieces that meet at `u` in `G` meet at `hub` in `F`; this keeps
  the meeting conditions of the split web, and the lifted paths of a family stay disjoint. A set `S` of a
  certificate of `G` is replaced by its preimage under the merging (`preim`), which no lifted arc other
  than the lifts of the arcs leaving `S` leaves. If the lifted path is cut at the arc `uv` itself, the cut
  comes from a cut of the path of `G` at the arc entering `u` (if `uv` is the only arc leaving `u`) or at
  the arc leaving `u` (otherwise), and the set of that cut is adjusted at `u` and `v` so that the arc
  `uv` takes the place of the lift of the arc of `G` that was cut.
* Subgraphs (`Paper.Lib.WebSplit.HasSplitWebCert.mono`): a split web of a subgraph is a split web.

The lifted paths are paths of `F` by the definitions of walks and paths (consecutive entries are arcs,
no repeated entry); no claim of Section 3 is used.
-/

namespace Paper.Lib.WebContract

open Paper.Defs Paper.Lib Paper.Lib.WebSplit

/-! ### Lists: concatenating the blocks of a list -/

section Lists

variable {α β : Type}

/-- Replacing every entry of a non-empty list by a non-empty block gives a non-empty list. -/
theorem flatMap_ne_nil {f : α → List β} (hf : ∀ w, f w ≠ []) {L : List α} (hL : L ≠ []) :
    L.flatMap f ≠ [] := by
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hL
  simp [List.flatMap_cons, hf x]

/-- A pair of consecutive entries inside the block of an entry is a pair of consecutive entries of
the concatenation of the blocks. -/
theorem listArcs_flatMap_of_mem {f : α → List β} {L : List α} {w : α} (hw : w ∈ L) {e : β × β}
    (he : e ∈ listArcs (f w)) : e ∈ listArcs (L.flatMap f) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hw
  have hinf : f w <:+: (s ++ w :: t).flatMap f :=
    ⟨s.flatMap f, t.flatMap f, by simp [List.flatMap_append, List.flatMap_cons]⟩
  exact listArcs_subset_of_infix hinf he

/-- For consecutive entries `x, y` of `L`, the last entry of the block of `x` and the first entry of the
block of `y` are consecutive in the concatenation of the blocks. -/
theorem listArcs_flatMap_join {f : α → List β} {L : List α} {x y : α} (hxy : (x, y) ∈ listArcs L)
    {a b : β} (ha : (f x).getLast? = some a) (hb : (f y).head? = some b) :
    (a, b) ∈ listArcs (L.flatMap f) := by
  obtain ⟨s, t, hst⟩ := mem_listArcs_iff_infix.1 hxy
  rw [← hst, List.flatMap_append, List.flatMap_append]
  refine mem_listArcs_append.2 (Or.inl (mem_listArcs_append.2 (Or.inr (Or.inl ?_))))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact mem_listArcs_append.2 (Or.inr (Or.inr ⟨ha, hb⟩))

/-- The pairs of consecutive entries of the concatenation of non-empty blocks: inside a block, or the
last entry of the block of `x` followed by the first entry of the block of `y`, for consecutive entries
`x, y` of `L`. -/
theorem mem_listArcs_flatMap {f : α → List β} (hf : ∀ w, f w ≠ []) {e : β × β} :
    ∀ {L : List α}, e ∈ listArcs (L.flatMap f) →
      (∃ w ∈ L, e ∈ listArcs (f w)) ∨
        ∃ x y, (x, y) ∈ listArcs L ∧ (f x).getLast? = some e.1 ∧ (f y).head? = some e.2
  | [], he => by simp at he
  | [p], he => Or.inl ⟨p, by simp, by simpa using he⟩
  | p :: q :: L, he => by
    rw [List.flatMap_cons, mem_listArcs_append] at he
    rcases he with he | he | ⟨h1, h2⟩
    · exact Or.inl ⟨p, by simp, he⟩
    · rcases mem_listArcs_flatMap hf he with ⟨w, hw, hw'⟩ | ⟨x, y, hxy, h1, h2⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, hw'⟩
      · exact Or.inr ⟨x, y, by rw [listArcs_cons_cons]; exact List.mem_cons_of_mem _ hxy, h1, h2⟩
    · right
      refine ⟨p, q, by simp, h1, ?_⟩
      rwa [List.flatMap_cons, List.head?_append_of_ne_nil _ (hf q)] at h2

/-- A split of the concatenation of the blocks of `L` is either a split between two blocks (it comes
from a split of `L`), or a split inside one block. -/
theorem flatMap_eq_append {f : α → List β} :
    ∀ {L : List α} {L₁ L₂ : List β}, L.flatMap f = L₁ ++ L₂ →
      (∃ P₁ P₂, L = P₁ ++ P₂ ∧ L₁ = P₁.flatMap f ∧ L₂ = P₂.flatMap f) ∨
        ∃ P₁ w P₂ X Y, L = P₁ ++ w :: P₂ ∧ f w = X ++ Y ∧ X ≠ [] ∧ Y ≠ [] ∧
          L₁ = P₁.flatMap f ++ X ∧ L₂ = Y ++ P₂.flatMap f
  | [], L₁, L₂, h => by
    rw [List.flatMap_nil] at h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
    exact Or.inl ⟨[], [], rfl, rfl, rfl⟩
  | p :: L, L₁, L₂, h => by
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.1 h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
    · rcases flatMap_eq_append h2 with ⟨P₁, P₂, rfl, rfl, rfl⟩ |
        ⟨P₁, w, P₂, X, Y, rfl, hw, hX, hY, rfl, rfl⟩
      · exact Or.inl ⟨p :: P₁, P₂, rfl, by rw [h1, List.flatMap_cons], rfl⟩
      · exact Or.inr ⟨p :: P₁, w, P₂, X, Y, rfl, hw, hX, hY,
          by rw [h1, List.flatMap_cons, List.append_assoc], rfl⟩
    · by_cases hL₁ : L₁ = []
      · subst hL₁
        simp only [List.nil_append] at h1
        exact Or.inl ⟨[], p :: L, rfl, rfl, by rw [h2, ← h1, List.flatMap_cons]⟩
      · by_cases hbs : bs = []
        · subst hbs
          simp only [List.append_nil] at h1
          exact Or.inl ⟨[p], L, rfl, by simp [h1], by simp [h2]⟩
        · exact Or.inr ⟨[], p, L, L₁, bs, rfl, h1, hL₁, hbs, by simp, h2⟩

/-- The last entry of the concatenation of non-empty blocks is the last entry of the last block. -/
theorem getLast?_flatMap {f : α → List β} (hf : ∀ w, f w ≠ []) {L : List α} {x : α}
    (hx : L.getLast? = some x) : (L.flatMap f).getLast? = (f x).getLast? := by
  rw [EndsAt.eq_dropLast_append (show EndsAt L x from hx), List.flatMap_append,
    List.getLast?_append_of_ne_nil _ (by simp [hf x])]
  simp

/-- The first entry of the concatenation of non-empty blocks is the first entry of the first block. -/
theorem head?_flatMap {f : α → List β} (hf : ∀ w, f w ≠ []) {L : List α} {x : α}
    (hx : L.head? = some x) : (L.flatMap f).head? = (f x).head? := by
  rw [StartsAt.eq_cons (show StartsAt L x from hx), List.flatMap_cons,
    List.head?_append_of_ne_nil _ (hf x)]

/-- Blocks that are singletons of the entries do not change the list. -/
theorem flatMap_eq_self {f : α → List α} : ∀ {L : List α}, (∀ w ∈ L, f w = [w]) → L.flatMap f = L
  | [], _ => rfl
  | p :: L, h => by
    rw [List.flatMap_cons, h p (by simp), flatMap_eq_self (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    rfl

/-- The second entry of a pair of consecutive entries of `q :: l` is an entry of `l`. -/
theorem snd_mem_tail_of_mem_listArcs {q : α} {l : List α} {e : α × α}
    (he : e ∈ listArcs (q :: l)) : e.2 ∈ l :=
  (List.of_mem_zip (show e ∈ (q :: l).zip l from he)).2

/-- Consecutive entries of a list without repetition are distinct. -/
theorem ne_of_mem_listArcs_nodup {L : List α} (hL : L.Nodup) {x y : α} (h : (x, y) ∈ listArcs L) :
    x ≠ y := by
  have := hL.sublist (mem_listArcs_iff_infix.1 h).sublist
  simpa using this

end Lists

/-! ### The entries before and after a given entry -/

section PredSucc

variable {V : Type} [DecidableEq V]

/-- The entry right before `u` in a list (`none` if `u` is not an entry or is the first entry). -/
def predOf (u : V) : List V → Option V
  | [] => none
  | [_] => none
  | a :: b :: l => if b = u then some a else predOf u (b :: l)

/-- The entry right after `u` in a list (`none` if `u` is not an entry or is the last entry). -/
def succOf (u : V) : List V → Option V
  | [] => none
  | [_] => none
  | a :: b :: l => if a = u then some b else succOf u (b :: l)

theorem predOf_sound {u a : V} : ∀ {P : List V}, predOf u P = some a → (a, u) ∈ listArcs P
  | [], h => by simp [predOf] at h
  | [_], h => by simp [predOf] at h
  | p :: q :: l, h => by
    rw [listArcs_cons_cons]
    simp only [predOf] at h
    split_ifs at h with hq
    · cases h; subst hq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (predOf_sound h)

theorem succOf_sound {u b : V} : ∀ {P : List V}, succOf u P = some b → (u, b) ∈ listArcs P
  | [], h => by simp [succOf] at h
  | [_], h => by simp [succOf] at h
  | p :: q :: l, h => by
    rw [listArcs_cons_cons]
    simp only [succOf] at h
    split_ifs at h with hp
    · cases h; subst hp; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (succOf_sound h)

theorem predOf_complete {u a : V} :
    ∀ {P : List V}, P.Nodup → (a, u) ∈ listArcs P → predOf u P = some a
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | p :: q :: l, hnd, h => by
    rw [listArcs_cons_cons, List.mem_cons] at h
    simp only [predOf]
    split_ifs with hq
    · rcases h with h | h
      · simp only [Prod.mk.injEq] at h; rw [h.1]
      · exfalso; subst hq
        exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 (snd_mem_tail_of_mem_listArcs h)
    · rcases h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.2.symm hq
      · exact predOf_complete (List.nodup_cons.1 hnd).2 h

theorem succOf_complete {u b : V} :
    ∀ {P : List V}, P.Nodup → (u, b) ∈ listArcs P → succOf u P = some b
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | p :: q :: l, hnd, h => by
    rw [listArcs_cons_cons, List.mem_cons] at h
    simp only [succOf]
    split_ifs with hp
    · rcases h with h | h
      · simp only [Prod.mk.injEq] at h; rw [h.2]
      · exfalso; subst hp
        exact (List.nodup_cons.1 hnd).1 (fst_mem_of_mem_listArcs h)
    · rcases h with h | h
      · simp only [Prod.mk.injEq] at h; exact absurd h.1.symm hp
      · exact succOf_complete (List.nodup_cons.1 hnd).2 h

omit [DecidableEq V] in
/-- In a list without repetition `P₁ ++ u :: P₂`, the entry right before `u` is the last entry of
`P₁`. -/
theorem getLast?_of_mem_listArcs_mid {P₁ P₂ : List V} {a u : V} (hnd : (P₁ ++ u :: P₂).Nodup)
    (h : (a, u) ∈ listArcs (P₁ ++ u :: P₂)) : P₁.getLast? = some a := by
  rcases mem_listArcs_append.1 h with h | h | ⟨h1, -⟩
  · exact absurd rfl ((List.nodup_append.1 hnd).2.2 u (snd_mem_of_mem_listArcs h) u List.mem_cons_self)
  · exact absurd (snd_mem_tail_of_mem_listArcs h) (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  · exact h1

omit [DecidableEq V] in
/-- In a list without repetition `P₁ ++ u :: P₂`, the entry right after `u` is the first entry of
`P₂`. -/
theorem head?_of_mem_listArcs_mid {P₁ P₂ : List V} {u b : V} (hnd : (P₁ ++ u :: P₂).Nodup)
    (h : (u, b) ∈ listArcs (P₁ ++ u :: P₂)) : P₂.head? = some b := by
  rcases mem_listArcs_append.1 h with h | h | ⟨h1, -⟩
  · exact absurd rfl ((List.nodup_append.1 hnd).2.2 u (fst_mem_of_mem_listArcs h) u List.mem_cons_self)
  · cases P₂ with
    | nil => simp at h
    | cons q P₂ =>
      rw [listArcs_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · simp only [Prod.mk.injEq] at h; rw [h.2]; rfl
      · exact absurd (fst_mem_of_mem_listArcs h) (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  · exact absurd rfl ((List.nodup_append.1 hnd).2.2 u (List.mem_of_getLast? h1) u List.mem_cons_self)

end PredSucc

/-! ### One butterfly contraction: the lift of a path -/

section Contract

variable {V : Type} [DecidableEq V]

theorem merge_of_ne {u v x : V} (h : x ≠ v) : mergeInto u v x = x := by simp [mergeInto, h]

theorem merge_v {u v : V} : mergeInto u v v = u := by simp [mergeInto]

theorem merge_u {u v : V} : mergeInto u v u = u := by simp [mergeInto]

theorem mem_contract_arcs' {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {a b : V} :
    (a, b) ∈ (contract F u v h).arcs ↔
      ∃ e ∈ F.arcs, e ≠ (u, v) ∧ mergeInto u v e.1 = a ∧ mergeInto u v e.2 = b ∧ a ≠ b := by
  simp only [contract, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e, ⟨hne, he⟩, h1, h2⟩, hab⟩; exact ⟨e, he, hne, h1, h2, hab⟩
  · rintro ⟨e, he, hne, h1, h2, hab⟩; exact ⟨⟨e, ⟨hne, he⟩, h1, h2⟩, hab⟩

/-- The vertices of the contraction are those of `F` other than `v`. -/
theorem ne_v_of_mem_contract_verts {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs} {z : V}
    (hz : z ∈ (contract F u v h).verts) : z ≠ v ∧ z ∈ F.verts :=
  Finset.mem_erase.1 hz

variable (F : Digraph V) (u v : V)

/-- `uv` is the only arc of `F` leaving `u` (the first case of contractibility). -/
def CaseA : Prop := ∀ e ∈ F.arcs, e.1 = u → e = (u, v)

instance : Decidable (CaseA F u v) := by unfold CaseA; infer_instance

/-- The vertex that all lifted paths through the merged vertex share: `v` if `uv` is the only arc
leaving `u`, `u` otherwise. -/
def hub : V := if CaseA F u v then v else u

/-- The end in `{u, v}` of the lift of an arc `au` of the contraction. -/
def alpha (a : V) : V := if (a, v) ∈ F.arcs ∧ a ≠ u then v else u

/-- The start in `{u, v}` of the lift of an arc `ub` of the contraction. -/
def beta (b : V) : V := if (u, b) ∈ F.arcs ∧ b ≠ v then u else v

/-- The first vertex of the block of `P`: given by the arc of `P` entering `u`, or `hub`. -/
def alphaP (P : List V) : V := (predOf u P).elim (hub F u v) (alpha F u v)

/-- The last vertex of the block of `P`: given by the arc of `P` leaving `u`, or `hub`. -/
def betaP (P : List V) : V := (succOf u P).elim (hub F u v) (beta F u v)

/-- The block that replaces the merged vertex `u` in the lift of `P`. -/
def blk (P : List V) : List V :=
  if alphaP F u v P = betaP F u v P then [alphaP F u v P] else [u, v]

/-- The block of an entry `w` of `P` in the lift of `P`. -/
def blockFn (P : List V) (w : V) : List V := if w = u then blk F u v P else [w]

/-- The lift of a path `P` of the contraction to `F`. -/
def lift (P : List V) : List V := P.flatMap (blockFn F u v P)

/-- The fixed lift of an arc `xy` of the contraction to an arc of `F`. -/
def sig (x y : V) : V × V :=
  if y = u then (x, alpha F u v x) else if x = u then (beta F u v y, y) else (x, y)

variable {F u v}

theorem alpha_eq (a : V) : alpha F u v a = u ∨ alpha F u v a = v := by
  unfold alpha; split_ifs <;> simp

theorem beta_eq (b : V) : beta F u v b = u ∨ beta F u v b = v := by
  unfold beta; split_ifs <;> simp

theorem hub_eq : hub F u v = u ∨ hub F u v = v := by
  unfold hub; split_ifs <;> simp

theorem alphaP_eq (P : List V) : alphaP F u v P = u ∨ alphaP F u v P = v := by
  rcases hp : predOf u P with _ | a
  · simp only [alphaP, hp, Option.elim]; exact hub_eq
  · simp only [alphaP, hp, Option.elim]; exact alpha_eq a

theorem betaP_eq (P : List V) : betaP F u v P = u ∨ betaP F u v P = v := by
  rcases hp : succOf u P with _ | b
  · simp only [betaP, hp, Option.elim]; exact hub_eq
  · simp only [betaP, hp, Option.elim]; exact beta_eq b

theorem beta_of_caseA (hA : CaseA F u v) (b : V) : beta F u v b = v := by
  unfold beta; rw [ite_eq_right]; rintro ⟨hb, hbv⟩; exact hbv (Prod.ext_iff.1 (hA _ hb rfl)).2

theorem hub_of_caseA (hA : CaseA F u v) : hub F u v = v := ite_eq_left hA

theorem alpha_of_not_caseA (hc : IsContractibleArc F u v) (hA : ¬ CaseA F u v) (a : V) :
    alpha F u v a = u := by
  have hB : ∀ e ∈ F.arcs, e.2 = v → e = (u, v) := hc.2.resolve_left hA
  unfold alpha; rw [ite_eq_right]; rintro ⟨ha, hau⟩; exact hau (Prod.ext_iff.1 (hB _ ha rfl)).1

theorem hub_of_not_caseA (hA : ¬ CaseA F u v) : hub F u v = u := ite_eq_right hA

theorem betaP_of_caseA (hA : CaseA F u v) (P : List V) : betaP F u v P = v := by
  rcases hp : succOf u P with _ | b
  · simp only [betaP, hp, Option.elim]; exact hub_of_caseA hA
  · simp only [betaP, hp, Option.elim]; exact beta_of_caseA hA b

theorem alphaP_of_not_caseA (hc : IsContractibleArc F u v) (hA : ¬ CaseA F u v) (P : List V) :
    alphaP F u v P = u := by
  rcases hp : predOf u P with _ | a
  · simp only [alphaP, hp, Option.elim]; exact hub_of_not_caseA hA
  · simp only [alphaP, hp, Option.elim]; exact alpha_of_not_caseA hc hA a

theorem alphaP_betaP_of_ne (hc : IsContractibleArc F u v) {P : List V}
    (hne : alphaP F u v P ≠ betaP F u v P) : alphaP F u v P = u ∧ betaP F u v P = v := by
  by_cases hA : CaseA F u v
  · have hb := betaP_of_caseA hA P
    rcases alphaP_eq (F := F) (u := u) (v := v) P with h | h
    · exact ⟨h, hb⟩
    · exact absurd (h.trans hb.symm) hne
  · have ha := alphaP_of_not_caseA hc hA P
    rcases betaP_eq (F := F) (u := u) (v := v) P with h | h
    · exact absurd (ha.trans h.symm) hne
    · exact ⟨ha, h⟩

theorem hub_mem_pair (hc : IsContractibleArc F u v) (P : List V) :
    hub F u v = alphaP F u v P ∨ hub F u v = betaP F u v P := by
  by_cases hA : CaseA F u v
  · right; rw [hub_of_caseA hA, betaP_of_caseA hA]
  · left; rw [hub_of_not_caseA hA, alphaP_of_not_caseA hc hA]

theorem alphaP_of_mem_listArcs {P : List V} (hnd : P.Nodup) {x : V} (hx : (x, u) ∈ listArcs P) :
    alphaP F u v P = alpha F u v x := by
  simp only [alphaP, predOf_complete hnd hx, Option.elim]

theorem betaP_of_mem_listArcs {P : List V} (hnd : P.Nodup) {y : V} (hy : (u, y) ∈ listArcs P) :
    betaP F u v P = beta F u v y := by
  simp only [betaP, succOf_complete hnd hy, Option.elim]

theorem exists_pred_of_alphaP_ne_hub {P : List V} (h : alphaP F u v P ≠ hub F u v) :
    ∃ x, (x, u) ∈ listArcs P ∧ alphaP F u v P = alpha F u v x := by
  rcases hp : predOf u P with _ | x
  · simp [alphaP, hp, Option.elim] at h
  · exact ⟨x, predOf_sound hp, by simp [alphaP, hp, Option.elim]⟩

theorem exists_succ_of_betaP_ne_hub {P : List V} (h : betaP F u v P ≠ hub F u v) :
    ∃ y, (u, y) ∈ listArcs P ∧ betaP F u v P = beta F u v y := by
  rcases hp : succOf u P with _ | y
  · simp [betaP, hp, Option.elim] at h
  · exact ⟨y, succOf_sound hp, by simp [betaP, hp, Option.elim]⟩

/-! #### Blocks -/

theorem blk_head? (hc : IsContractibleArc F u v) (P : List V) :
    (blk F u v P).head? = some (alphaP F u v P) := by
  unfold blk; split_ifs with h
  · rfl
  · rw [(alphaP_betaP_of_ne hc h).1]; rfl

theorem blk_getLast? (hc : IsContractibleArc F u v) (P : List V) :
    (blk F u v P).getLast? = some (betaP F u v P) := by
  unfold blk; split_ifs with h
  · rw [h]; rfl
  · rw [(alphaP_betaP_of_ne hc h).2]; rfl

theorem blk_ne_nil (P : List V) : blk F u v P ≠ [] := by
  unfold blk; split_ifs <;> simp

theorem mem_blk {P : List V} {z : V} (hz : z ∈ blk F u v P) : z = u ∨ z = v := by
  unfold blk at hz; split_ifs at hz
  · rw [List.mem_singleton] at hz; subst hz; exact alphaP_eq P
  · simpa using hz

theorem hub_mem_blk (hc : IsContractibleArc F u v) (P : List V) : hub F u v ∈ blk F u v P := by
  unfold blk; split_ifs with h
  · rcases hub_mem_pair hc P with h' | h' <;> simp [h', h]
  · rcases hub_eq (F := F) (u := u) (v := v) with h' | h' <;> simp [h']

theorem listArcs_blk {P : List V} {e : V × V} (he : e ∈ listArcs (blk F u v P)) : e = (u, v) := by
  unfold blk at he; split_ifs at he
  · simp at he
  · simpa using he

theorem mem_listArcs_blk {P : List V} (hne : alphaP F u v P ≠ betaP F u v P) :
    (u, v) ∈ listArcs (blk F u v P) := by
  unfold blk; rw [ite_eq_right hne]; simp

theorem blk_nodup (huv : u ≠ v) (P : List V) : (blk F u v P).Nodup := by
  unfold blk; split_ifs <;> simp [huv]

theorem blockFn_ne_nil (P : List V) (w : V) : blockFn F u v P w ≠ [] := by
  unfold blockFn; split_ifs
  · exact blk_ne_nil P
  · simp

theorem blockFn_of_ne {P : List V} {w : V} (hw : w ≠ u) : blockFn F u v P w = [w] := ite_eq_right hw

theorem blockFn_self (P : List V) : blockFn F u v P u = blk F u v P := ite_eq_left rfl

theorem merge_of_mem_blockFn {P : List V} {w z : V} (hwv : w ≠ v) (hz : z ∈ blockFn F u v P w) :
    mergeInto u v z = w := by
  unfold blockFn at hz; split_ifs at hz with hwu
  · subst hwu; rcases mem_blk hz with rfl | rfl
    · exact merge_u
    · exact merge_v
  · rw [List.mem_singleton] at hz; subst hz; exact merge_of_ne hwv

theorem blockFn_nodup (huv : u ≠ v) (P : List V) (w : V) : (blockFn F u v P w).Nodup := by
  unfold blockFn; split_ifs
  · exact blk_nodup huv P
  · simp

theorem listArcs_blockFn {P : List V} {w : V} {e : V × V} (he : e ∈ listArcs (blockFn F u v P w)) :
    e = (u, v) := by
  unfold blockFn at he; split_ifs at he
  · exact listArcs_blk he
  · simp at he

/-- An entry of the lift of a piece `L` (with entries other than `v`) merges into an entry of `L`, and
lies in the block of that entry. -/
theorem mem_flatMap_blockFn {P L : List V} (hL : ∀ w ∈ L, w ≠ v) {z : V}
    (hz : z ∈ L.flatMap (blockFn F u v P)) :
    mergeInto u v z ∈ L ∧ z ∈ blockFn F u v P (mergeInto u v z) := by
  obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.1 hz
  rw [merge_of_mem_blockFn (hL w hw) hzw]; exact ⟨hw, hzw⟩

/-- A piece that avoids `u` is not changed by the lift. -/
theorem flatMap_blockFn_of_not_mem {P L : List V} (hL : u ∉ L) : L.flatMap (blockFn F u v P) = L :=
  flatMap_eq_self fun _ hw => blockFn_of_ne fun h => hL (h ▸ hw)

/-- The lifted arc: the last vertex of the block of `x` and the first vertex of the block of `y`, for
consecutive vertices `x, y` of `P`, form the arc `sig F u v x y`, whatever `P` is. -/
theorem blockFn_join (hc : IsContractibleArc F u v) {P : List V} (hnd : P.Nodup) {x y : V}
    (hxy : (x, y) ∈ listArcs P) :
    (blockFn F u v P x).getLast? = some (sig F u v x y).1 ∧
      (blockFn F u v P y).head? = some (sig F u v x y).2 := by
  have hne : x ≠ y := ne_of_mem_listArcs_nodup hnd hxy
  unfold sig
  by_cases hy : y = u
  · subst hy
    rw [ite_eq_left rfl, blockFn_of_ne hne, blockFn_self, blk_head? hc, alphaP_of_mem_listArcs hnd hxy]
    simp
  · by_cases hx : x = u
    · subst hx
      rw [ite_eq_right hy, ite_eq_left rfl, blockFn_self, blockFn_of_ne hy, blk_getLast? hc,
        betaP_of_mem_listArcs hnd hxy]
      simp
    · rw [ite_eq_right hy, ite_eq_right hx, blockFn_of_ne hx, blockFn_of_ne hy]
      simp

variable {h : (u, v) ∈ F.arcs}

/-- The three kinds of arcs of the contraction and their lifts. -/
theorem sig_cases {x y : V} (hxy : (x, y) ∈ (contract F u v h).arcs) :
    (y = u ∧ x ≠ u ∧ x ≠ v ∧ sig F u v x y = (x, alpha F u v x)) ∨
      (x = u ∧ y ≠ u ∧ y ≠ v ∧ sig F u v x y = (beta F u v y, y)) ∨
        (x ≠ u ∧ y ≠ u ∧ x ≠ v ∧ y ≠ v ∧ sig F u v x y = (x, y)) := by
  have hx := (ne_v_of_mem_contract_verts ((contract F u v h).arcs_sub _ hxy).1).1
  have hy := (ne_v_of_mem_contract_verts ((contract F u v h).arcs_sub _ hxy).2).1
  have hxy' : x ≠ y := (contract F u v h).loopless _ hxy
  by_cases hyu : y = u
  · subst hyu; exact Or.inl ⟨rfl, hxy', hx, by simp [sig]⟩
  · by_cases hxu : x = u
    · subst hxu; exact Or.inr (Or.inl ⟨rfl, hyu, hy, by simp [sig, hyu]⟩)
    · exact Or.inr (Or.inr ⟨hxu, hyu, hx, hy, by simp [sig, hyu, hxu]⟩)

/-- The lift of an arc of the contraction is an arc of `F`. -/
theorem sig_mem_arcs {x y : V} (hxy : (x, y) ∈ (contract F u v h).arcs) : sig F u v x y ∈ F.arcs := by
  obtain ⟨e, he, -, h1, h2, -⟩ := mem_contract_arcs'.1 hxy
  rcases sig_cases hxy with ⟨rfl, hxu, hxv, hs⟩ | ⟨rfl, hyu, hyv, hs⟩ | ⟨hxu, hyu, hxv, hyv, hs⟩
  · rw [hs]
    have h1' : e.1 ≠ v := fun h' => hxu (by rw [← h1, h', merge_v])
    rw [merge_of_ne h1'] at h1
    unfold alpha
    split_ifs with hav
    · exact hav.1
    · -- `e.2 = u`, since otherwise `e = (x, v)`
      by_cases h2v : e.2 = v
      · exact absurd ⟨by rw [← h1, ← h2v]; exact he, hxu⟩ hav
      · rw [merge_of_ne h2v] at h2
        rw [← h1, ← h2]; exact he
  · rw [hs]
    have h2' : e.2 ≠ v := fun h' => hyu (by rw [← h2, h', merge_v])
    rw [merge_of_ne h2'] at h2
    unfold beta
    split_ifs with hbu
    · exact hbu.1
    · by_cases h1v : e.1 = v
      · rw [← h1v, ← h2]; exact he
      · rw [merge_of_ne h1v] at h1
        exact absurd ⟨by rw [← h1, ← h2]; exact he, hyv⟩ hbu
  · rw [hs]
    have h1' : e.1 ≠ v := fun h' => hxu (by rw [← h1, h', merge_v])
    have h2' : e.2 ≠ v := fun h' => hyu (by rw [← h2, h', merge_v])
    rw [merge_of_ne h1'] at h1
    rw [merge_of_ne h2'] at h2
    rw [← h1, ← h2]; exact he

/-- The ends of the lift of an arc of the contraction merge into the ends of the arc. -/
theorem merge_sig {x y : V} (hxy : (x, y) ∈ (contract F u v h).arcs) :
    mergeInto u v (sig F u v x y).1 = x ∧ mergeInto u v (sig F u v x y).2 = y := by
  rcases sig_cases hxy with ⟨rfl, hxu, hxv, hs⟩ | ⟨rfl, hyu, hyv, hs⟩ | ⟨hxu, hyu, hxv, hyv, hs⟩
  · rw [hs]; refine ⟨merge_of_ne hxv, ?_⟩
    rcases alpha_eq (F := F) (u := y) (v := v) x with h' | h' <;> rw [h']
    · exact merge_u
    · exact merge_v
  · rw [hs]; refine ⟨?_, merge_of_ne hyv⟩
    rcases beta_eq (F := F) (u := x) (v := v) y with h' | h' <;> rw [h']
    · exact merge_u
    · exact merge_v
  · rw [hs]; exact ⟨merge_of_ne hxv, merge_of_ne hyv⟩

end Contract

/-! ### One butterfly contraction: lifted paths, split webs and certificates -/

section LiftPaths

variable {V : Type} [DecidableEq V] {F : Digraph V} {u v : V}

/-- The arcs traversed by the lift of a path: the arc `uv` (inside the block), and the lifts
`sig F u v x y` of the arcs `xy` of the path. -/
theorem listArcs_lift (hc : IsContractibleArc F u v) {P : List V} (hnd : P.Nodup) {e : V × V}
    (he : e ∈ listArcs (lift F u v P)) :
    e = (u, v) ∨ ∃ x y, (x, y) ∈ listArcs P ∧ e = sig F u v x y := by
  rcases mem_listArcs_flatMap (blockFn_ne_nil P) he with ⟨w, -, hw⟩ | ⟨x, y, hxy, h1, h2⟩
  · exact Or.inl (listArcs_blockFn hw)
  · obtain ⟨j1, j2⟩ := blockFn_join hc hnd hxy
    rw [j1, Option.some.injEq] at h1
    rw [j2, Option.some.injEq] at h2
    exact Or.inr ⟨x, y, hxy, Prod.ext h1.symm h2.symm⟩

/-- The lift of every arc of a path is traversed by the lift of the path. -/
theorem sig_mem_listArcs_lift (hc : IsContractibleArc F u v) {P : List V} (hnd : P.Nodup) {x y : V}
    (hxy : (x, y) ∈ listArcs P) : sig F u v x y ∈ listArcs (lift F u v P) :=
  listArcs_flatMap_join hxy (blockFn_join hc hnd hxy).1 (blockFn_join hc hnd hxy).2

/-- If the block of a path through `u` is `[u, v]`, the lift traverses the arc `uv`. -/
theorem uv_mem_listArcs_lift {P : List V} (hu : u ∈ P) (hne : alphaP F u v P ≠ betaP F u v P) :
    (u, v) ∈ listArcs (lift F u v P) :=
  listArcs_flatMap_of_mem hu (by rw [blockFn_self]; exact mem_listArcs_blk hne)

variable {h : (u, v) ∈ F.arcs}

/-- The lift of a path of the contraction is a path of `F`. -/
theorem isPath_lift (hc : IsContractibleArc F u v) {P : List V} (hP : IsPath (contract F u v h) P) :
    IsPath F (lift F u v P) := by
  have huv : u ≠ v := F.loopless _ h
  have hPv : ∀ w ∈ P, w ≠ v ∧ w ∈ F.verts := fun w hw =>
    ne_v_of_mem_contract_verts (IsPath.mem_verts hP hw)
  refine ⟨isWalk_iff_listArcs.2 ⟨flatMap_ne_nil (blockFn_ne_nil P) (IsPath.ne_nil hP), ?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.1 hz
    unfold blockFn at hzw
    split_ifs at hzw with hwu
    · rcases mem_blk hzw with rfl | rfl
      · exact Digraph.tail_mem_verts h
      · exact Digraph.head_mem_verts h
    · rw [List.mem_singleton] at hzw; subst hzw; exact (hPv z hw).2
  · intro e he
    rcases listArcs_lift hc (IsPath.nodup hP) he with rfl | ⟨x, y, hxy, rfl⟩
    · exact h
    · exact sig_mem_arcs (IsPath.mem_arcs hP hxy)
  · refine List.nodup_flatMap.2 ⟨fun w _ => blockFn_nodup huv P w, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) (IsPath.nodup hP)
    intro z hza hzb
    exact hab ((merge_of_mem_blockFn (hPv a ha).1 hza).symm.trans
      (merge_of_mem_blockFn (hPv b hb).1 hzb))

/-- A vertex of the lift of a path merges into a vertex of the path. -/
theorem merge_mem_of_mem_lift {P : List V} (hP : IsPath (contract F u v h) P) {z : V}
    (hz : z ∈ lift F u v P) : mergeInto u v z ∈ P :=
  (mem_flatMap_blockFn (fun _ hw => (ne_v_of_mem_contract_verts (IsPath.mem_verts hP hw)).1) hz).1

/-- A split web of the contraction lifts to a split web of `F` (all pieces lifted with the block of
their path). -/
theorem isSplitWeb_lift (hc : IsContractibleArc F u v) {a b : ℕ} {H1 H2 : Fin a → List V}
    {V1 V2 : Fin b → List V} (hw : IsSplitWeb (contract F u v h) H1 H2 V1 V2) :
    IsSplitWeb F (fun i => (H1 i).flatMap (blockFn F u v (H1 i ++ H2 i)))
      (fun i => (H2 i).flatMap (blockFn F u v (H1 i ++ H2 i)))
      (fun j => (V1 j).flatMap (blockFn F u v (V1 j ++ V2 j)))
      (fun j => (V2 j).flatMap (blockFn F u v (V1 j ++ V2 j))) := by
  obtain ⟨hH, hV, hHd, hVd, hS⟩ := hw
  have hl : ∀ {L₁ L₂ : List V}, L₁.flatMap (blockFn F u v (L₁ ++ L₂)) ++
      L₂.flatMap (blockFn F u v (L₁ ++ L₂)) = lift F u v (L₁ ++ L₂) :=
    List.flatMap_append.symm
  have hv : ∀ {L₁ L₂ : List V}, IsPath (contract F u v h) (L₁ ++ L₂) →
      (∀ w ∈ L₁, w ≠ v) ∧ (∀ w ∈ L₂, w ≠ v) := fun hP =>
    ⟨fun w hw => (ne_v_of_mem_contract_verts (IsPath.mem_verts hP (List.mem_append_left _ hw))).1,
      fun w hw => (ne_v_of_mem_contract_verts (IsPath.mem_verts hP (List.mem_append_right _ hw))).1⟩
  -- the lifts of two disjoint paths are disjoint
  have hdisj : ∀ {P Q : List V}, IsPath (contract F u v h) P → IsPath (contract F u v h) Q →
      Disjoint P.toFinset Q.toFinset → Disjoint (lift F u v P).toFinset (lift F u v Q).toFinset := by
    intro P Q hP hQ hPQ
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [List.mem_toFinset] at hz hz'
    exact Finset.disjoint_left.1 hPQ (List.mem_toFinset.2 (merge_mem_of_mem_lift hP hz))
      (List.mem_toFinset.2 (merge_mem_of_mem_lift hQ hz'))
  -- a common vertex of two pieces gives a common vertex of their lifts
  have hmeet : ∀ {P Q L M : List V}, u ∈ P → u ∈ Q → ∀ x, x ∈ L → x ∈ M →
      ∃ y ∈ L.flatMap (blockFn F u v P), y ∈ M.flatMap (blockFn F u v Q) := by
    intro P Q L M hP hQ x hxL hxM
    by_cases hxu : x = u
    · subst hxu
      exact ⟨hub F x v, List.mem_flatMap.2 ⟨x, hxL, by rw [blockFn_self]; exact hub_mem_blk hc P⟩,
        List.mem_flatMap.2 ⟨x, hxM, by rw [blockFn_self]; exact hub_mem_blk hc Q⟩⟩
    · exact ⟨x, List.mem_flatMap.2 ⟨x, hxL, by rw [blockFn_of_ne hxu]; simp⟩,
        List.mem_flatMap.2 ⟨x, hxM, by rw [blockFn_of_ne hxu]; simp⟩⟩
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun j => ⟨?_, ?_, ?_⟩, fun i i' hii' => ?_, fun j j' hjj' => ?_,
    fun i j => ⟨?_, ?_, ?_⟩⟩
  · beta_reduce; rw [hl]; exact isPath_lift hc (hH i).1
  · exact flatMap_ne_nil (blockFn_ne_nil _) (hH i).2.1
  · exact flatMap_ne_nil (blockFn_ne_nil _) (hH i).2.2
  · beta_reduce; rw [hl]; exact isPath_lift hc (hV j).1
  · exact flatMap_ne_nil (blockFn_ne_nil _) (hV j).2.1
  · exact flatMap_ne_nil (blockFn_ne_nil _) (hV j).2.2
  · beta_reduce; rw [hl, hl]; exact hdisj (hH i).1 (hH i').1 (hHd i i' hii')
  · beta_reduce; rw [hl, hl]; exact hdisj (hV j).1 (hV j').1 (hVd j j' hjj')
  · obtain ⟨x, hx1, hx2⟩ := (hS i j).1
    by_cases hxu : x = u
    · subst hxu
      exact hmeet (List.mem_append_left _ hx1) (List.mem_append_right _ hx2) x hx1 hx2
    · exact ⟨x, List.mem_flatMap.2 ⟨x, hx1, by rw [blockFn_of_ne hxu]; simp⟩,
        List.mem_flatMap.2 ⟨x, hx2, by rw [blockFn_of_ne hxu]; simp⟩⟩
  · intro y hy hyH
    beta_reduce at hy hyH ⊢
    rw [hl] at hyH
    obtain ⟨hm, hb⟩ := mem_flatMap_blockFn
      (fun w hw => (ne_v_of_mem_contract_verts (IsPath.mem_verts (hH i).1 hw)).1) hyH
    obtain ⟨hm2, -⟩ := mem_flatMap_blockFn (hv (hV j).1).2 hy
    exact List.mem_flatMap.2 ⟨_, (hS i j).2.1 _ hm2 hm, hb⟩
  · obtain ⟨x, hx1, hx2⟩ := (hS i j).2.2
    by_cases hxu : x = u
    · subst hxu
      exact hmeet (List.mem_append_right _ hx1) (List.mem_append_left _ hx2) x hx1 hx2
    · exact ⟨x, List.mem_flatMap.2 ⟨x, hx1, by rw [blockFn_of_ne hxu]; simp⟩,
        List.mem_flatMap.2 ⟨x, hx2, by rw [blockFn_of_ne hxu]; simp⟩⟩

end LiftPaths

/-! ### One butterfly contraction: the certificate -/

section LiftCert

variable {V : Type} [DecidableEq V] {F : Digraph V} {u v : V} {h : (u, v) ∈ F.arcs}

/-- The arcs of the union of the lifted paths: the arc `uv`, and the lifts of the arcs of the union of
the paths of the contraction. -/
theorem mem_unionArcs_lift (hc : IsContractibleArc F u v) {a b : ℕ} {H : Fin a → List V}
    {W : Fin b → List V} (hHp : ∀ i, IsPath (contract F u v h) (H i))
    (hWp : ∀ j, IsPath (contract F u v h) (W j)) {e : V × V}
    (he : e ∈ unionArcs (fun i => lift F u v (H i)) (fun j => lift F u v (W j))) :
    e = (u, v) ∨ ∃ x y, (x, y) ∈ unionArcs H W ∧ (x, y) ∈ (contract F u v h).arcs ∧
      e = sig F u v x y := by
  rcases Finset.mem_union.1 he with he | he
  · obtain ⟨i, hi⟩ := mem_famArcs.1 he
    rcases listArcs_lift hc (IsPath.nodup (hHp i)) hi with rfl | ⟨x, y, hxy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, Finset.mem_union_left _ (mem_famArcs.2 ⟨i, hxy⟩),
        IsPath.mem_arcs (hHp i) hxy, rfl⟩
  · obtain ⟨j, hj⟩ := mem_famArcs.1 he
    rcases listArcs_lift hc (IsPath.nodup (hWp j)) hj with rfl | ⟨x, y, hxy, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, y, Finset.mem_union_right _ (mem_famArcs.2 ⟨j, hxy⟩),
        IsPath.mem_arcs (hWp j) hxy, rfl⟩

/-- The preimage of `S` under the merging of `v` into `u`. -/
def preim (u v : V) (S : Finset V) : Finset V := (insert v S).filter fun z => mergeInto u v z ∈ S

theorem mem_preim {S : Finset V} {z : V} : z ∈ preim u v S ↔ mergeInto u v z ∈ S := by
  unfold preim
  rw [Finset.mem_filter, Finset.mem_insert]
  constructor
  · exact fun h => h.2
  · intro hz
    refine ⟨?_, hz⟩
    by_cases hzv : z = v
    · exact Or.inl hzv
    · rw [merge_of_ne hzv] at hz; exact Or.inr hz

/-- A block of `[u, v]` can only be split between `u` and `v`. -/
theorem blockFn_eq_append {P : List V} {w : V} {X Y : List V}
    (hXY : blockFn F u v P w = X ++ Y) (hX : X ≠ []) (hY : Y ≠ []) :
    w = u ∧ alphaP F u v P ≠ betaP F u v P ∧ X = [u] ∧ Y = [v] := by
  have hlen : ∀ {z : V}, [z] = X ++ Y → False := by
    intro z hz
    have := congrArg List.length hz
    rw [List.length_append] at this
    have h1 := List.length_pos_of_ne_nil hX
    have h2 := List.length_pos_of_ne_nil hY
    simp at this; omega
  unfold blockFn at hXY
  split_ifs at hXY with hwu
  · unfold blk at hXY
    split_ifs at hXY with hab
    · exact (hlen hXY).elim
    · refine ⟨hwu, hab, ?_⟩
      obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hX
      rw [List.cons_append, List.cons.injEq] at hXY
      obtain ⟨rfl, hXY⟩ := hXY
      cases X' with
      | nil => simp at hXY; exact ⟨rfl, hXY.symm⟩
      | cons x' X'' =>
        rw [List.cons_append, List.cons.injEq] at hXY
        obtain ⟨-, hXY⟩ := hXY
        exact absurd (List.append_eq_nil_iff.1 hXY.symm).2 hY
  · exact (hlen hXY).elim

/-- An arc-cut certificate of size `c` of the contraction lifts to an arc-cut certificate of size `c`
of the lifted paths. -/
theorem hasCutCert_lift (hc : IsContractibleArc F u v) {a b c : ℕ} {H : Fin a → List V}
    {W : Fin b → List V} (hHp : ∀ i, IsPath (contract F u v h) (H i))
    (hWp : ∀ j, IsPath (contract F u v h) (W j)) (hcert : HasCutCert H W c)
    {H' : Fin a → List V} {W' : Fin b → List V} (hH' : ∀ i, H' i = lift F u v (H i))
    (hW' : ∀ j, W' j = lift F u v (W j)) : HasCutCert H' W' c := by
  obtain rfl : H' = fun i => lift F u v (H i) := funext hH'
  obtain rfl : W' = fun j => lift F u v (W j) := funext hW'
  have huv : u ≠ v := F.loopless _ h
  have hHv : ∀ i, ∀ z ∈ H i, z ≠ v := fun i z hz =>
    (ne_v_of_mem_contract_verts (IsPath.mem_verts (hHp i) hz)).1
  intro i L₁' L₂' hsplit x' y' hx' hy' hnot
  have hL1 : L₁' ≠ [] := by rintro rfl; simp at hx'
  have hL2 : L₂' ≠ [] := by rintro rfl; simp at hy'
  have hnd := IsPath.nodup (hHp i)
  rcases flatMap_eq_append hsplit with ⟨P₁, P₂, hP, rfl, rfl⟩ |
    ⟨P₁, w, P₂, X, Y, hP, hXY, hX, hY, rfl, rfl⟩
  · -- the cut is between two blocks: it lifts the cut of `H i` at an arc `xy`
    have hP₁ : P₁ ≠ [] := by rintro rfl; exact hL1 rfl
    have hP₂ : P₂ ≠ [] := by rintro rfl; exact hL2 rfl
    obtain ⟨x, hx⟩ := exists_endsAt hP₁
    obtain ⟨y, hy⟩ := exists_startsAt hP₂
    have hxyP : (x, y) ∈ listArcs (H i) := by
      rw [hP]; exact mem_listArcs_append.2 (Or.inr (Or.inr ⟨hx, hy⟩))
    obtain ⟨j1, j2⟩ := blockFn_join hc hnd hxyP
    rw [getLast?_flatMap (blockFn_ne_nil _) hx, j1, Option.some.injEq] at hx'
    rw [head?_flatMap (blockFn_ne_nil _) hy, j2, Option.some.injEq] at hy'
    have he' : sig F u v x y = (x', y') := Prod.ext hx' hy'
    have hnotG : (x, y) ∉ famArcs W := by
      intro hm
      obtain ⟨j, hj⟩ := mem_famArcs.1 hm
      exact hnot (mem_famArcs.2 ⟨j, he' ▸ sig_mem_listArcs_lift hc (IsPath.nodup (hWp j)) hj⟩)
    obtain ⟨S, hS1, hS2, hScard⟩ := hcert i P₁ P₂ hP x y hx hy hnotG
    have hv₁ : ∀ w ∈ P₁, w ≠ v := fun w hw => hHv i w (by rw [hP]; exact List.mem_append_left _ hw)
    have hv₂ : ∀ w ∈ P₂, w ≠ v := fun w hw => hHv i w (by rw [hP]; exact List.mem_append_right _ hw)
    refine ⟨preim u v S, fun z hz => mem_preim.2 (hS1 _ (mem_flatMap_blockFn hv₁ hz).1),
      fun z hz hzS => hS2 _ (mem_flatMap_blockFn hv₂ hz).1 (mem_preim.1 hzS), ?_⟩
    have hsub : outArcs (unionArcs (fun i => lift F u v (H i)) (fun j => lift F u v (W j)))
        (preim u v S) ⊆ (outArcs (unionArcs H W) S).image fun f => sig F u v f.1 f.2 := by
      intro e he
      obtain ⟨heU, he1, he2⟩ := mem_outArcs.1 he
      rcases mem_unionArcs_lift hc hHp hWp heU with rfl | ⟨x0, y0, hU0, hG0, rfl⟩
      · exfalso
        rw [mem_preim, merge_u] at he1
        rw [mem_preim, merge_v] at he2
        exact he2 he1
      · obtain ⟨hm1, hm2⟩ := merge_sig hG0
        rw [mem_preim, hm1] at he1
        rw [mem_preim, hm2] at he2
        exact Finset.mem_image.2 ⟨(x0, y0), mem_outArcs.2 ⟨hU0, he1, he2⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hScard)
  · -- the cut is inside the block `[u, v]` of `H i`
    obtain ⟨hwu, hab, rfl, rfl⟩ := blockFn_eq_append hXY hX hY
    subst w
    have hnd' : (P₁ ++ u :: P₂).Nodup := hP ▸ hnd
    have hu₁ : u ∉ P₁ := fun h' => (List.nodup_append.1 hnd').2.2 u h' u List.mem_cons_self rfl
    have hu₂ : u ∉ P₂ := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
    rw [flatMap_blockFn_of_not_mem hu₁] at hx'
    rw [flatMap_blockFn_of_not_mem hu₂] at hy'
    rw [flatMap_blockFn_of_not_mem hu₁, flatMap_blockFn_of_not_mem hu₂]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hx'
    simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hy'
    subst x' y'
    have hv₁ : ∀ z ∈ P₁, z ≠ v := fun z hz => hHv i z (by rw [hP]; exact List.mem_append_left _ hz)
    have hv₂ : ∀ z ∈ P₂, z ≠ v := fun z hz => hHv i z (by rw [hP]; simp [hz])
    have hwH : u ∈ H i := by rw [hP]; simp
    by_cases hA : CaseA F u v
    · -- `uv` is the only arc leaving `u`: the block starts at `u` because of the arc `xu` of `H i`
      have hβ := betaP_of_caseA hA (H i)
      have hα : alphaP F u v (H i) = u := (alphaP_betaP_of_ne hc hab).1
      obtain ⟨x, hxu, hαx⟩ := exists_pred_of_alphaP_ne_hub (P := H i) (by
        rw [hα, hub_of_caseA hA]; exact huv)
      have hαu : alpha F u v x = u := hαx ▸ hα
      have hlast : P₁.getLast? = some x := getLast?_of_mem_listArcs_mid hnd' (hP ▸ hxu)
      have hnotG : (x, u) ∉ famArcs W := by
        intro hm
        obtain ⟨j, hj⟩ := mem_famArcs.1 hm
        have h1 : alphaP F u v (W j) = u := (alphaP_of_mem_listArcs (IsPath.nodup (hWp j)) hj).trans hαu
        have h2 := betaP_of_caseA hA (W j)
        exact hnot (mem_famArcs.2 ⟨j, uv_mem_listArcs_lift (snd_mem_of_mem_listArcs hj)
          (by rw [h1, h2]; exact huv)⟩)
      obtain ⟨S, hS1, hS2, hScard⟩ := hcert i P₁ (u :: P₂) hP x u hlast rfl hnotG
      have hxS : (x, u) ∈ outArcs (unionArcs H W) S :=
        mem_outArcs.2 ⟨Finset.mem_union_left _ (mem_famArcs.2 ⟨i, hxu⟩),
          hS1 x (List.mem_of_getLast? hlast), hS2 u List.mem_cons_self⟩
      refine ⟨insert u (S.erase v), ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hv₁ z hz, hS1 z hz⟩)
        · rw [List.mem_singleton] at hz; subst hz; exact Finset.mem_insert_self _ _
      · intro z hz hzT
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.mem_singleton] at hz; subst hz
          rcases Finset.mem_insert.1 hzT with h' | h'
          · exact huv h'.symm
          · exact (Finset.mem_erase.1 h').1 rfl
        · rcases Finset.mem_insert.1 hzT with h' | h'
          · exact hu₂ (h' ▸ hz)
          · exact hS2 z (List.mem_cons_of_mem _ hz) (Finset.mem_erase.1 h').2
      · have hsub : outArcs (unionArcs (fun i => lift F u v (H i)) (fun j => lift F u v (W j)))
            (insert u (S.erase v)) ⊆ insert (u, v)
              (((outArcs (unionArcs H W) S).erase (x, u)).image fun f => sig F u v f.1 f.2) := by
          intro e he
          obtain ⟨heU, he1, he2⟩ := mem_outArcs.1 he
          rcases mem_unionArcs_lift hc hHp hWp heU with rfl | ⟨x0, y0, hU0, hG0, rfl⟩
          · exact Finset.mem_insert_self _ _
          refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x0, y0), Finset.mem_erase.2 ⟨?_, ?_⟩, rfl⟩)
          · rcases sig_cases hG0 with ⟨rfl, hx0u, hx0v, hs⟩ | ⟨rfl, hy0u, hy0v, hs⟩ |
              ⟨hx0u, hy0u, hx0v, hy0v, hs⟩
            · rw [hs] at he2
              intro heq
              simp only [Prod.mk.injEq] at heq
              rw [heq.1, hαu] at he2
              exact he2 (Finset.mem_insert_self _ _)
            · rw [hs, beta_of_caseA hA] at he1
              exfalso
              rcases Finset.mem_insert.1 he1 with h' | h'
              · exact huv h'.symm
              · exact (Finset.mem_erase.1 h').1 rfl
            · intro heq; simp only [Prod.mk.injEq] at heq; exact hy0u heq.2
          · refine mem_outArcs.2 ⟨hU0, ?_, ?_⟩
            · rcases sig_cases hG0 with ⟨rfl, hx0u, hx0v, hs⟩ | ⟨rfl, hy0u, hy0v, hs⟩ |
                ⟨hx0u, hy0u, hx0v, hy0v, hs⟩
              · rw [hs] at he1
                rcases Finset.mem_insert.1 he1 with h' | h'
                · exact absurd h' hx0u
                · exact (Finset.mem_erase.1 h').2
              · exfalso
                rw [hs, beta_of_caseA hA] at he1
                rcases Finset.mem_insert.1 he1 with h' | h'
                · exact huv h'.symm
                · exact (Finset.mem_erase.1 h').1 rfl
              · rw [hs] at he1
                rcases Finset.mem_insert.1 he1 with h' | h'
                · exact absurd h' hx0u
                · exact (Finset.mem_erase.1 h').2
            · rcases sig_cases hG0 with ⟨rfl, hx0u, hx0v, hs⟩ | ⟨rfl, hy0u, hy0v, hs⟩ |
                ⟨hx0u, hy0u, hx0v, hy0v, hs⟩
              · exact hS2 _ List.mem_cons_self
              · exfalso
                rw [hs, beta_of_caseA hA] at he1
                rcases Finset.mem_insert.1 he1 with h' | h'
                · exact huv h'.symm
                · exact (Finset.mem_erase.1 h').1 rfl
              · rw [hs] at he2
                exact fun hy0 => he2 (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hy0v, hy0⟩))
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + 1 := Finset.card_insert_le _ _
          _ ≤ ((outArcs (unionArcs H W) S).erase (x, u)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
          _ = (outArcs (unionArcs H W) S).card := Finset.card_erase_add_one hxS
          _ ≤ c := hScard
    · -- `uv` is the only arc entering `v`: the block ends at `v` because of the arc `uy` of `H i`
      have hα := alphaP_of_not_caseA hc hA (H i)
      have hβ : betaP F u v (H i) = v := (alphaP_betaP_of_ne hc hab).2
      obtain ⟨y, huy, hβy⟩ := exists_succ_of_betaP_ne_hub (P := H i) (by
        rw [hβ, hub_of_not_caseA hA]; exact huv.symm)
      have hβv : beta F u v y = v := hβy ▸ hβ
      have hhead : P₂.head? = some y := head?_of_mem_listArcs_mid hnd' (hP ▸ huy)
      have hnotG : (u, y) ∉ famArcs W := by
        intro hm
        obtain ⟨j, hj⟩ := mem_famArcs.1 hm
        have h1 : betaP F u v (W j) = v := (betaP_of_mem_listArcs (IsPath.nodup (hWp j)) hj).trans hβv
        have h2 := alphaP_of_not_caseA hc hA (W j)
        exact hnot (mem_famArcs.2 ⟨j, uv_mem_listArcs_lift (fst_mem_of_mem_listArcs hj)
          (by rw [h1, h2]; exact huv)⟩)
      have hP' : H i = (P₁ ++ [u]) ++ P₂ := by rw [hP]; simp
      obtain ⟨S, hS1, hS2, hScard⟩ := hcert i (P₁ ++ [u]) P₂ hP' u y (by simp) hhead hnotG
      have huS : u ∈ S := hS1 u (by simp)
      have hyS : (u, y) ∈ outArcs (unionArcs H W) S :=
        mem_outArcs.2 ⟨Finset.mem_union_left _ (mem_famArcs.2 ⟨i, huy⟩), huS,
          hS2 y (List.mem_of_mem_head? hhead)⟩
      refine ⟨S.erase v, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact Finset.mem_erase.2 ⟨hv₁ z hz, hS1 z (List.mem_append_left _ hz)⟩
        · rw [List.mem_singleton] at hz; subst hz; exact Finset.mem_erase.2 ⟨huv, huS⟩
      · intro z hz hzT
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.mem_singleton] at hz; subst hz
          exact (Finset.mem_erase.1 hzT).1 rfl
        · exact hS2 z hz (Finset.mem_erase.1 hzT).2
      · have hsub : outArcs (unionArcs (fun i => lift F u v (H i)) (fun j => lift F u v (W j)))
            (S.erase v) ⊆ insert (u, v)
              (((outArcs (unionArcs H W) S).erase (u, y)).image fun f => sig F u v f.1 f.2) := by
          intro e he
          obtain ⟨heU, he1, he2⟩ := mem_outArcs.1 he
          rcases mem_unionArcs_lift hc hHp hWp heU with rfl | ⟨x0, y0, hU0, hG0, rfl⟩
          · exact Finset.mem_insert_self _ _
          refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(x0, y0), Finset.mem_erase.2 ⟨?_, ?_⟩, rfl⟩)
          · rcases sig_cases hG0 with ⟨rfl, hx0u, hx0v, hs⟩ | ⟨rfl, hy0u, hy0v, hs⟩ |
              ⟨hx0u, hy0u, hx0v, hy0v, hs⟩
            · intro heq; simp only [Prod.mk.injEq] at heq; exact hx0u heq.1
            · rw [hs] at he1
              intro heq
              simp only [Prod.mk.injEq] at heq
              rw [heq.2, hβv] at he1
              exact (Finset.mem_erase.1 he1).1 rfl
            · intro heq; simp only [Prod.mk.injEq] at heq; exact hx0u heq.1
          · refine mem_outArcs.2 ⟨hU0, ?_, ?_⟩
            · rcases sig_cases hG0 with ⟨rfl, hx0u, hx0v, hs⟩ | ⟨rfl, hy0u, hy0v, hs⟩ |
                ⟨hx0u, hy0u, hx0v, hy0v, hs⟩
              · rw [hs] at he1; exact (Finset.mem_erase.1 he1).2
              · exact huS
              · rw [hs] at he1; exact (Finset.mem_erase.1 he1).2
            · rcases sig_cases hG0 with ⟨rfl, hx0u, hx0v, hs⟩ | ⟨rfl, hy0u, hy0v, hs⟩ |
                ⟨hx0u, hy0u, hx0v, hy0v, hs⟩
              · exfalso
                rw [hs, alpha_of_not_caseA hc hA] at he2
                exact he2 (Finset.mem_erase.2 ⟨huv, huS⟩)
              · rw [hs] at he2
                exact fun hy0 => he2 (Finset.mem_erase.2 ⟨hy0v, hy0⟩)
              · rw [hs] at he2
                exact fun hy0 => he2 (Finset.mem_erase.2 ⟨hy0v, hy0⟩)
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + 1 := Finset.card_insert_le _ _
          _ ≤ ((outArcs (unionArcs H W) S).erase (u, y)).card + 1 :=
            Nat.add_le_add_right Finset.card_image_le 1
          _ = (outArcs (unionArcs H W) S).card := Finset.card_erase_add_one hyS
          _ ≤ c := hScard

/-- **One butterfly contraction.** If the contraction of a contractible arc `uv` of `F` has a split web
with `a` horizontal and `b` vertical paths and an arc-cut certificate of size `c`, then so has `F`. -/
theorem HasSplitWebCert.of_contract (hc : IsContractibleArc F u v) {a b c : ℕ}
    (hG : HasSplitWebCert (contract F u v h) a b c) : HasSplitWebCert F a b c := by
  obtain ⟨H1, H2, V1, V2, hw, hcert⟩ := hG
  exact ⟨_, _, _, _, isSplitWeb_lift hc hw,
    hasCutCert_lift hc (fun i => (hw.1 i).1) (fun j => (hw.2.1 j).1) hcert
      (fun _ => List.flatMap_append.symm) (fun _ => List.flatMap_append.symm)⟩

end LiftCert

/-! ### Maps that are injective on the vertices and preserve arcs; isomorphisms -/

section Maps

variable {V W : Type} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] [DecidableEq W] in
theorem listArcs_map_eq (g : W → V) (l : List W) :
    listArcs (l.map g) = (listArcs l).map (Prod.map g g) := by
  unfold listArcs
  rw [← List.map_tail, List.zip_map]

/-- A split web with an arc-cut certificate is carried along a map `g` from `M` to `G` that is
injective on the vertices of `M`, maps vertices to vertices and arcs to arcs. -/
theorem HasSplitWebCert.of_map {M : Digraph W} {G : Digraph V} (g : W → V)
    (hinj : Set.InjOn g M.verts) (hv : ∀ x ∈ M.verts, g x ∈ G.verts)
    (ha : ∀ x y, (x, y) ∈ M.arcs → (g x, g y) ∈ G.arcs) {a b c : ℕ}
    (hM : HasSplitWebCert M a b c) : HasSplitWebCert G a b c := by
  obtain ⟨H1, H2, V1, V2, ⟨hH, hV, hHd, hVd, hS⟩, hcert⟩ := hM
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
  -- a common entry of two mapped lists of vertices of `M` is the image of a common entry
  have hcommon : ∀ {P Q : List W}, (∀ x ∈ P, x ∈ M.verts) → (∀ x ∈ Q, x ∈ M.verts) → ∀ z,
      z ∈ P.map g → z ∈ Q.map g → ∃ x ∈ P, x ∈ Q ∧ z = g x := by
    intro P Q hP hQ z hzP hzQ
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hzP
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hzQ
    exact ⟨x, hx, (hinj (hQ y hy) (hP x hx) hxy) ▸ hy, rfl⟩
  have hHv : ∀ i, ∀ x ∈ H1 i ++ H2 i, x ∈ M.verts := fun i x hx => IsPath.mem_verts (hH i).1 hx
  have hVv : ∀ j, ∀ x ∈ V1 j ++ V2 j, x ∈ M.verts := fun j x hx => IsPath.mem_verts (hV j).1 hx
  refine ⟨fun i => (H1 i).map g, fun i => (H2 i).map g, fun j => (V1 j).map g,
    fun j => (V2 j).map g, ⟨fun i => ⟨?_, ?_, ?_⟩, fun j => ⟨?_, ?_, ?_⟩, fun i i' hii' => ?_,
      fun j j' hjj' => ?_, fun i j => ⟨?_, ?_, ?_⟩⟩, ?_⟩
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
  · intro i L₁' L₂' hsplit x' y' hx' hy' hnot
    beta_reduce at hsplit hnot ⊢
    rw [← List.map_append] at hsplit
    obtain ⟨L₁, L₂, hL, rfl, rfl⟩ := List.map_eq_append_iff.1 hsplit
    rw [List.getLast?_map] at hx'
    rw [List.head?_map] at hy'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    have hnotM : (x, y) ∉ famArcs fun j => V1 j ++ V2 j := by
      intro hm
      obtain ⟨j, hj⟩ := mem_famArcs.1 hm
      refine hnot (mem_famArcs.2 ⟨j, ?_⟩)
      rw [← List.map_append, listArcs_map_eq]
      exact List.mem_map_of_mem (f := Prod.map g g) hj
    obtain ⟨S, hS1, hS2, hScard⟩ := hcert i L₁ L₂ hL x y hx hy hnotM
    have hLv : ∀ z ∈ L₁ ++ L₂, z ∈ M.verts := fun z hz => hHv i z (hL ▸ hz)
    -- membership of images in the image of `S`
    have himg : ∀ z ∈ M.verts, (g z ∈ (S.filter (· ∈ M.verts)).image g ↔ z ∈ S) := by
      intro z hz
      constructor
      · intro hgz
        obtain ⟨s, hs, hsz⟩ := Finset.mem_image.1 hgz
        obtain ⟨hsS, hsM⟩ := Finset.mem_filter.1 hs
        exact (hinj hsM hz hsz) ▸ hsS
      · intro hzS
        exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hzS, hz⟩, rfl⟩
    refine ⟨(S.filter (· ∈ M.verts)).image g, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact (himg w (hLv w (List.mem_append_left _ hw))).2 (hS1 w hw)
    · intro z hz hzS
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact hS2 w hw ((himg w (hLv w (List.mem_append_right _ hw))).1 hzS)
    · have hsub : outArcs (unionArcs (fun i => (H1 i).map g ++ (H2 i).map g)
          (fun j => (V1 j).map g ++ (V2 j).map g)) ((S.filter (· ∈ M.verts)).image g) ⊆
          (outArcs (unionArcs (fun i => H1 i ++ H2 i) (fun j => V1 j ++ V2 j)) S).image
            (Prod.map g g) := by
        intro e he
        obtain ⟨heU, he1, he2⟩ := mem_outArcs.1 he
        -- the arc is the image of an arc of a path of `M`
        have key : ∀ {P : List W}, IsPath M P → e ∈ listArcs (P.map g) →
            ∃ x y, (x, y) ∈ listArcs P ∧ x ∈ M.verts ∧ y ∈ M.verts ∧ e = (g x, g y) := by
          intro P hP heP
          rw [listArcs_map_eq] at heP
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.1 heP
          exact ⟨x, y, hxy, IsPath.mem_verts hP (fst_mem_of_mem_listArcs hxy),
            IsPath.mem_verts hP (snd_mem_of_mem_listArcs hxy), rfl⟩
        obtain ⟨x0, y0, hU0, hx0, hy0, rfl⟩ : ∃ x y, (x, y) ∈ unionArcs (fun i => H1 i ++ H2 i)
            (fun j => V1 j ++ V2 j) ∧ x ∈ M.verts ∧ y ∈ M.verts ∧ e = (g x, g y) := by
          rcases Finset.mem_union.1 heU with he' | he'
          · obtain ⟨i, hi⟩ := mem_famArcs.1 he'
            rw [← List.map_append] at hi
            obtain ⟨x, y, hxy, hx, hy, rfl⟩ := key (hH i).1 hi
            exact ⟨x, y, Finset.mem_union_left _ (mem_famArcs.2 ⟨i, hxy⟩), hx, hy, rfl⟩
          · obtain ⟨j, hj⟩ := mem_famArcs.1 he'
            rw [← List.map_append] at hj
            obtain ⟨x, y, hxy, hx, hy, rfl⟩ := key (hV j).1 hj
            exact ⟨x, y, Finset.mem_union_right _ (mem_famArcs.2 ⟨j, hxy⟩), hx, hy, rfl⟩
        exact Finset.mem_image.2 ⟨(x0, y0), mem_outArcs.2 ⟨hU0, (himg x0 hx0).1 he1,
          fun h' => he2 ((himg y0 hy0).2 h')⟩, rfl⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hScard)

/-- **Isomorphisms.** If `G` is isomorphic to `M` and `M` has a split web with an arc-cut certificate,
then so has `G` (carried along the inverse of the isomorphism). -/
theorem HasSplitWebCert.of_isIso {G : Digraph V} {M : Digraph W} (hiso : IsIso G M) {a b c : ℕ}
    (hM : HasSplitWebCert M a b c) : HasSplitWebCert G a b c := by
  obtain ⟨f, hbij, harc⟩ := hiso
  by_cases hne : Nonempty V
  · set g : W → V := Function.invFunOn f G.verts with hg
    have hinv : Set.InvOn g f G.verts M.verts := hbij.invOn_invFunOn
    have hgv : ∀ y ∈ M.verts, g y ∈ G.verts := fun y hy => hbij.surjOn.mapsTo_invFunOn hy
    have hfg : ∀ y ∈ M.verts, f (g y) = y := fun y hy => hinv.2 hy
    refine HasSplitWebCert.of_map g hinv.2.injOn hgv (fun x y hxy => ?_) hM
    have hx := (M.arcs_sub _ hxy).1
    have hy := (M.arcs_sub _ hxy).2
    rw [harc _ (hgv x hx) _ (hgv y hy), hfg x hx, hfg y hy]
    exact hxy
  · -- no vertices: `M` has no vertices, so there are no paths
    have hMv : ∀ x, x ∉ M.verts := fun x hx => by
      obtain ⟨y, -, -⟩ := hbij.surjOn hx
      exact hne ⟨y⟩
    obtain ⟨H1, H2, V1, V2, hw, hcert⟩ := hM
    have ha0 : a = 0 := by
      by_contra ha
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hw.1 ⟨0, by omega⟩).2.1
      exact hMv x (IsPath.mem_verts (hw.1 _).1 (List.mem_append_left _ hx))
    have hb0 : b = 0 := by
      by_contra hb
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hw.2.1 ⟨0, by omega⟩).2.1
      exact hMv x (IsPath.mem_verts (hw.2.1 _).1 (List.mem_append_left _ hx))
    subst ha0 hb0
    exact ⟨fun _ => [], fun _ => [], fun _ => [], fun _ => [], ⟨fun i => i.elim0, fun j => j.elim0,
      fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩

end Maps

/-! ### Sequences of butterfly contractions; butterfly minors -/

section Minors

variable {V : Type} [DecidableEq V]

/-- **Sequences of butterfly contractions.** If `F` butterfly contracts to `G` and `G` has a split web
with an arc-cut certificate, then so has `F`. -/
theorem HasSplitWebCert.of_butterflyContracts {F G : Digraph V} (hFG : ButterflyContracts F G)
    {a b c : ℕ} (hG : HasSplitWebCert G a b c) : HasSplitWebCert F a b c := by
  induction hFG with
  | refl F => exact hG
  | step F G u v h hc _ ih => exact HasSplitWebCert.of_contract hc (ih hG)

end Minors

/-- **Butterfly minors.** If `M` is a butterfly minor of `D` and `M` has a split web with `a`
horizontal and `b` vertical paths and an arc-cut certificate of size `c`, then so has `D`. -/
theorem HasSplitWebCert.of_isButterflyMinor {V W : Type} [DecidableEq V] [DecidableEq W]
    {M : Digraph W} {D : Digraph V} {a b c : ℕ} (hM : IsButterflyMinor M D)
    (h : HasSplitWebCert M a b c) : HasSplitWebCert D a b c := by
  obtain ⟨F, G, hFD, hFG, hiso⟩ := hM
  exact Paper.Lib.WebSplit.HasSplitWebCert.mono hFD
    (HasSplitWebCert.of_butterflyContracts hFG (HasSplitWebCert.of_isIso hiso h))

end Paper.Lib.WebContract
