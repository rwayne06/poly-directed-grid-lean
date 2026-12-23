import Paper.Statements.Stage3b
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Non-vacuity witness for `lem:s3-growth` (main.tex lines 9181-9189)

For `p ≤ 2` the hypotheses of `lem:s3-growth` are contradictory (the largest rank-`p` fiber of `[g,h']`
has at least one element, while the conclusion would give it more than `1 ≥ p!/2` elements), so a witness
needs `p ≥ 3` and a setting in which some bijections are not realized. The instance has `p = N = 3`,
`m = 2`, `g = h = 1`, `h' = 2`, `L = 3`, `a = 1` and `X = {1,2,3}`, on the vertex type `ℕ`:

* the cluster `S₁` on the vertices `0, …, 5`, with `A(S₁) = {0,1,2}`, `B(S₁) = {3,4,5}`, the orders
  `0 < 1 < 2` and `3 < 5 < 4`, and twelve arcs; among the bijections between its full interfaces, only the
  identity of the labels is realized in `S₁`;
* the cluster `S₂` on the vertices `10, …, 16`, with `A(S₂) = {10,11,12}`, `B(S₂) = {13,14,15}`, the orders
  `10 < 11 < 12` and `13 < 15 < 14`, and nineteen arcs; the bijections of `{1,2,3}` realized in `[2,2]` are
  the identity and the transpositions `(1 2)` and `(1 3)`;
* the joining linkage `𝓟₁ = {3 → 10, 5 → 11, 4 → 12}`, and the linkages `𝓛₁ = {0 → 3, 1 → 5, 2 → 4}` and
  `𝓛₂ = {10 → 16 → 13, 11 → 15, 12 → 14}`; the references are `R¹ = 0 3 10 16 13`, `R² = 1 5 11 15` and
  `R³ = 2 4 12 14`, with labels `1, 2, 3`.

Every permutation of `{1,2,3}` is a word of length at most `3` in the letters `(1 2)` and `(1 3)`
(`(2 3) = (1 2)(1 3)(1 2)`, `words_le`), and the fiber `Φ_{1,1}({1,2,3},{1,2,3})` contains the identity
(`fiber11_pos`). Every bijection realized in `[1,2]` is the identity, `(1 2)` or `(1 3)`
(`realized12_vals`), so the only rank-`3` fiber of `[1,2]` has at most `3 = 3!/2` elements
(`maxFiber_le`), and the hypothesis `b ≤ p!/2` holds. (By a direct computation it has exactly these three
elements; only the upper bound is needed, and the Lean proof shows only it.) The upper bound is the only
part that needs the non-existence of linkages: every path of `D_{1,2}` from `S₁` to `S₂` consists of a
path of `S₁`, one arc of `𝓟₁` and a path of `S₂` (`split_path`); the paths of `S₁` and of `S₂` are
enumerated by a depth-first search (`dfs`, complete by `mem_dfs`), and the non-existence of the remaining
linkages is checked on these finite lists in the kernel (`check_S1`, `check_S2`). The finite facts about
the instance (paths, linkages, well-linkedness, one-shift routing) are checked by `decide +kernel`; the
witnesses for well-linkedness and one-shift routing are produced by a search (`findLink`, `findPaths`)
and then checked.

The theorem `lem_s3_growth_hyps` states all the hypotheses of `Paper.Statements.lem_s3_growth`, in its
order, for this instance; the `example` at the end applies the statement to it.
-/

namespace Paper.Checks

open Paper.Defs

namespace S3GrowthAux

/-! ### Decidability of the notions, for evaluation in the kernel -/

local instance instDecIsWalk (D : Digraph ℕ) (Q : List ℕ) : Decidable (IsWalk D Q) := by
  unfold IsWalk; infer_instance

local instance instDecIsPath (D : Digraph ℕ) (Q : List ℕ) : Decidable (IsPath D Q) := by
  unfold IsPath; infer_instance

local instance instDecStartsAt (Q : List ℕ) (x : ℕ) : Decidable (StartsAt Q x) := by
  unfold StartsAt; infer_instance

local instance instDecEndsAt (Q : List ℕ) (x : ℕ) : Decidable (EndsAt Q x) := by
  unfold EndsAt; infer_instance

theorem isLinkage_iff (D : Digraph ℕ) (R : Finset (List ℕ)) :
    IsLinkage D R ↔ (∀ Q ∈ R, IsPath D Q) ∧
      ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset := Iff.rfl

local instance instDecIsLinkage (D : Digraph ℕ) (R : Finset (List ℕ)) : Decidable (IsLinkage D R) :=
  decidable_of_iff _ (isLinkage_iff D R).symm

local instance instDecIsXYLinkage (D : Digraph ℕ) (X Y : Finset ℕ) (R : Finset (List ℕ)) :
    Decidable (IsXYLinkage D X Y R) := by
  unfold IsXYLinkage IsXYPath; infer_instance

local instance instDecIsOrderedPair (F : Digraph ℕ) (a b : List ℕ) : Decidable (IsOrderedPair F a b) := by
  unfold IsOrderedPair; infer_instance

local instance instDecIsPartialMatching (a b : List ℕ) (M : Finset (ℕ × ℕ)) :
    Decidable (IsPartialMatching a b M) := by
  unfold IsPartialMatching; infer_instance

local instance instDecIsIncreasingMatching (a b : List ℕ) (M : Finset (ℕ × ℕ)) :
    Decidable (IsIncreasingMatching a b M) := by
  unfold IsIncreasingMatching; infer_instance

local instance instDecIsIdentityPair (a b : List ℕ) (e : ℕ × ℕ) : Decidable (IsIdentityPair a b e) := by
  unfold IsIdentityPair; infer_instance

local instance instDecIsForwardShift (a b : List ℕ) (e : ℕ × ℕ) : Decidable (IsForwardShift a b e) := by
  unfold IsForwardShift; infer_instance

local instance instDecIsOrderOf (a : List ℕ) (A : Finset ℕ) : Decidable (IsOrderOf a A) := by
  unfold IsOrderOf; infer_instance

/-! ### Enumeration of paths -/

/-- The out-neighbours of `v` in the arc list `as`. -/
def succs (as : List (ℕ × ℕ)) (v : ℕ) : List ℕ := (as.filter (fun e => e.1 == v)).map Prod.snd

/-- Depth-first search: the paths with at most `k + 1` vertices that start at `v`, avoid `vis`, and
follow the arcs of `as`. -/
def dfs (as : List (ℕ × ℕ)) : ℕ → List ℕ → ℕ → List (List ℕ)
  | 0, _, v => [[v]]
  | k + 1, vis, v => [v] :: ((succs as v).filter (fun w => decide (w ∉ v :: vis))).flatMap
      (fun w => (dfs as k (v :: vis) w).map (v :: ·))

/-- Completeness of `dfs`: every path that starts at `v`, avoids `vis`, follows the arcs of `as` and has
at most `k + 1` vertices is listed. -/
theorem mem_dfs (as : List (ℕ × ℕ)) : ∀ (k : ℕ) (vis : List ℕ) (v : ℕ) (rest : List ℕ),
    (v :: rest).Nodup → (∀ x ∈ v :: rest, x ∉ vis) → (v :: rest).IsChain (fun a b => (a, b) ∈ as) →
    rest.length ≤ k → v :: rest ∈ dfs as k vis v
  | 0, vis, v, [], _, _, _, _ => by simp [dfs]
  | 0, _, _, _ :: _, _, _, _, h => by simp at h
  | k + 1, vis, v, [], _, _, _, _ => by simp [dfs]
  | k + 1, vis, v, w :: rest, hnd, hvis, hch, hlen => by
    have hvw : (v, w) ∈ as := (List.isChain_cons_cons.1 hch).1
    have hch' := (List.isChain_cons_cons.1 hch).2
    have hnd' : (w :: rest).Nodup := (List.nodup_cons.1 hnd).2
    have hwv : w ≠ v := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    simp only [dfs, List.mem_cons]
    right
    rw [List.mem_flatMap]
    refine ⟨w, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [succs, List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨(v, w), ⟨hvw, rfl⟩, rfl⟩
      · simp only [decide_eq_true_eq, not_or]
        exact ⟨hwv, hvis w (by simp)⟩
    · rw [List.mem_map]
      refine ⟨w :: rest, mem_dfs as k (v :: vis) w rest hnd' ?_ hch' (by simpa using hlen), rfl⟩
      intro x hx hx'
      rcases List.mem_cons.1 hx' with h | h
      · subst h
        exact (List.nodup_cons.1 hnd).1 hx
      · exact hvis x (List.mem_cons_of_mem _ hx) h

/-- A path with no repeated vertex inside a vertex list `vs` has at most `vs.length` vertices. -/
theorem length_le_of_nodup {Q vs : List ℕ} (hQ : Q.Nodup) (hsub : ∀ x ∈ Q, x ∈ vs) :
    Q.length ≤ vs.length := by
  rw [← List.toFinset_card_of_nodup hQ]
  calc Q.toFinset.card ≤ vs.toFinset.card :=
        Finset.card_le_card (fun x hx => List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx)))
    _ ≤ vs.length := List.toFinset_card_le vs

/-! ### Splitting a walk at the passage from one vertex class to another -/

/-- A chain that starts in a class `V₂` with no arc back to `V₁` stays in `V₂` and uses only `R₂`-arcs. -/
theorem chain_stay (R R1 R2 J : ℕ → ℕ → Prop) (V1 V2 : ℕ → Prop)
    (hR : ∀ u v, R u v → (V1 u ∧ V1 v ∧ R1 u v) ∨ (V1 u ∧ V2 v ∧ J u v) ∨ (V2 u ∧ V2 v ∧ R2 u v))
    (hdisj : ∀ v, V1 v → ¬ V2 v) :
    ∀ (w : ℕ) (rest : List ℕ), (w :: rest).IsChain R → V2 w →
      (w :: rest).IsChain R2 ∧ ∀ x ∈ w :: rest, V2 x
  | w, [], _, hw => ⟨List.isChain_singleton w, by simpa using hw⟩
  | w, w' :: rest, hch, hw => by
    have hww' := (List.isChain_cons_cons.1 hch).1
    rcases hR w w' hww' with h | h | h
    · exact absurd hw (hdisj w h.1)
    · exact absurd hw (hdisj w h.1)
    · obtain ⟨ih1, ih2⟩ := chain_stay R R1 R2 J V1 V2 hR hdisj w' rest
        (List.isChain_cons_cons.1 hch).2 h.2.1
      refine ⟨List.isChain_cons_cons.2 ⟨h.2.2, ih1⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with hx | hx
      · exact hx ▸ hw
      · exact ih2 x hx

/-- A chain from the class `V₁` to the class `V₂`, where arcs go inside `V₁` (`R₁`), from `V₁` to `V₂`
(`J`) or inside `V₂` (`R₂`), is an `R₁`-chain in `V₁`, followed by one `J`-arc, followed by an `R₂`-chain
in `V₂`. -/
theorem chain_split (R R1 R2 J : ℕ → ℕ → Prop) (V1 V2 : ℕ → Prop)
    (hR : ∀ u v, R u v → (V1 u ∧ V1 v ∧ R1 u v) ∨ (V1 u ∧ V2 v ∧ J u v) ∨ (V2 u ∧ V2 v ∧ R2 u v))
    (hdisj : ∀ v, V1 v → ¬ V2 v) :
    ∀ (u : ℕ) (rest : List ℕ), (u :: rest).IsChain R → V1 u → (∀ y ∈ (u :: rest).getLast?, V2 y) →
      ∃ l1 b a l2, u :: rest = l1 ++ b :: a :: l2 ∧ (l1 ++ [b]).IsChain R1 ∧ (∀ x ∈ l1 ++ [b], V1 x) ∧
        J b a ∧ (a :: l2).IsChain R2 ∧ ∀ x ∈ a :: l2, V2 x
  | u, [], _, hu, hlast => absurd (hlast u (by simp)) (hdisj u hu)
  | u, w :: rest, hch, hu, hlast => by
    have huw := (List.isChain_cons_cons.1 hch).1
    have hch' := (List.isChain_cons_cons.1 hch).2
    rcases hR u w huw with h | h | h
    · have hlast' : ∀ y ∈ (w :: rest).getLast?, V2 y := by
        intro y hy
        exact hlast y (by rw [List.getLast?_cons_cons]; exact hy)
      obtain ⟨l1, b, a, l2, heq, hc1, hv1, hJ, hc2, hv2⟩ :=
        chain_split R R1 R2 J V1 V2 hR hdisj w rest hch' h.2.1 hlast'
      refine ⟨u :: l1, b, a, l2, by rw [heq]; rfl, ?_, ?_, hJ, hc2, hv2⟩
      · refine List.IsChain.cons hc1 ?_
        intro y hy
        have hhead : (l1 ++ [b]).head? = some w := by
          have : (w :: rest).head? = some w := rfl
          rw [heq] at this
          cases l1 with
          | nil => simpa using this
          | cons c l1 => simpa using this
        have hy' : y ∈ (l1 ++ [b]).head? := hy
        rw [hhead] at hy'
        cases hy'
        exact h.2.2
      · intro x hx
        rcases List.mem_cons.1 hx with hx | hx
        · exact hx ▸ hu
        · exact hv1 x hx
    · obtain ⟨hc2, hv2⟩ := chain_stay R R1 R2 J V1 V2 hR hdisj w rest hch' h.2.1
      exact ⟨[], u, w, rest, rfl, List.isChain_singleton u, by simpa using hu, h.2.2, hc2, hv2⟩
    · exact absurd h.1 (hdisj u hu)

/-! ### The instance -/

/-- The vertices of the cluster `S₁`. -/
def V1L : List ℕ := [0, 1, 2, 3, 4, 5]

/-- The vertices of the cluster `S₂`. -/
def V2L : List ℕ := [10, 11, 12, 13, 14, 15, 16]

/-- The arcs of `S₁`. -/
def A1L : List (ℕ × ℕ) :=
  [(0, 3), (1, 2), (1, 5), (2, 1), (2, 4), (2, 5), (3, 2), (3, 5), (4, 1), (4, 3), (5, 0), (5, 2)]

/-- The arcs of `S₂`. -/
def A2L : List (ℕ × ℕ) :=
  [(10, 11), (10, 12), (10, 15), (10, 16), (11, 10), (11, 12), (11, 13), (11, 15), (12, 10), (12, 11),
    (12, 13), (12, 14), (13, 10), (13, 15), (14, 10), (15, 11), (16, 13), (16, 14), (16, 15)]

/-- The arcs of the joining linkage `𝓟₁`. -/
def JL : List (ℕ × ℕ) := [(3, 10), (5, 11), (4, 12)]

/-- The digraph with vertex list `vs` and arc list `as`. -/
def mkG (vs : List ℕ) (as : List (ℕ × ℕ)) (h1 : ∀ e ∈ as, e.1 ∈ vs ∧ e.2 ∈ vs)
    (h2 : ∀ e ∈ as, e.1 ≠ e.2) : Digraph ℕ where
  verts := vs.toFinset
  arcs := as.toFinset
  arcs_sub e he := by
    rw [List.mem_toFinset] at he
    exact ⟨List.mem_toFinset.2 (h1 e he).1, List.mem_toFinset.2 (h1 e he).2⟩
  loopless e he := h2 e (List.mem_toFinset.1 he)

/-- The cluster `S₁`. -/
def S1 : Digraph ℕ := mkG V1L A1L (by decide) (by decide)

/-- The cluster `S₂`. -/
def S2 : Digraph ℕ := mkG V2L A2L (by decide) (by decide)

/-- The ambient digraph: the two clusters and the arcs of `𝓟₁`. -/
def DD : Digraph ℕ := mkG (V1L ++ V2L) (A1L ++ A2L ++ JL) (by decide) (by decide)

/-- The path of well-linked sets: clusters `S₁, S₂`, interfaces, and the joining linkage `𝓟₁`. -/
def PW : WLData ℕ where
  S i := if i = 1 then S1 else if i = 2 then S2 else Digraph.empty
  A i := if i = 1 then {0, 1, 2} else if i = 2 then {10, 11, 12} else ∅
  B i := if i = 1 then {3, 4, 5} else if i = 2 then {13, 14, 15} else ∅
  P i := if i = 1 then {[3, 10], [5, 11], [4, 12]} else ∅

/-- The reference paths, by label. -/
def refL : ℕ → List ℕ
  | 1 => [0, 3, 10, 16, 13]
  | 2 => [1, 5, 11, 15]
  | 3 => [2, 4, 12, 14]
  | _ => []

/-- The setting of `def:s3-oneshift-refs`: width `3`, two clusters. -/
def sG : S3Refs ℕ where
  D := DD
  P := PW
  N := 3
  m := 2
  ordA i := if i = 1 then [0, 1, 2] else if i = 2 then [10, 11, 12] else []
  ordB i := if i = 1 then [3, 5, 4] else if i = 2 then [13, 15, 14] else []
  L i := if i = 1 then {[0, 3], [1, 5], [2, 4]} else if i = 2 then {[10, 16, 13], [11, 15], [12, 14]} else ∅
  ref := refL

/-! ### The non-existence checks -/

/-- Two lists of vertices without a common entry. -/
def LDisj (P Q : List ℕ) : Prop := ∀ x ∈ P, x ∉ Q

instance (P Q : List ℕ) : Decidable (LDisj P Q) := by unfold LDisj; infer_instance

/-- The arcs of `D_{1,2}`: those of `S₁`, of `𝓟₁` and of `S₂`. -/
theorem part12_arcs' : ∀ e ∈ (PW.part 1 2).arcs, e ∈ A1L ∨ e ∈ JL ∨ e ∈ A2L := by
  decide +kernel

theorem A1L_sub : ∀ e ∈ A1L, e.1 ∈ V1L ∧ e.2 ∈ V1L := by decide

theorem JL_sub : ∀ e ∈ JL, e.1 ∈ V1L ∧ e.2 ∈ V2L := by decide

theorem A2L_sub : ∀ e ∈ A2L, e.1 ∈ V2L ∧ e.2 ∈ V2L := by decide

theorem V12_disj : ∀ v ∈ V1L, v ∉ V2L := by decide

/-- The arcs of `D_{1,2}`: inside `S₁`, from `S₁` to `S₂` along `𝓟₁`, or inside `S₂`. -/
theorem part12_arcs : ∀ e ∈ (PW.part 1 2).arcs, (e.1 ∈ V1L ∧ e.2 ∈ V1L ∧ e ∈ A1L) ∨
    (e.1 ∈ V1L ∧ e.2 ∈ V2L ∧ e ∈ JL) ∨ (e.1 ∈ V2L ∧ e.2 ∈ V2L ∧ e ∈ A2L) := by
  intro e he
  rcases part12_arcs' e he with h | h | h
  · exact Or.inl ⟨(A1L_sub e h).1, (A1L_sub e h).2, h⟩
  · exact Or.inr (Or.inl ⟨(JL_sub e h).1, (JL_sub e h).2, h⟩)
  · exact Or.inr (Or.inr ⟨(A2L_sub e h).1, (A2L_sub e h).2, h⟩)

/-- In `S₁`, three disjoint paths from `0, 1, 2` that end at tails of arcs of `𝓟₁` end at `3, 5, 4`
respectively, so that the arcs of `𝓟₁` lead to `10, 11, 12`. -/
theorem check_S1 : ∀ P1 ∈ dfs A1L 5 [] 0, ∀ P2 ∈ dfs A1L 5 [] 1, LDisj P1 P2 →
    ∀ P3 ∈ dfs A1L 5 [] 2, LDisj P1 P3 → LDisj P2 P3 → ∀ e1 ∈ JL, ∀ e2 ∈ JL, ∀ e3 ∈ JL,
      P1.getLast? = some e1.1 → P2.getLast? = some e2.1 → P3.getLast? = some e3.1 →
      e1.2 = 10 ∧ e2.2 = 11 ∧ e3.2 = 12 := by
  decide +kernel

/-- The end triples of the three bijections `(1)(2 3)`, `(1 2 3)`, `(1 3 2)` (as `b₂(φ(1)), b₂(φ(2)),
b₂(φ(3))`, with `b₂(1) = 13`, `b₂(2) = 15`, `b₂(3) = 14`). -/
def badEnds : List (Option ℕ × Option ℕ × Option ℕ) :=
  [(some 13, some 14, some 15), (some 15, some 14, some 13), (some 14, some 13, some 15)]

/-- In `S₂`, no three disjoint paths from `10, 11, 12` end at one of the triples `badEnds`. -/
theorem check_S2 : ∀ Q1 ∈ dfs A2L 6 [] 10, ∀ Q2 ∈ dfs A2L 6 [] 11, LDisj Q1 Q2 →
    ∀ Q3 ∈ dfs A2L 6 [] 12, LDisj Q1 Q3 → LDisj Q2 Q3 →
      (Q1.getLast?, Q2.getLast?, Q3.getLast?) ∉ badEnds := by
  decide +kernel

/-- A path of `D_{1,2}` from a vertex of `S₁` to a vertex of `S₂` is a path of `S₁` (listed by `dfs`),
followed by an arc of `𝓟₁`, followed by a path of `S₂` (listed by `dfs`). -/
theorem split_path {Q : List ℕ} {u y : ℕ} (hQ : IsPath (PW.part 1 2) Q) (hu : StartsAt Q u)
    (hy : EndsAt Q y) (hu1 : u ∈ V1L) (hy2 : y ∈ V2L) :
    ∃ l1 b a l2, Q = l1 ++ b :: a :: l2 ∧ l1 ++ [b] ∈ dfs A1L 5 [] u ∧ (b, a) ∈ JL ∧
      a :: l2 ∈ dfs A2L 6 [] a ∧ (l1 ++ [b]).getLast? = some b ∧ (a :: l2).getLast? = some y := by
  obtain ⟨rest, rfl⟩ : ∃ rest, Q = u :: rest := by
    cases Q with
    | nil => simp [StartsAt] at hu
    | cons c rest =>
      simp only [StartsAt, List.head?_cons, Option.some.injEq] at hu
      exact ⟨rest, by rw [hu]⟩
  have hlast : ∀ y' ∈ (u :: rest).getLast?, y' ∈ V2L := by
    intro y' hy'
    have : (u :: rest).getLast? = some y := hy
    rw [this] at hy'
    cases hy'
    exact hy2
  obtain ⟨l1, b, a, l2, heq, hc1, hv1, hJ, hc2, hv2⟩ :=
    chain_split (fun a b => (a, b) ∈ (PW.part 1 2).arcs) (fun a b => (a, b) ∈ A1L)
      (fun a b => (a, b) ∈ A2L) (fun a b => (a, b) ∈ JL) (· ∈ V1L) (· ∈ V2L)
      (fun a b h => part12_arcs (a, b) h) V12_disj u rest hQ.1.2.2 hu1 hlast
  have heq' : u :: rest = (l1 ++ [b]) ++ (a :: l2) := by rw [heq]; simp
  have hnd : ((l1 ++ [b]) ++ (a :: l2)).Nodup := heq' ▸ hQ.2
  have hnd1 := (List.nodup_append.1 hnd).1
  have hnd2 := (List.nodup_append.1 hnd).2.1
  obtain ⟨t, ht⟩ : ∃ t, l1 ++ [b] = u :: t := by
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨[], by rw [heq.1]; rfl⟩
    | cons c l1 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact ⟨l1 ++ [b], by rw [heq.1]; rfl⟩
  refine ⟨l1, b, a, l2, heq, ?_, hJ, ?_, by simp, ?_⟩
  · rw [ht] at hnd1 hc1 hv1 ⊢
    refine mem_dfs A1L 5 [] u t hnd1 (fun x _ h => by simp at h) hc1 ?_
    have := length_le_of_nodup hnd1 hv1
    simp only [List.length_cons, V1L, List.length] at this
    omega
  · refine mem_dfs A2L 6 [] a l2 hnd2 (fun x _ h => by simp at h) hc2 ?_
    have := length_le_of_nodup hnd2 hv2
    simp only [List.length_cons, V2L, List.length] at this
    omega
  · have : (u :: rest).getLast? = some y := hy
    rw [heq', List.getLast?_append] at this
    simpa [List.getLast?_cons] using this

/-! ### Bijections of `[3]` -/

/-- The label set `[3] = {1, 2, 3}`. -/
abbrev T3 : Finset ℕ := Finset.Icc 1 3

/-- The label `1`. -/
def x1 : ↥T3 := ⟨1, by decide⟩

/-- The label `2`. -/
def x2 : ↥T3 := ⟨2, by decide⟩

/-- The label `3`. -/
def x3 : ↥T3 := ⟨3, by decide⟩

theorem T3_cases (x : ↥T3) : x = x1 ∨ x = x2 ∨ x = x3 := by
  obtain ⟨x, hx⟩ := x
  have : x = 1 ∨ x = 2 ∨ x = 3 := by simp only [Finset.mem_Icc] at hx; omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The values `(φ(1), φ(2), φ(3))` of a bijection of `[3]`. -/
def vals (φ : ↥T3 ≃ ↥T3) : ℕ × ℕ × ℕ := ((φ x1 : ℕ), (φ x2 : ℕ), (φ x3 : ℕ))

theorem vals_inj {φ ψ : ↥T3 ≃ ↥T3} (h : vals φ = vals ψ) : φ = ψ := by
  simp only [vals, Prod.mk.injEq] at h
  ext x
  rcases T3_cases x with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem vals_mem (φ : ↥T3 ≃ ↥T3) : vals φ ∈ T3 ×ˢ T3 ×ˢ T3 ∧ (vals φ).1 ≠ (vals φ).2.1 ∧
    (vals φ).1 ≠ (vals φ).2.2 ∧ (vals φ).2.1 ≠ (vals φ).2.2 := by
  have hne : ∀ x y : ↥T3, x ≠ y → (φ x : ℕ) ≠ φ y := fun x y hxy h =>
    hxy (φ.injective (Subtype.ext h))
  refine ⟨Finset.mem_product.2 ⟨(φ x1).2, Finset.mem_product.2 ⟨(φ x2).2, (φ x3).2⟩⟩,
    hne _ _ (by decide), hne _ _ (by decide), hne _ _ (by decide)⟩

/-- The three bijections realized in `[2,2]` and in `[1,2]`: the identity, `(1 2)` and `(1 3)`. -/
def good : Finset (ℕ × ℕ × ℕ) := {(1, 2, 3), (2, 1, 3), (3, 2, 1)}

/-- A bijection of `[3]` whose end triple in `S₂` is not one of `badEnds` is one of `good`. -/
theorem good_of_not_bad : ∀ t ∈ T3 ×ˢ T3 ×ˢ T3, t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 →
    (some (sG.b 2 t.1), some (sG.b 2 t.2.1), some (sG.b 2 t.2.2)) ∉ badEnds → t ∈ good := by
  decide +kernel

theorem ldisj_of {P P' Q Q' : List ℕ} (h : Disjoint Q.toFinset Q'.toFinset) (hP : ∀ x ∈ P, x ∈ Q)
    (hP' : ∀ x ∈ P', x ∈ Q') : LDisj P P' := fun x hx hx' =>
  Finset.disjoint_left.1 h (List.mem_toFinset.2 (hP x hx)) (List.mem_toFinset.2 (hP' x hx'))

theorem sub_left {l1 l2 : List ℕ} {b a : ℕ} : ∀ x ∈ l1 ++ [b], x ∈ l1 ++ b :: a :: l2 := by
  intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hx ⊢; tauto

theorem sub_right {l1 l2 : List ℕ} {b a : ℕ} : ∀ x ∈ a :: l2, x ∈ l1 ++ b :: a :: l2 := by
  intro x hx; simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto

/-- Every bijection of `[3]` realized in `[1,2]` is one of `good`. -/
theorem realized12_vals (φ : ↥T3 ≃ ↥T3) (h : sG.IsRealized 1 2 φ) : vals φ ∈ good := by
  obtain ⟨Q, hQ, hdisj⟩ := h
  have ha : sG.a 1 x1 = 0 ∧ sG.a 1 x2 = 1 ∧ sG.a 1 x3 = 2 := by decide +kernel
  have hb2 : ∀ y : ↥T3, sG.b 2 y ∈ V2L := by decide +kernel
  have s1 := split_path (hQ x1).1 (ha.1 ▸ (hQ x1).2.1) (hQ x1).2.2 (by decide) (hb2 _)
  have s2 := split_path (hQ x2).1 (ha.2.1 ▸ (hQ x2).2.1) (hQ x2).2.2 (by decide) (hb2 _)
  have s3 := split_path (hQ x3).1 (ha.2.2 ▸ (hQ x3).2.1) (hQ x3).2.2 (by decide) (hb2 _)
  obtain ⟨l1, b1, a1, m1, e1, d1, j1, f1, g1, k1⟩ := s1
  obtain ⟨l2, b2, a2, m2, e2, d2, j2, f2, g2, k2⟩ := s2
  obtain ⟨l3, b3, a3, m3, e3, d3, j3, f3, g3, k3⟩ := s3
  have h12 := hdisj x1 x2 (by decide)
  have h13 := hdisj x1 x3 (by decide)
  have h23 := hdisj x2 x3 (by decide)
  rw [e1, e2] at h12
  rw [e1, e3] at h13
  rw [e2, e3] at h23
  obtain ⟨ea, eb, ec⟩ := check_S1 _ d1 _ d2 (ldisj_of h12 sub_left sub_left) _ d3
    (ldisj_of h13 sub_left sub_left) (ldisj_of h23 sub_left sub_left) (b1, a1) j1 (b2, a2) j2
    (b3, a3) j3 g1 g2 g3
  simp only at ea eb ec
  subst ea eb ec
  have hc := check_S2 _ f1 _ f2 (ldisj_of h12 sub_right sub_right) _ f3
    (ldisj_of h13 sub_right sub_right) (ldisj_of h23 sub_right sub_right)
  rw [k1, k2, k3] at hc
  obtain ⟨hm, n1, n2, n3⟩ := vals_mem φ
  exact good_of_not_bad (vals φ) hm n1 n2 n3 hc

/-- The fiber `Φ_{1,2}([3],[3])` has at most three elements. -/
theorem fiber12_card : (sG.fiber 1 2 T3 T3).card ≤ 3 := by
  calc (sG.fiber 1 2 T3 T3).card ≤ good.card := by
        refine Finset.card_le_card_of_injOn vals (fun φ hφ => ?_) (fun φ _ ψ _ h => vals_inj h)
        classical
        simp only [S3Refs.fiber, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hφ
        exact realized12_vals φ hφ
    _ = 3 := by decide

/-- The only `3`-subset of `[3]`. -/
theorem pset_eq {Y : Finset ℕ} (hY : IsPSet 3 3 Y) : Y = T3 :=
  Finset.eq_of_subset_of_card_le hY.1 (by rw [hY.2]; decide)

/-- The largest rank-`3` fiber of `[1,2]` has at most `3 = 3!/2` elements. -/
theorem maxFiber_le : sG.maxFiber 1 2 3 ≤ 3 := by
  unfold S3Refs.maxFiber
  apply Finset.sup_le
  rintro ⟨X, Y⟩ hXY
  rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hXY
  have hX : X = T3 := pset_eq ⟨hXY.1.1, hXY.1.2⟩
  have hY : Y = T3 := pset_eq ⟨hXY.2.1, hXY.2.2⟩
  subst hX hY
  exact fiber12_card

/-! ### The setting -/

local instance instDecIsSubgraph (F D : Digraph ℕ) : Decidable (F.IsSubgraph D) := by
  unfold Digraph.IsSubgraph; infer_instance

local instance instDecVDisjoint (F D : Digraph ℕ) : Decidable (VDisjoint F D) := by
  unfold VDisjoint; infer_instance

local instance instDecInternallyDisjoint (Q : List ℕ) (F : Digraph ℕ) :
    Decidable (InternallyDisjoint Q F) := by
  unfold InternallyDisjoint; infer_instance

/-- The paths from `s` to `t` among those listed by `dfs as k [] s`. -/
def candsOf (as : List (ℕ × ℕ)) (k s t : ℕ) : List (List ℕ) :=
  (dfs as k [] s).filter (fun Q => Q.getLast? == some t)

/-- Backtracking search for disjoint paths from the sources `srcs` to the targets `tgts` (in any
matching), avoiding the vertices `used`; used only to produce witnesses, which are then checked. -/
def findLink (cands : ℕ → ℕ → List (List ℕ)) : List ℕ → List ℕ → List ℕ → Option (List (List ℕ))
  | [], _, _ => some []
  | s :: rest, tgts, used => tgts.findSome? (fun t => (cands s t).findSome? (fun Q =>
      if Q.any (fun x => decide (x ∈ used)) then none
      else (findLink cands rest (tgts.erase t) (Q ++ used)).map (Q :: ·)))

/-- The linkage found by `findLink` (empty if none is found). -/
def linkOf (as : List (ℕ × ℕ)) (k : ℕ) (l1 l2 : List ℕ) : Finset (List ℕ) :=
  ((findLink (candsOf as k) l1 l2 []).getD []).toFinset

/-- The sublist of `l` formed by the elements of a subset `Z` of its entries. -/
theorem filter_mem {l : List ℕ} {Z : Finset ℕ} (hl : l.Nodup) (hZ : Z ⊆ l.toFinset) :
    (l.filter (fun x => decide (x ∈ Z))).toFinset = Z ∧ l.filter (fun x => decide (x ∈ Z)) ∈ l.sublists ∧
      (l.filter (fun x => decide (x ∈ Z))).length = Z.card := by
  have h1 : (l.filter (fun x => decide (x ∈ Z))).toFinset = Z := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.1 (hZ h), h⟩⟩
  refine ⟨h1, List.mem_sublists.2 List.filter_sublist, ?_⟩
  conv_rhs => rw [← h1]
  exact (List.toFinset_card_of_nodup (hl.filter _)).symm

/-- Well-linkedness from a check over all pairs of sublists of the interfaces. -/
theorem wellLinked_of (S : Digraph ℕ) (Al Bl : List ℕ) (W : List ℕ → List ℕ → Finset (List ℕ))
    (hA : Al.Nodup) (hB : Bl.Nodup)
    (h : ∀ l1 ∈ Al.sublists, ∀ l2 ∈ Bl.sublists, l1.length = l2.length →
      IsXYLinkage S l1.toFinset l2.toFinset (W l1 l2) ∧ (W l1 l2).card = l1.length) :
    WellLinkedTo S Al.toFinset Bl.toFinset := by
  intro X hX Y hY hXY
  obtain ⟨hX1, hX2, hX3⟩ := filter_mem hA hX
  obtain ⟨hY1, hY2, hY3⟩ := filter_mem hB hY
  have := h _ hX2 _ hY2 (by rw [hX3, hY3, hXY])
  rw [hX1, hY1] at this
  exact ⟨_, this.1, by rw [this.2, hX3]⟩

/-- All pairs `(x, y)` with `x` in `a` and `y` in `b`. -/
def pairsOf (a b : List ℕ) : List (ℕ × ℕ) := a.flatMap (fun x => b.map (fun y => (x, y)))

/-- Backtracking search for disjoint paths realizing the pairs of `M`; used only to produce
witnesses, which are then checked. -/
def findPaths (cands : ℕ → ℕ → List (List ℕ)) : List (ℕ × ℕ) → List ℕ → Option (List (List ℕ))
  | [], _ => some []
  | e :: rest, used => (cands e.1 e.2).findSome? (fun Q =>
      if Q.any (fun x => decide (x ∈ used)) then none
      else (findPaths cands rest (Q ++ used)).map (Q :: ·))

/-- The path assigned to the pair `e` by `findPaths` for the matching `l`. -/
def assignOf (as : List (ℕ × ℕ)) (k : ℕ) (l : List (ℕ × ℕ)) (e : ℕ × ℕ) : List ℕ :=
  (((l.zip ((findPaths (candsOf as k) l []).getD [])).find? (fun q => q.1 == e)).map Prod.snd).getD []

/-- One-shift routing from a check over all sublists of the list of pairs. -/
theorem oneShift_of (F : Digraph ℕ) (a b : List ℕ) (P : List (ℕ × ℕ) → ℕ × ℕ → List ℕ)
    (hord : IsOrderedPair F a b) (hlen : a.length = b.length)
    (h : ∀ l ∈ (pairsOf a b).sublists, IsPartialMatching a b l.toFinset →
      IsIncreasingMatching a b l.toFinset →
      (∀ e ∈ l.toFinset, IsIdentityPair a b e ∨ IsForwardShift a b e) →
      (∀ e ∈ l.toFinset, ∀ e' ∈ l.toFinset, IsForwardShift a b e → IsForwardShift a b e' → e = e') →
      (∀ e ∈ l.toFinset, IsPath F (P l e) ∧ StartsAt (P l e) e.1 ∧ EndsAt (P l e) e.2) ∧
      ∀ e ∈ l.toFinset, ∀ e' ∈ l.toFinset, e ≠ e' → Disjoint (P l e).toFinset (P l e').toFinset) :
    HasOneShiftRouting F a b := by
  refine ⟨hord, hlen, fun M hpm hinc hid hfw => ?_⟩
  set l := (pairsOf a b).filter (fun e => decide (e ∈ M)) with hl
  have hlM : l.toFinset = M := by
    ext e
    simp only [hl, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    simp only [pairsOf, List.mem_flatMap, List.mem_map]
    exact ⟨e.1, (hpm.1 e h).1, e.2, (hpm.1 e h).2, rfl⟩
  have hsub : l ∈ (pairsOf a b).sublists := List.mem_sublists.2 List.filter_sublist
  rw [← hlM] at hpm hinc hid hfw ⊢
  exact ⟨P l, h l hsub hpm hinc hid hfw⟩

theorem A1_eq : PW.A 1 = [0, 1, 2].toFinset := by decide
theorem B1_eq : PW.B 1 = [3, 4, 5].toFinset := by decide
theorem A2_eq : PW.A 2 = [10, 11, 12].toFinset := by decide
theorem B2_eq : PW.B 2 = [13, 14, 15].toFinset := by decide

/-- `A(S₁)` is well-linked to `B(S₁)` in `S₁`. -/
theorem wl_S1 : WellLinkedTo (PW.S 1) (PW.A 1) (PW.B 1) := by
  rw [A1_eq, B1_eq]
  exact wellLinked_of _ [0, 1, 2] [3, 4, 5] (linkOf A1L 5) (by decide) (by decide) (by decide +kernel)

/-- `A(S₂)` is well-linked to `B(S₂)` in `S₂`. -/
theorem wl_S2 : WellLinkedTo (PW.S 2) (PW.A 2) (PW.B 2) := by
  rw [A2_eq, B2_eq]
  exact wellLinked_of _ [10, 11, 12] [13, 14, 15] (linkOf A2L 6) (by decide) (by decide)
    (by decide +kernel)

/-- The orders `0 < 1 < 2` and `3 < 5 < 4` witness one-shift routing in `S₁`. -/
theorem osr_S1 : HasOneShiftRouting (sG.P.S 1) (sG.ordA 1) (sG.ordB 1) :=
  oneShift_of _ [0, 1, 2] [3, 5, 4] (assignOf A1L 5) (by decide +kernel) rfl (by decide +kernel)

/-- The orders `10 < 11 < 12` and `13 < 15 < 14` witness one-shift routing in `S₂`. -/
theorem osr_S2 : HasOneShiftRouting (sG.P.S 2) (sG.ordA 2) (sG.ordB 2) :=
  oneShift_of _ [10, 11, 12] [13, 15, 14] (assignOf A2L 6) (by decide +kernel) rfl (by decide +kernel)

/-- `(𝓢, 𝓟)` is a path of well-linked sets of width `3` with clusters `S₁, S₂`. -/
theorem wlpath : IsWLPath DD PW 3 1 2 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    interval_cases i <;> decide +kernel
  · intro i j h1 h2 h3 h4 hij
    interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | decide +kernel
  · intro i h1 h2
    interval_cases i
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, wl_S1⟩
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, wl_S2⟩
  · intro i j h1 h2 h3 h4 hij
    interval_cases i
    interval_cases j
    exact absurd rfl hij
  · intro i h1 h2
    interval_cases i
    refine ⟨by decide +kernel, by decide +kernel, fun Q hQ => ⟨?_, ?_, fun k hk1 hk2 hk3 hk4 => by omega⟩⟩
    · revert Q; decide +kernel
    · revert Q; decide +kernel

/-- `refPathFrom` returns the unique path of the linkage that starts at `x`. -/
theorem refPathFrom_eq' {R : Finset (List ℕ)} {x : ℕ} {Q : List ℕ} (hQ : Q ∈ R) (hx : StartsAt Q x)
    (huniq : ∀ Q' ∈ R, StartsAt Q' x → Q' = Q) : refPathFrom R x = Q := by
  unfold refPathFrom
  have h : ∃ Q ∈ R, StartsAt Q x := ⟨Q, hQ, hx⟩
  rw [dite_eq_left h]
  exact huniq _ (Classical.choose_spec h).1 (Classical.choose_spec h).2

/-- One step of the concatenation of `def:s3-temporal`(i) from a path of `𝓛₁`. -/
theorem refUpTo_eq {Q Q2 : List ℕ} {x y : ℕ} (hx : Q.getLast? = some x)
    (hP : refPathFrom (sG.P.P 1) x = [x, y]) (hL : refPathFrom (sG.L 2) y = Q2) :
    refUpTo sG.P sG.L 1 Q (sG.m - 1) = concat (concat Q [x, y]) Q2 := by
  show refStep sG.P sG.L (1 + 0) Q = _
  rw [refStep, hx]
  simp only [Nat.add_zero, hP, List.getLast?_cons_cons, List.getLast?_singleton]
  rw [show (1 : ℕ) + 1 = 2 from rfl, hL]

/-- The references of the setting: `R¹, R², R³`. -/
theorem refs_eq : references sG.P sG.L 1 sG.m = {refL 1, refL 2, refL 3} := by
  have r1 : refUpTo sG.P sG.L 1 [0, 3] (sG.m - 1) = refL 1 :=
    (refUpTo_eq (x := 3) (y := 10) rfl (refPathFrom_eq' (by decide) rfl (by decide))
      (refPathFrom_eq' (Q := [10, 16, 13]) (by decide) rfl (by decide))).trans rfl
  have r2 : refUpTo sG.P sG.L 1 [1, 5] (sG.m - 1) = refL 2 :=
    (refUpTo_eq (x := 5) (y := 11) rfl (refPathFrom_eq' (by decide) rfl (by decide))
      (refPathFrom_eq' (Q := [11, 15]) (by decide) rfl (by decide))).trans rfl
  have r3 : refUpTo sG.P sG.L 1 [2, 4] (sG.m - 1) = refL 3 :=
    (refUpTo_eq (x := 4) (y := 12) rfl (refPathFrom_eq' (by decide) rfl (by decide))
      (refPathFrom_eq' (Q := [12, 14]) (by decide) rfl (by decide))).trans rfl
  have hL1 : sG.L 1 = {[0, 3], [1, 5], [2, 4]} := rfl
  unfold references
  rw [hL1, Finset.image_insert, Finset.image_insert, Finset.image_singleton, r1, r2, r3]

/-- The labelling `λ ↦ R^λ` is a bijection from `[3]` onto the references. -/
theorem refs_bij : Set.BijOn sG.ref (Finset.Icc 1 sG.N : Set ℕ)
    (references sG.P sG.L 1 sG.m : Set (List ℕ)) := by
  rw [refs_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : 1 ≤ x ∧ x ≤ 3 := Finset.mem_Icc.1 hx
    obtain ⟨h1, h2⟩ := hx'
    interval_cases x <;> simp [sG]
  · intro x hx y hy hxy
    have hx' : 1 ≤ x ∧ x ≤ 3 := Finset.mem_Icc.1 hx
    have hy' : 1 ≤ y ∧ y ≤ 3 := Finset.mem_Icc.1 hy
    obtain ⟨h1, h2⟩ := hx'
    obtain ⟨h3, h4⟩ := hy'
    interval_cases x <;> interval_cases y <;> simp_all [sG, refL]
  · intro R hR
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl
    · exact ⟨1, by simp [sG], rfl⟩
    · exact ⟨2, by simp [sG], rfl⟩
    · exact ⟨3, by simp [sG], rfl⟩

/-- The instance is a setting of `def:s3-oneshift-refs`. -/
theorem sG_isSetting : sG.IsSetting := by
  refine ⟨by decide, wlpath, ?_, refs_bij⟩
  intro i hi
  have hi' : 1 ≤ i ∧ i ≤ 2 := Finset.mem_Icc.1 hi
  obtain ⟨h1, h2⟩ := hi'
  interval_cases i
  · exact ⟨by decide +kernel, by decide +kernel, osr_S1, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, osr_S2, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-! ### Words in `[2,2]` and the fiber of `[1,1]` -/

/-- The transposition `(1 2)` of `[3]`. -/
def e12 : Equiv.Perm ↥T3 := Equiv.swap x1 x2

/-- The transposition `(1 3)` of `[3]`. -/
def e13 : Equiv.Perm ↥T3 := Equiv.swap x1 x3

/-- Paths of `S₂` realizing `(1 2)` in `[2,2]`: `10 → 15`, `11 → 13`, `12 → 14`. -/
def q12 : ℕ → List ℕ
  | 1 => [10, 15]
  | 2 => [11, 13]
  | 3 => [12, 14]
  | _ => []

/-- Paths of `S₂` realizing `(1 3)` in `[2,2]`: `10 → 16 → 14`, `11 → 15`, `12 → 13`. -/
def q13 : ℕ → List ℕ
  | 1 => [10, 16, 14]
  | 2 => [11, 15]
  | 3 => [12, 13]
  | _ => []

theorem real_e12 : sG.IsRealized 2 2 e12 := ⟨fun x => q12 x, by decide +kernel⟩

theorem real_e13 : sG.IsRealized 2 2 e13 := ⟨fun x => q13 x, by decide +kernel⟩

/-- The identity of `[3]` is realized in `[1,1]`, by the segments of the references in `S₁`. -/
theorem real_id11 : sG.IsRealized 1 1 (Equiv.refl ↥T3) := ⟨fun x => sG.seg x 1, by decide +kernel⟩

theorem pset3 : IsPSet sG.N 3 T3 := ⟨subset_rfl, by decide⟩

theorem word_snoc {f : Equiv.Perm ↥T3} {l : ℕ} (hf : sG.IsWord 3 2 2 T3 T3 f l) {e : Equiv.Perm ↥T3}
    (he : sG.IsRealized 2 2 e) : sG.IsWord 3 2 2 T3 T3 (f.trans e) (l + 1) :=
  S3Refs.IsWord.snoc f l e hf pset3 (Or.inl he)

theorem perm6 : ∀ t ∈ T3 ×ˢ T3 ×ˢ T3, t.1 ≠ t.2.1 → t.1 ≠ t.2.2 → t.2.1 ≠ t.2.2 →
    t = (1, 2, 3) ∨ t = (2, 1, 3) ∨ t = (3, 2, 1) ∨ t = (2, 3, 1) ∨ t = (3, 1, 2) ∨ t = (1, 3, 2) := by
  decide

/-- Every permutation of `[3]` is a word of length at most `3` in `[2,2]`. -/
theorem words_le (γ : Equiv.Perm ↥T3) : sG.IsWordLE 3 2 2 γ 3 := by
  have W0 : sG.IsWord 3 2 2 T3 T3 (Equiv.refl ↥T3) 0 := S3Refs.IsWord.nil T3 pset3
  have W1 := word_snoc W0 real_e12
  have W2 := word_snoc W0 real_e13
  have W3 := word_snoc W1 real_e13
  have W4 := word_snoc W2 real_e12
  have W5 := word_snoc W3 real_e12
  obtain ⟨hm, n1, n2, n3⟩ := vals_mem γ
  rcases perm6 _ hm n1 n2 n3 with h | h | h | h | h | h
  · rw [vals_inj (h.trans (by decide +kernel : vals (Equiv.refl ↥T3) = (1, 2, 3)).symm)]
    exact ⟨0, by norm_num, W0⟩
  · rw [vals_inj (h.trans (by decide +kernel : vals ((Equiv.refl ↥T3).trans e12) = (2, 1, 3)).symm)]
    exact ⟨1, by norm_num, W1⟩
  · rw [vals_inj (h.trans (by decide +kernel : vals ((Equiv.refl ↥T3).trans e13) = (3, 2, 1)).symm)]
    exact ⟨1, by norm_num, W2⟩
  · rw [vals_inj (h.trans (by decide +kernel :
      vals (((Equiv.refl ↥T3).trans e12).trans e13) = (2, 3, 1)).symm)]
    exact ⟨2, by norm_num, W3⟩
  · rw [vals_inj (h.trans (by decide +kernel :
      vals (((Equiv.refl ↥T3).trans e13).trans e12) = (3, 1, 2)).symm)]
    exact ⟨2, by norm_num, W4⟩
  · rw [vals_inj (h.trans (by decide +kernel :
      vals ((((Equiv.refl ↥T3).trans e12).trans e13).trans e12) = (1, 3, 2)).symm)]
    exact ⟨3, le_refl _, W5⟩

/-- The fiber `Φ_{1,1}([3],[3])` is not empty. -/
theorem fiber11_pos : 1 ≤ (sG.fiber 1 1 T3 T3).card := by
  classical
  refine Finset.card_pos.2 ⟨Equiv.refl _, ?_⟩
  simp only [S3Refs.fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact real_id11

end S3GrowthAux

open S3GrowthAux

/-- `lem_s3_growth`: all hypotheses, for the setting `S3GrowthAux.sG` (width `N = 3`, clusters `S₁, S₂`),
`p = 3`, `g = h = 1`, `h' = 2`, `L = 3`, `a = 1` and `X = {1,2,3}`. The largest rank-`3` fiber of `[1,2]`
has at most `3 = 3!/2` elements (`S3GrowthAux.maxFiber_le`); the lemma then says that it has at least
`a(1 + 1/(2L)) = 7/6` elements, that is, at least two. -/
theorem lem_s3_growth_hyps :
    ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
      ∃ p, 1 ≤ p ∧ p ≤ s.N ∧ ∃ g h h', 1 ≤ g ∧ g ≤ h ∧ h < h' ∧ h' ≤ s.m ∧
      ∃ L : ℕ, 1 ≤ L ∧
      (∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y, s.IsWordLE p (h + 1) h' γ L) ∧
      ∃ a : ℝ, 1 ≤ a ∧
      (∃ X : Finset ℕ, IsPSet s.N p X ∧ ∀ Y : Finset ℕ, IsPSet s.N p Y →
        a ≤ ((s.fiber g h X Y).card : ℝ)) ∧
      (s.maxFiber g h' p : ℝ) ≤ (p.factorial : ℝ) / 2 := by
  refine ⟨ℕ, inferInstance, inferInstance, sG, sG_isSetting, 3, by norm_num, le_refl _, 1, 1, 2,
    le_refl _, le_refl _, by norm_num, le_refl _, 3, by norm_num, ?_, 1, le_refl _, ?_, ?_⟩
  · intro Y hY γ
    obtain rfl := pset_eq hY
    exact words_le γ
  · refine ⟨T3, pset3, fun Y hY => ?_⟩
    obtain rfl := pset_eq hY
    exact_mod_cast fiber11_pos
  · have h1 : (sG.maxFiber 1 2 3 : ℝ) ≤ 3 := by exact_mod_cast maxFiber_le
    have h2 : ((Nat.factorial 3 : ℕ) : ℝ) / 2 = 3 := by norm_num [Nat.factorial]
    rw [h2]
    exact h1

/-- The witness `lem_s3_growth_hyps` instantiates `Paper.Statements.lem_s3_growth`. -/
example (H : Paper.Statements.lem_s3_growth) : True := by
  obtain ⟨V, i1, i2, s, hs, p, hp1, hpN, g, h, h', hg, hgh, hhh', hh'm, L, hL, hw, a, ha, hX, hb⟩ :=
    lem_s3_growth_hyps
  have := @H V i1 i2 s hs p hp1 hpN g h h' hg hgh hhh' hh'm L hL hw a ha hX hb
  trivial

end Paper.Checks
