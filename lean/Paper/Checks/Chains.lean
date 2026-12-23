import Paper.Statements.Chains
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Checks for Section 5 (`sec:chains`, windowed webs and chains)

Non-vacuity witnesses for the statements of `Paper.Statements.Chains`, and evaluations of the
definitions of `Paper.Defs.Chains` on small instances and on the figures of the section.

For a statement `Paper.Statements.X` of the form `∀ args, H₁ → ⋯ → Hₙ → C`, the theorem
`Paper.Checks.X_hyps` (dots replaced by `_`) proves `∃ args, H₁ ∧ ⋯ ∧ Hₙ` for an explicit instance
on the vertex type `ℕ × ℕ`. All finite facts are checked by `decide +kernel` (evaluation in the
kernel).

The instances are "grid webs" (`ChainsAux.gridWeb`): the vertex `(i, j)` is the point of the line
`i` in the column `j`; the window `k` has `m` columns, and its `r`-th crosser runs down the column
`(k - 1) m + r` through the lines of a prescribed list `o k`, in this order. The digraph is the
union of the lines and the crossers.

* `ChainsAux.WS` (`w₀ = 2`, six windows, four lines `0, 1, 2, 3`, two parallel crossers per window,
  crossing orders `[0,1]`, `[0,1,2,3]`, `[2,3,0,1]`, `[0,1,2,3]`, `[2,3,0,1]`, `[0,1]`), with the
  sequence `sS 0, …, sS 5` and the sets `US 1, …, US 5` (alternately `{0,1}` and `{2,3}`) of the
  construction before `lem:seqpath`; it is used with `L = 3` and `L = 5`.
* `ChainsAux.WB` (`w₀ = 1`, nineteen lines, six windows, one crosser per window through all lines):
  the hypotheses of `lem:levels` force at least `2w₀L² + 1 = 19` lines (from `s ≤ M|𝒴|` and
  `s² > 2w₀L²y'M² ≥ 2w₀L²|𝒴|M²`).
* `ChainsAux.WT` and `ChainsAux.WL`: two windows with two parallel crossers each, carrying the
  chains of `fig:transition` and `fig:levels` (`w₀ = 2`).
* `figWindowed.W` (the web of `fig:windowed`, from `Paper.Defs.Chains`), for `lem:prune` with
  `w₀ = 2`.

Statements without hypotheses: `sec_chains.shared_remark` (an existence statement) and
`fig_windowed` (a closed statement about the figure).

`lem_levels.step_chain_ineq` takes `y' ≥ 1` (the consequence of `s² > 2w₀L²y'M²` that the display
uses) instead of `s² > 2w₀L²y'M²` itself, with which its hypotheses and a level colouring could not
hold together; its hypotheses are witnessed by `lem_levels_step_chain_ineq_hyps`.

Each witness is checked against its statement by an `example` at the end of the file, which applies
the statement to the instance. -/

namespace Paper.Checks

open Paper.Defs Paper.Defs.WindowedWeb

/-! ### Decidability of the notions, for evaluation in the kernel -/

local instance ChainsAux.instDecIsWalk {V : Type} [DecidableEq V] (D : Digraph V) (Q : List V) :
    Decidable (IsWalk D Q) := by
  unfold IsWalk; infer_instance

local instance ChainsAux.instDecIsPath {V : Type} [DecidableEq V] (D : Digraph V) (Q : List V) :
    Decidable (IsPath D Q) := by
  unfold IsPath; infer_instance

theorem ChainsAux.isLinkage_iff' {V : Type} [DecidableEq V] (D : Digraph V) (R : Finset (List V)) :
    IsLinkage D R ↔ (∀ Q ∈ R, IsPath D Q) ∧
      ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset := Iff.rfl

local instance ChainsAux.instDecStartsAt {V : Type} [DecidableEq V] (Q : List V) (x : V) :
    Decidable (StartsAt Q x) := by
  unfold StartsAt; infer_instance

local instance ChainsAux.instDecEndsAt {V : Type} [DecidableEq V] (Q : List V) (x : V) :
    Decidable (EndsAt Q x) := by
  unfold EndsAt; infer_instance

local instance ChainsAux.instDecIsLinkage {V : Type} [DecidableEq V] (D : Digraph V)
    (R : Finset (List V)) : Decidable (IsLinkage D R) :=
  decidable_of_iff _ (ChainsAux.isLinkage_iff' D R).symm

local instance ChainsAux.instDecIsXYLinkage {V : Type} [DecidableEq V] (D : Digraph V)
    (X Y : Finset V) (R : Finset (List V)) : Decidable (IsXYLinkage D X Y R) := by
  unfold IsXYLinkage IsXYPath StartsAt EndsAt; infer_instance

local instance ChainsAux.instDecIsWindowedWeb {V : Type} [DecidableEq V] (D : Digraph V)
    (W : WindowedWeb V) : Decidable (IsWindowedWeb D W) := by
  unfold IsWindowedWeb; infer_instance

local instance ChainsAux.instDecIsChain {V : Type} [DecidableEq V] (W : WindowedWeb V) (w₀ : ℕ)
    (c : WebChain V) : Decidable (W.IsChain w₀ c) := by
  unfold WindowedWeb.IsChain; infer_instance

local instance ChainsAux.instDecIsState {V : Type} [DecidableEq V] (W : WindowedWeb V) (w₀ : ℕ)
    (s : WebState V) : Decidable (W.IsState w₀ s) := by
  unfold WindowedWeb.IsState; infer_instance

local instance ChainsAux.instDecIsSequence {V : Type} [DecidableEq V] (W : WindowedWeb V) (w₀ : ℕ)
    (l : List (WebState V)) : Decidable (W.IsSequence w₀ l) := by
  unfold WindowedWeb.IsSequence; infer_instance

local instance ChainsAux.instDecIsSeqConstruction {V : Type} [DecidableEq V] (W : WindowedWeb V)
    (w₀ L : ℕ) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) :
    Decidable (W.IsSeqConstruction w₀ L s U) := by
  unfold WindowedWeb.IsSeqConstruction; infer_instance

local instance ChainsAux.instDecIsLevelColouring {V : Type} [DecidableEq V] (w₀ L : ℕ)
    (C : Finset (WebChain V)) (lam : WebState V → ℕ) : Decidable (IsLevelColouring w₀ L C lam) := by
  unfold IsLevelColouring; infer_instance

namespace ChainsAux

/-! ### Grid webs -/

/-- The column of the `r`-th crosser of the window `k`, when every window has `m` crossers. -/
def col (m k r : ℕ) : ℕ := (k - 1) * m + r

/-- The line `i` of a grid web: its points in the columns of the windows `k ∈ [1, K]` whose crossers
cross it (`i ∈ o k`), from left to right. -/
def gLine (K m : ℕ) (o : ℕ → List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 K).flatMap
    (fun k => if i ∈ o k then (List.range m).map (fun r => (i, col m k r)) else [])

/-- The `r`-th crosser of the window `k` of a grid web: down the column `col m k r`, through the
lines `o k` in this order. -/
def gCrosser (m : ℕ) (o : ℕ → List ℕ) (k r : ℕ) : List (ℕ × ℕ) :=
  (o k).map (fun i => (i, col m k r))

/-- A grid web with `K` windows, `m` crossers per window, crossing orders `o` and lines `ls`. The
window `I_k` consists of the vertices of the union of the lines and the crossers in the columns of
`k`. -/
def gridWeb (K m : ℕ) (o : ℕ → List ℕ) (ls : List ℕ) : WindowedWeb (ℕ × ℕ) :=
  let A : Finset (List (ℕ × ℕ)) := (ls.map (gLine K m o)).toFinset
  let Q : ℕ → Finset (List (ℕ × ℕ)) := fun k => ((List.range m).map (gCrosser m o k)).toFinset
  { A := A, K := K, Q := Q,
    I := fun k => (linkGraph (A ∪ (Finset.Icc 1 K).biUnion Q)).verts.filter
      (fun v => (k - 1) * m ≤ v.2 ∧ v.2 < k * m) }

/-! ### The instance for sequences and `lem:seqpath` (`w₀ = 2`) -/

/-- Crossing orders of `WS`. -/
def oS : ℕ → List ℕ
  | 1 => [0, 1] | 2 => [0, 1, 2, 3] | 3 => [2, 3, 0, 1] | 4 => [0, 1, 2, 3] | 5 => [2, 3, 0, 1]
  | 6 => [0, 1] | _ => []

/-- The web `WS`: six windows, two crossers per window, lines `0, 1, 2, 3`. -/
def WS : WindowedWeb (ℕ × ℕ) := gridWeb 6 2 oS [0, 1, 2, 3]

/-- The digraph of `WS`: the union of its lines and crossers. -/
def DS : Digraph (ℕ × ℕ) := WS.unionGraph

/-- The lines of `WS`. -/
def lS (i : ℕ) : List (ℕ × ℕ) := gLine 6 2 oS i

/-- The crossers of `WS`. -/
def qS (k r : ℕ) : List (ℕ × ℕ) := gCrosser 2 oS k r

/-- The sequence `(c_i, x_i)`, `0 ≤ i ≤ 5`, of `WS` (for `L = 3`, its first four states). -/
def sS : ℕ → WebState (ℕ × ℕ)
  | 0 => ⟨⟨1, qS 1 0, {lS 0, lS 1}⟩, 0⟩
  | 1 => ⟨⟨2, qS 2 0, {lS 0, lS 1, lS 2, lS 3}⟩, 2⟩
  | 2 => ⟨⟨3, qS 3 0, {lS 0, lS 1, lS 2, lS 3}⟩, 2⟩
  | 3 => ⟨⟨4, qS 4 0, {lS 0, lS 1, lS 2, lS 3}⟩, 2⟩
  | 4 => ⟨⟨5, qS 5 0, {lS 0, lS 1, lS 2, lS 3}⟩, 2⟩
  | _ => ⟨⟨6, qS 6 0, {lS 0, lS 1}⟩, 2⟩

/-- The sets `U_1, …, U_5` (alternately the lines `{0, 1}` and `{2, 3}`). -/
def US : ℕ → Finset (List (ℕ × ℕ))
  | 1 => {lS 0, lS 1} | 2 => {lS 2, lS 3} | 3 => {lS 0, lS 1} | 4 => {lS 2, lS 3}
  | 5 => {lS 0, lS 1} | _ => ∅

theorem webS : IsWindowedWeb DS WS := by decide +kernel

theorem seqS3 : WS.IsSeqConstruction 2 3 sS US := by decide +kernel

theorem seqS5 : WS.IsSeqConstruction 2 5 sS US := by decide +kernel


/-! ### Further instances -/

/-- `fig:windowed` is a windowed web (the first assertion of `fig_windowed`, needed here as the
instance of the witnesses for `lem:prune`). -/
theorem figWeb : IsWindowedWeb figWindowed.D figWindowed.W := by decide +kernel

/-- Chains of `WS` for the counting steps of `lem:levels`: two chains of the window `2` with
disjoint sets, and one chain of the window `3`. -/
def cA : WebChain (ℕ × ℕ) := ⟨2, qS 2 0, {lS 0, lS 1}⟩

/-- See `cA`. -/
def cB : WebChain (ℕ × ℕ) := ⟨2, qS 2 0, {lS 2, lS 3}⟩

/-- See `cA`. -/
def cC : WebChain (ℕ × ℕ) := ⟨3, qS 3 0, {lS 0, lS 1, lS 2, lS 3}⟩

/-- The set `{cA, cB, cC}` of chains. -/
def CL : Finset (WebChain (ℕ × ℕ)) := {cA, cB, cC}

/-- A level colouring of the states of `CL` for `L = 3`: the window minus one. -/
def lamK (st : WebState (ℕ × ℕ)) : ℕ := st.c.k - 1

/-- `IsLevelsInput` from its parts, with the cardinality of `𝒴` computed separately. -/
theorem isLevelsInput_of {V : Type} [DecidableEq V] (W : WindowedWeb V) (w₀ : ℕ)
    (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ) (n : ℕ)
    (h₁ : ∀ c ∈ C, W.IsChain w₀ c) (h₂ : Ycal ⊆ W.A) (h₃ : Ycal.card = n) (h₃' : (n : ℝ) ≤ y')
    (h₄ : ∀ c ∈ C, c.Y ⊆ Ycal) (h₅ : ∀ c ∈ C, ∀ c' ∈ C, c.k = c'.k → ∀ a ∈ c.Y, a ∈ c'.Y → c = c') :
    W.IsLevelsInput w₀ C Ycal y' :=
  ⟨h₁, h₂, h₃ ▸ h₃', h₄, h₅⟩

/-- For `w₀ = 1` the chain condition holds as soon as `q ∈ 𝒬_k` (the crosser `q` itself sees the
pair). -/
theorem isChain_one {V : Type} [DecidableEq V] (W : WindowedWeb V) (c : WebChain V)
    (hk : c.k ∈ W.windows) (hq : c.q ∈ W.Q c.k) (hY : c.Y ⊆ W.A) (hm : ∀ a ∈ c.Y, Meets c.q a) :
    W.IsChain 1 c :=
  ⟨hk, hq, hY, hm, fun _ _ _ _ hs => Finset.card_pos.2 ⟨c.q, Finset.mem_filter.2 ⟨hq, hs⟩⟩⟩

theorem levelsInput_CL : WS.IsLevelsInput 2 CL WS.A 4 :=
  isLevelsInput_of _ _ _ _ _ 4 (by decide +kernel) subset_rfl (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem colouring_CL : IsLevelColouring 2 3 CL lamK := by decide +kernel

/-- The web `WB` of `lem:levels`: nineteen lines `0, …, 18`, six windows, one crosser per window
that crosses all lines in the order `0, …, 18`. -/
def WB : WindowedWeb (ℕ × ℕ) := gridWeb 6 1 (fun _ => List.range 19) (List.range 19)

/-- The chain of the window `k` of `WB`, whose set is the set of all lines. -/
def cWB (k : ℕ) : WebChain (ℕ × ℕ) := ⟨k, gCrosser 1 (fun _ => List.range 19) k 0, WB.A⟩

/-- The six chains of `WB`. -/
def CB : Finset (WebChain (ℕ × ℕ)) := (Finset.Icc 1 6).image cWB

theorem webB : IsWindowedWeb WB.unionGraph WB := by decide +kernel

theorem levelsInput_CB : WB.IsLevelsInput 1 CB WB.A 19 := by
  refine isLevelsInput_of _ _ _ _ _ 19 ?_ subset_rfl (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro c hc
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
  exact isChain_one _ _ (by simpa [cWB, WB, gridWeb, windows] using hk)
    (by revert k; decide +kernel) subset_rfl (by revert k; decide +kernel)

theorem card_CB : CB.card = 6 := by decide +kernel

theorem sum_CB : chainSizeSum CB = 114 := by decide +kernel

/-- A web with one line and six windows, each with one crosser. -/
def W1 : WindowedWeb (ℕ × ℕ) := gridWeb 6 1 (fun _ => [0]) [0]

/-- The six chains `(k, q_k, {line})` of `W1`. -/
def C1 : Finset (WebChain (ℕ × ℕ)) :=
  (Finset.Icc 1 6).image (fun k => ⟨k, gCrosser 1 (fun _ => [0]) k 0, W1.A⟩)

/-- A level colouring of the states of `C1` for `L = 3`: `λ(c, x) = x + 1`. -/
def lamX (st : WebState (ℕ × ℕ)) : ℕ := st.x + 1

theorem web1 : IsWindowedWeb W1.unionGraph W1 := by decide +kernel

theorem levelsInput_C1 : W1.IsLevelsInput 1 C1 W1.A 1 :=
  isLevelsInput_of _ _ _ _ _ 1 (by decide +kernel) subset_rfl (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

theorem colouring_C1 : IsLevelColouring 1 3 C1 lamX := by decide +kernel

/-! ### The instances of `fig:transition` and `fig:levels` (`w₀ = 2`) -/

/-- Crossing orders for `fig:transition`: `a₁, …, a₅` in the window `1`, `a₃, a₄, a₆, a₇, a₈` in the
window `2`. -/
def oT : ℕ → List ℕ
  | 1 => [1, 2, 3, 4, 5] | 2 => [3, 4, 6, 7, 8] | _ => []

/-- The web of the instance of `fig:transition`: two windows with two parallel crossers each. -/
def WT : WindowedWeb (ℕ × ℕ) := gridWeb 2 2 oT [1, 2, 3, 4, 5, 6, 7, 8]

/-- The lines `a₁, …, a₈` of `WT`. -/
def aT (i : ℕ) : List (ℕ × ℕ) := gLine 2 2 oT i

/-- The chain `c` of `fig:transition`. -/
def cT : WebChain (ℕ × ℕ) := ⟨1, gCrosser 2 oT 1 0, {aT 1, aT 2, aT 3, aT 4, aT 5}⟩

/-- The chain `c'` of `fig:transition`. -/
def cT' : WebChain (ℕ × ℕ) := ⟨2, gCrosser 2 oT 2 0, {aT 3, aT 4, aT 6, aT 7, aT 8}⟩

theorem webT : IsWindowedWeb WT.unionGraph WT := by decide +kernel

/-- Crossing orders for `fig:levels`: `a₁, …, a₆` in the window `1`, `a₇, a₈, a₃, a₅, a₄, a₉` in the
window `2`. -/
def oL : ℕ → List ℕ
  | 1 => [1, 2, 3, 4, 5, 6] | 2 => [7, 8, 3, 5, 4, 9] | _ => []

/-- The web of the instance of `fig:levels`. -/
def WL : WindowedWeb (ℕ × ℕ) := gridWeb 2 2 oL [1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The lines `a₁, …, a₉` of `WL`. -/
def aL (i : ℕ) : List (ℕ × ℕ) := gLine 2 2 oL i

/-- The chain `c` of `fig:levels`. -/
def cL : WebChain (ℕ × ℕ) := ⟨1, gCrosser 2 oL 1 0, {aL 1, aL 2, aL 3, aL 4, aL 5, aL 6}⟩

/-- The chain `c'` of `fig:levels`. -/
def cL' : WebChain (ℕ × ℕ) := ⟨2, gCrosser 2 oL 2 0, {aL 7, aL 8, aL 3, aL 5, aL 4, aL 9}⟩

/-- The levels drawn in `fig:levels`, as a function on states: `λ(c, x)` is the level of the line at
position `x + 1` of `c`. -/
def lamL (st : WebState (ℕ × ℕ)) : ℕ :=
  if st.c.k = 1 then [1, 1, 2, 2, 2, 3].getD st.x 0 else [3, 1, 2, 2, 2, 3].getD st.x 0

theorem webL : IsWindowedWeb WL.unionGraph WL := by decide +kernel

/-- A vertex set is a separator between itself and any set (used for
`lem_seqpath.step_wl_separator`). -/
theorem isSeparator_self {V : Type} [DecidableEq V] (D : Digraph V) (X Y : Finset V) :
    IsSeparator D X Y X := by
  rintro Q hQ ⟨⟨x, hx, hs⟩, -⟩
  have hmem : x ∈ Q := List.mem_of_mem_head? hs
  have hv := hQ.1.2.1 x hmem
  simp only [Digraph.deleteVerts, Digraph.induce, Finset.mem_inter, Finset.mem_sdiff] at hv
  exact hv.2.2 hx

end ChainsAux

open ChainsAux

/-! ### The construction before `lem:seqpath`, and `lem:seqpath` -/

/-- Hypotheses of `sec_chains_clusters.windows_increase`: a sequence `[s 0, …, s L]` and indices
`i < j ≤ L`. -/
theorem sec_chains_clusters_windows_increase_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ s : ℕ → WebState (ℕ × ℕ), W.IsSequence w₀ ((List.range (L + 1)).map s) ∧
        ∃ i j, i < j ∧ j ≤ L :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, seqS3.1, 0, 3, by norm_num, le_refl _⟩

/-- Hypotheses of `sec_chains_clusters.choose_U`: a sequence `[s 0, …, s L]`. -/
theorem sec_chains_clusters_choose_U_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ s : ℕ → WebState (ℕ × ℕ), W.IsSequence w₀ ((List.range (L + 1)).map s) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, seqS3.1⟩

/-- Hypotheses of `sec_chains_clusters.U_disjoint_ordered`. -/
theorem sec_chains_clusters_U_disjoint_ordered_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i, i ∈ Finset.Icc 1 (L - 1) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide⟩

/-- Hypotheses of `sec_chains_clusters.pieces_nonempty`. -/
theorem sec_chains_clusters_pieces_nonempty_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ a, a ∈ U i ∪ U (i + 1) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, lS 2, by decide +kernel⟩

/-- Hypotheses of `sec_chains_clusters.gap_wd`. -/
theorem sec_chains_clusters_gap_wd_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 2), ∃ b, b ∈ U (i + 1) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, lS 2, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath` (and of `lem_seqpath.step_in_union` and `lem_seqpath.step_is_path`,
`lem_seqpath.step_outer_interfaces`, which have the same hypotheses): a sequence with a choice of
the sets `U_i`. -/
theorem lem_seqpath_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3⟩

/-- Hypotheses of `lem_seqpath.step_in_union` (those of `lem_seqpath`). -/
theorem lem_seqpath_step_in_union_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U :=
  lem_seqpath_hyps

/-- Hypotheses of `lem_seqpath.step_is_path` (those of `lem_seqpath`). -/
theorem lem_seqpath_step_is_path_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U :=
  lem_seqpath_hyps

/-- Hypotheses of `lem_seqpath.step_outer_interfaces` (those of `lem_seqpath`). -/
theorem lem_seqpath_step_outer_interfaces_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U :=
  lem_seqpath_hyps

/-- Hypotheses of `lem_seqpath.step_window`. -/
theorem lem_seqpath_step_window_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i, i ∈ Finset.Icc 1 (L - 1) :=
  sec_chains_clusters_U_disjoint_ordered_hyps

/-- Hypotheses of `lem_seqpath.step_interfaces`. -/
theorem lem_seqpath_step_interfaces_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i, i ∈ Finset.Icc 1 (L - 1) :=
  sec_chains_clusters_U_disjoint_ordered_hyps

/-- Hypotheses of `lem_seqpath.step_wl`. -/
theorem lem_seqpath_step_wl_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i, i ∈ Finset.Icc 1 (L - 1) :=
  sec_chains_clusters_U_disjoint_ordered_hyps

/-- Hypotheses of `lem_seqpath.step_clusters_disjoint`: two distinct clusters `S_1`, `S_2`. -/
theorem lem_seqpath_step_clusters_disjoint_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ j ∈ Finset.Icc 1 (L - 1), i ≠ j :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, 2, by decide, by decide⟩

/-- Hypotheses of `lem_seqpath.step_wl_avoid_a`: `A' = A(S_1)` (two vertices) and a set `X` of one
vertex (the first vertex of the piece `a[k_1]` of the line `1 ∈ U_1`). -/
theorem lem_seqpath_step_wl_avoid_a_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ A' ⊆ W.clusterA s U i, ∃ X : Finset (ℕ × ℕ),
          X.card < A'.card :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterA sS US 1,
    subset_rfl, {(1, 2)}, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_avoid_b`: `B' = B(S_1)` and `X` of one vertex. -/
theorem lem_seqpath_step_wl_avoid_b_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ B' ⊆ W.clusterB s U i, ∃ X : Finset (ℕ × ℕ),
          X.card < B'.card :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterB sS US 1,
    subset_rfl, {(2, 3)}, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_crossers`: lines `a ∈ U_1`, `b ∈ U_2`. -/
theorem lem_seqpath_step_wl_crossers_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ a ∈ U i, ∃ b, b ∈ U (i + 1) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, lS 0, by decide +kernel,
    lS 2, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_crossers_in_S`: a line `a ∈ U_1` and a crosser of `𝒬_{k_1}`
that meets it. -/
theorem lem_seqpath_step_wl_crossers_in_S_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ a ∈ U i, ∃ q' ∈ W.Q (s i).c.k, Meets q' a :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, lS 0, by decide +kernel,
    qS 2 1, by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_crosser_avoids`: `A' = A(S_1)`, `X` of one vertex, `a ∈ U_1`,
`b ∈ U_2`. -/
theorem lem_seqpath_step_wl_crosser_avoids_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ A' ⊆ W.clusterA s U i, ∃ X : Finset (ℕ × ℕ),
          X.card < A'.card ∧ ∃ a ∈ U i, ∃ b, b ∈ U (i + 1) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterA sS US 1,
    subset_rfl, {(1, 2)}, by decide +kernel, lS 0, by decide +kernel, lS 2, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_walk`, with `X = {(1,2)}` non-empty: the line `0 ∈ U_1`, the
line `2 ∈ U_2` and the second crosser of the window `k_1 = 2` avoid `X` (the first crosser does
not). -/
theorem lem_seqpath_step_wl_walk_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ A' ⊆ W.clusterA s U i, ∃ B' ⊆ W.clusterB s U i,
        ∃ X : Finset (ℕ × ℕ),
        ∃ a ∈ U i, (∃ v ∈ A', StartsAt (W.piece a (s i).c.k) v) ∧
          Disjoint (W.piece a (s i).c.k).toFinset X ∧
        ∃ b ∈ U (i + 1), (∃ v ∈ B', EndsAt (W.piece b (s i).c.k) v) ∧
          Disjoint (W.piece b (s i).c.k).toFinset X ∧
        ∃ q' ∈ W.Q (s i).c.k, Sees q' a b ∧ Disjoint q'.toFinset X :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterA sS US 1,
    subset_rfl, WS.clusterB sS US 1, subset_rfl, {(1, 2)}, lS 0, by decide +kernel,
    by decide +kernel, by decide +kernel, lS 2, by decide +kernel, by decide +kernel,
    by decide +kernel, qS 2 1, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_path`: `A' = A(S_1)`, `B' = B(S_1)` (two vertices each) and
`X` of one vertex. -/
theorem lem_seqpath_step_wl_path_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ A' ⊆ W.clusterA s U i, ∃ B' ⊆ W.clusterB s U i,
          A'.card = B'.card ∧ ∃ X : Finset (ℕ × ℕ), X.card < A'.card :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterA sS US 1,
    subset_rfl, WS.clusterB sS US 1, subset_rfl, by decide +kernel, {(1, 2)}, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_wl_separator`: `A' = A(S_1)`, `B' = B(S_1)` and the separator
`X = A'`. -/
theorem lem_seqpath_step_wl_separator_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ A' ⊆ W.clusterA s U i, ∃ B' ⊆ W.clusterB s U i,
          A'.card = B'.card ∧ ∃ X : Finset (ℕ × ℕ), IsSeparator (W.cluster s U i) A' B' X :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterA sS US 1,
    subset_rfl, WS.clusterB sS US 1, subset_rfl, by decide +kernel, WS.clusterA sS US 1,
    isSeparator_self _ _ _⟩

/-- Hypotheses of `lem_seqpath.step_wl_menger`: `A' = A(S_1)`, `B' = B(S_1)`. -/
theorem lem_seqpath_step_wl_menger_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 1), ∃ A' ⊆ W.clusterA s U i, ∃ B' ⊆ W.clusterB s U i,
          A'.card = B'.card :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, WS.clusterA sS US 1,
    subset_rfl, WS.clusterB sS US 1, subset_rfl, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_gaps_linkage`. -/
theorem lem_seqpath_step_gaps_linkage_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i, i ∈ Finset.Icc 1 (L - 2) :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide⟩

/-- Hypotheses of `lem_seqpath.step_gaps_meet_ends`: the gap of `𝒫_1` on the line `2`, and its first
vertex, which lies in the cluster `S_1`. -/
theorem lem_seqpath_step_gaps_meet_ends_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 2), ∃ Q ∈ W.gapLinkage s U i, ∃ v ∈ Q,
          ∃ h ∈ Finset.Icc 1 (L - 1), v ∈ (W.cluster s U h).verts :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide,
    WS.gap (lS 2) 2 3, by decide +kernel, (2, 3), by decide +kernel, 1, by decide,
    by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_gaps_same_line`, for `L = 5`, `i = 1`, `j = 3` and the same line
`b = b' = 2 ∈ U_2 = U_4` (so that the antecedent `b = b'`, `i + 2 ≤ j` of the second conjunct holds
as well). -/
theorem lem_seqpath_step_gaps_same_line_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 2), ∃ j ∈ Finset.Icc 1 (L - 2), ∃ b ∈ U (i + 1), ∃ b' ∈ U (j + 1),
          b = b' ∧ i + 2 ≤ j :=
  ⟨DS, WS, 2, 5, webS, by norm_num, by norm_num, sS, US, seqS5, 1, by decide, 3, by decide, lS 2,
    by decide +kernel, lS 2, by decide +kernel, rfl, le_refl _⟩

/-- Hypotheses of `lem_seqpath.step_gaps_same_line` with distinct lines (antecedent of the first
conjunct): `L = 3`, `i = j = 1`, lines `2 ≠ 3` of `U_2`. -/
theorem lem_seqpath_step_gaps_same_line_hyps' :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 2), ∃ j ∈ Finset.Icc 1 (L - 2), ∃ b ∈ U (i + 1), ∃ b' ∈ U (j + 1),
          b ≠ b' :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, 1, by decide, lS 2,
    by decide +kernel, lS 3, by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_gaps_consecutive`. They need `L ≥ 4` (`1 ≤ i` and
`i + 1 ≤ L - 2`); here `L = 5`, `i = 1`. -/
theorem lem_seqpath_step_gaps_consecutive_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i, 1 ≤ i ∧ i + 1 ≤ L - 2 :=
  ⟨DS, WS, 2, 5, webS, by norm_num, by norm_num, sS, US, seqS5, 1, le_refl _, by norm_num⟩

/-- Hypotheses of `lem_seqpath.step_gap_between`: the gap of `𝒫_1` on the line `2`, from
`en(b[k_1]) = (2,3)` to `st(b[k_2]) = (2,4)`, and its vertex `(2,3)`. -/
theorem lem_seqpath_step_gap_between_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ i ∈ Finset.Icc 1 (L - 2), ∃ b ∈ U (i + 1), ∃ u v,
          EndsAt (W.piece b (s i).c.k) u ∧ StartsAt (W.piece b (s (i + 1)).c.k) v ∧
          ∃ x, x ∈ W.gap b (s i).c.k (s (i + 1)).c.k :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, 1, by decide, lS 2, by decide +kernel,
    (2, 3), (2, 4), by decide +kernel, by decide +kernel, (2, 3), by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_no_before`: the line `0 ∈ U_1` has the vertex `(0,0)` (in the
window `k_0 = 1`) before `st(a[k_1]) = (0,2)`. -/
theorem lem_seqpath_step_no_before_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ a ∈ U 1, ∃ u v, StartsAt (W.piece a (s 1).c.k) u ∧ Precedes a v u :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, lS 0, by decide +kernel, (0, 2),
    (0, 0), by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_seqpath.step_no_after`: for `L = 3`, the line `0 ∈ U_3` has the vertex
`(0,6)` (in the window `k_3 = 4`) after `en(b[k_2]) = (0,5)`. -/
theorem lem_seqpath_step_no_after_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (s : ℕ → WebState (ℕ × ℕ)) (U : ℕ → Finset (List (ℕ × ℕ))), W.IsSeqConstruction w₀ L s U ∧
        ∃ b ∈ U L, ∃ u v, EndsAt (W.piece b (s (L - 1)).c.k) u ∧ Precedes b u v :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, sS, US, seqS3, lS 0, by decide +kernel, (0, 5),
    (0, 6), by decide +kernel, by decide +kernel⟩

/-! ### Windowed webs (lines 4513-4576) -/

/-- Hypotheses of `sec_chains.meet_in_window`: a crosser `q ∈ 𝒬_2` that meets a line. -/
theorem sec_chains_meet_in_window_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)), IsWindowedWeb D W ∧
      ∃ k ∈ W.windows, ∃ q ∈ W.Q k, ∃ a ∈ W.A, Meets q a :=
  ⟨DS, WS, webS, 2, by decide +kernel, qS 2 0, by decide +kernel, lS 1, by decide +kernel,
    by decide +kernel⟩

/-- Hypotheses of `sec_chains.first_vertices_distinct`: a crosser with first vertices on two
distinct lines. -/
theorem sec_chains_first_vertices_distinct_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)), IsWindowedWeb D W ∧
      ∃ k ∈ W.windows, ∃ q ∈ W.Q k, ∃ a ∈ W.A, ∃ b ∈ W.A, a ≠ b ∧
        ∃ u, u ∈ firstOn q a ∧ ∃ v, v ∈ firstOn q b :=
  ⟨DS, WS, webS, 2, by decide +kernel, qS 2 0, by decide +kernel, lS 0, by decide +kernel, lS 2,
    by decide +kernel, by decide +kernel, (0, 2), rfl, (2, 2), rfl⟩

/-- Hypotheses of `sec_chains.line_order`: a crosser and the set of the four lines, all met by it.
-/
theorem sec_chains_line_order_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)), IsWindowedWeb D W ∧
      ∃ k ∈ W.windows, ∃ q ∈ W.Q k, ∃ Y ⊆ W.A, ∀ a ∈ Y, Meets q a :=
  ⟨DS, WS, webS, 3, by decide +kernel, qS 3 1, by decide +kernel, WS.A, subset_rfl,
    by decide +kernel⟩

/-! ### Chains, states and sequences (lines 4578-4629) -/

/-- Hypotheses of `def_chain.low_wd`: the chain of the state `sS 1` and `x = 2`. -/
theorem def_chain_low_wd_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ c : WebChain (ℕ × ℕ), W.IsChain w₀ c ∧ ∃ x, x ≤ c.Y.card :=
  ⟨DS, WS, 2, webS, by norm_num, (sS 1).c, by decide +kernel, 2, by decide +kernel⟩

/-- Hypotheses of `fig_transition`: the instance `WT` with `a_i = aT i` and the chains `cT`, `cT'`.
-/
theorem fig_transition_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)), IsWindowedWeb D W ∧
      ∃ a : ℕ → List (ℕ × ℕ), (∀ i ∈ Finset.Icc 1 8, ∀ j ∈ Finset.Icc 1 8, a i = a j → i = j) ∧
      ∃ c c' : WebChain (ℕ × ℕ), W.IsChain 2 c ∧ W.IsChain 2 c' ∧ c.k < c'.k ∧
        c.Y = {a 1, a 2, a 3, a 4, a 5} ∧ c'.Y = {a 3, a 4, a 6, a 7, a 8} ∧
        [1, 2, 3, 4, 5].Pairwise (fun i j => Sees c.q (a i) (a j)) ∧
        [3, 4, 6, 7, 8].Pairwise (fun i j => Sees c'.q (a i) (a j)) :=
  ⟨_, WT, webT, aT, by decide +kernel, cT, cT', by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- Evaluation of the definitions on the instance of `fig:transition` (the assertions of its
caption). -/
theorem fig_transition_eval :
    cT.low 2 = {aT 1, aT 2} ∧ cT.up 2 = {aT 3, aT 4, aT 5} ∧
      cT'.low 2 = {aT 3, aT 4} ∧ cT'.up 2 = {aT 6, aT 7, aT 8} ∧
      cT.up 2 ∩ cT'.low 2 = {aT 3, aT 4} ∧ WebState.Legal 2 ⟨cT, 2⟩ ⟨cT', 2⟩ ∧
      ¬ WebState.Legal 2 ⟨cT, 3⟩ ⟨cT', 2⟩ ∧ ¬ WebState.Legal 2 ⟨cT', 0⟩ ⟨cT, 5⟩ := by
  decide +kernel

/-- Hypotheses of `sec_chains_def.windows_increase`: the sequence `[sS 0, …, sS 5]`. -/
theorem sec_chains_def_windows_increase_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ l : List (WebState (ℕ × ℕ)), W.IsSequence w₀ l :=
  ⟨DS, WS, 2, webS, by norm_num, _, seqS5.1⟩

/-- Hypotheses of `sec_chains_def.chain_subset`: a chain of the window `2` with all four lines, and
a two-element subset. -/
theorem sec_chains_def_chain_subset_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ (k : ℕ) (q : List (ℕ × ℕ)) (Y Y' : Finset (List (ℕ × ℕ))),
        W.IsChain w₀ ⟨k, q, Y⟩ ∧ Y' ⊆ Y :=
  ⟨DS, WS, 2, webS, by norm_num, 2, qS 2 0, {lS 0, lS 1, lS 2, lS 3}, {lS 1, lS 3},
    by decide +kernel, by decide +kernel⟩

/-! ### `lem:prune`, on the web of `fig:windowed` with `w₀ = 2` -/

/-- Hypotheses of `lem_prune`: the window `3` of `fig:windowed` and `𝒴 = 𝒜`. -/
theorem lem_prune_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal, Ycal ⊆ W.A :=
  ⟨_, _, 2, figWeb, by norm_num, 3, by decide +kernel, _, subset_rfl⟩

/-- Hypotheses of `lem_prune.step_sum` (those of `lem_prune`). -/
theorem lem_prune_step_sum_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal, Ycal ⊆ W.A :=
  lem_prune_hyps

/-- Hypotheses of `lem_prune.step_count` (those of `lem_prune`). -/
theorem lem_prune_step_count_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal, Ycal ⊆ W.A :=
  lem_prune_hyps

/-- Hypotheses of `lem_prune.step_subset`: the crosser `q` of `I₃` (`figWindowed.q31`). -/
theorem lem_prune_step_subset_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal ⊆ W.A, ∃ q, q ∈ W.Q k :=
  ⟨_, _, 2, figWeb, by norm_num, 3, by decide +kernel, _, subset_rfl, figWindowed.q31,
    by decide +kernel⟩

/-- Hypotheses of `lem_prune.step_chain` (those of `lem_prune.step_subset`). -/
theorem lem_prune_step_chain_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal ⊆ W.A, ∃ q, q ∈ W.Q k :=
  lem_prune_step_subset_hyps

/-- Hypotheses of `lem_prune.step_injection` (those of `lem_prune.step_subset`; for `q31` two lines
are deleted, see `fig_windowed_prune_eval`). -/
theorem lem_prune_step_injection_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal ⊆ W.A, ∃ q, q ∈ W.Q k :=
  lem_prune_step_subset_hyps

/-- Hypotheses of `lem_prune.step_not_rare`: in the window `1` of `fig:windowed`, the crosser `q11`
keeps all three lines, and it sees `(a₁, a₂)`. -/
theorem lem_prune_step_not_rare_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ k ∈ W.windows, ∃ Ycal ⊆ W.A, ∃ q ∈ W.Q k,
        ∃ a ∈ W.pruned w₀ k Ycal q, ∃ b ∈ W.pruned w₀ k Ycal q, Sees q a b :=
  ⟨_, _, 2, figWeb, by norm_num, 1, by decide +kernel, _, subset_rfl, figWindowed.q11,
    by decide +kernel, figWindowed.a1, by decide +kernel, figWindowed.a2, by decide +kernel,
    by decide +kernel⟩

/-- Evaluation of the notions of `lem:prune` on the web of `fig:windowed`, with `w₀ = 2` and
`𝒴 = 𝒜`. In the window `1` both crossers see `(a₁,a₂)`, `(a₁,a₃)`, `(a₂,a₃)`, and nothing is
deleted. In the window `2`, `(a₁,a₂)` is seen by both crossers, `(a₁,a₃)` and `(a₂,a₃)` only by
`q21`, which keeps only `a₃`. In the window `3` the two crossers see opposite orders, so every pair
is rare, `q31` keeps only `a₁` and `q32` only `a₃`. The sums of the lemma are `0`, `2` and `4`, at
most `(w₀ - 1)|𝒴|² = 9`. -/
theorem fig_windowed_prune_eval :
    let W := figWindowed.W
    let Y := figWindowed.W.A
    W.seenBy 1 figWindowed.a1 figWindowed.a3 = 2 ∧ W.seenBy 2 figWindowed.a1 figWindowed.a2 = 2 ∧
    W.seenBy 2 figWindowed.a1 figWindowed.a3 = 1 ∧ W.seenBy 3 figWindowed.a1 figWindowed.a3 = 1 ∧
    W.seenBy 3 figWindowed.a3 figWindowed.a1 = 1 ∧
    W.pruned 2 1 Y figWindowed.q11 = Y ∧ W.pruned 2 1 Y figWindowed.q12 = Y ∧
    W.pruned 2 2 Y figWindowed.q21 = {figWindowed.a3} ∧
    W.pruned 2 2 Y figWindowed.q22 = {figWindowed.a1, figWindowed.a2} ∧
    W.pruned 2 3 Y figWindowed.q31 = {figWindowed.a1} ∧
    W.pruned 2 3 Y figWindowed.q32 = {figWindowed.a3} ∧
    ∑ q ∈ W.Q 1, (metLines Y q \ W.pruned 2 1 Y q).card = 0 ∧
    ∑ q ∈ W.Q 2, (metLines Y q \ W.pruned 2 2 Y q).card = 2 ∧
    ∑ q ∈ W.Q 3, (metLines Y q \ W.pruned 2 3 Y q).card = 4 ∧
    (W.rarePairs 2 3 Y).card = 9 ∧ (W.rarePairs 2 1 Y).card = 6 := by
  decide +kernel

/-- Evaluation of the chain notions on the web of `fig:windowed`: `(1, q11, 𝒜)` and
`(2, q22, {a₁,a₂})` are chains for `w₀ = 2`; `(3, q31, {a₁,a₃})` is a chain for `w₀ = 1` but not
for `w₀ = 2`; the order of `(1, q11, 𝒜)` is `a₁, a₂, a₃`. -/
theorem fig_windowed_chain_eval :
    let c : WebChain (ℕ × ℕ) := ⟨1, figWindowed.q11, figWindowed.W.A⟩
    figWindowed.W.IsChain 2 c ∧
    figWindowed.W.IsChain 2 ⟨2, figWindowed.q22, {figWindowed.a1, figWindowed.a2}⟩ ∧
    figWindowed.W.IsChain 1 ⟨3, figWindowed.q31, {figWindowed.a1, figWindowed.a3}⟩ ∧
    ¬ figWindowed.W.IsChain 2 ⟨3, figWindowed.q31, {figWindowed.a1, figWindowed.a3}⟩ ∧
    c.rank figWindowed.a1 = 0 ∧ c.rank figWindowed.a2 = 1 ∧ c.rank figWindowed.a3 = 2 ∧
    c.low 1 = {figWindowed.a1} ∧ c.up 1 = {figWindowed.a2, figWindowed.a3} ∧
    c.low 0 = ∅ ∧ c.up 3 = ∅ := by
  decide +kernel

/-! ### `lem:levels` (lines 4657-4699) -/

/-- Hypotheses of `lem_levels`: the web `WB` (nineteen lines, six windows), its six chains with all
lines, `𝒴 = 𝒜`, `y' = 19`, `M = 6`, `s = 114`: `2Ly' = 114 ≤ s` and
`2w₀L²y'M² = 12312 < s² = 12996`. (At least `2w₀L² + 1 = 19` lines are needed.) -/
theorem lem_levels_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ) (M s : ℕ),
        W.IsLevelsInput w₀ C Ycal y' ∧ C.card = M ∧ chainSizeSum C = s ∧
        2 * (L : ℝ) * y' ≤ s ∧ 2 * (w₀ : ℝ) * (L : ℝ) ^ 2 * y' * (M : ℝ) ^ 2 < (s : ℝ) ^ 2 :=
  ⟨_, WB, 1, 3, webB, le_refl _, le_refl _, CB, WB.A, 19, 6, 114, levelsInput_CB, card_CB, sum_CB,
    by norm_num, by norm_num⟩

/-- Hypotheses of `lem_levels.step_H_no_loops`. -/
theorem lem_levels_step_H_no_loops_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ :=
  ⟨DS, WS, 2, webS, by norm_num⟩

/-- Hypotheses of `lem_levels.step_no_long_path`: the chains of `sS 0, …, sS 3` and the path
`[sS 0, …, sS 3]` of `H` with `L + 1 = 4` vertices. -/
theorem lem_levels_step_no_long_path_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ C : Finset (WebChain (ℕ × ℕ)), (∀ c ∈ C, W.IsChain w₀ c) ∧
        ∃ P : List (WebState (ℕ × ℕ)), IsPath (statesDigraph w₀ C) P ∧ P.length = L + 1 :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, {(sS 0).c, (sS 1).c, (sS 2).c, (sS 3).c},
    by decide +kernel, [sS 0, sS 1, sS 2, sS 3], by decide +kernel, rfl⟩

/-- Hypotheses of `lem_levels.step_grv`: a single chain (no sequence of two or more states has all
its chains in `{c}`, since the windows strictly increase along a sequence). -/
theorem lem_levels_step_grv_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ C : Finset (WebChain (ℕ × ℕ)), (∀ c ∈ C, W.IsChain w₀ c) ∧
        ¬ ∃ l : List (WebState (ℕ × ℕ)), l.length = L + 1 ∧ W.IsSequence w₀ l ∧
          ∀ st ∈ l, st.c ∈ C := by
  refine ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, {(sS 1).c}, by decide +kernel, ?_⟩
  rintro ⟨l, hlen, ⟨-, hch⟩, hC⟩
  match l, hlen, hch, hC with
  | s0 :: s1 :: _, _, hch, hC =>
    have h01 := (List.isChain_cons_cons.1 hch).1.1
    have e0 := Finset.mem_singleton.1 (hC s0 (by simp))
    have e1 := Finset.mem_singleton.1 (hC s1 (by simp))
    rw [e0, e1] at h01
    exact lt_irrefl _ h01

/-- Hypotheses of `lem_levels.level_wd`. -/
theorem lem_levels_level_wd_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ c : WebChain (ℕ × ℕ), W.IsChain w₀ c ∧ ∃ a, a ∈ c.Y :=
  ⟨DS, WS, 2, webS, by norm_num, (sS 2).c, by decide +kernel, lS 3, by decide +kernel⟩

/-- Hypotheses of `lem_levels.step_claim_up`: the chain of `sS 1` (order `0, 1, 2, 3`),
`Y* = {1, 2}` and its first line `1`. -/
theorem lem_levels_step_claim_up_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ c : WebChain (ℕ × ℕ), W.IsChain w₀ c ∧ ∃ Ystar ⊆ c.Y, ∃ a ∈ Ystar,
        ∀ b ∈ Ystar, b ≠ a → Sees c.q a b :=
  ⟨DS, WS, 2, webS, by norm_num, (sS 1).c, by decide +kernel, {lS 1, lS 2}, by decide +kernel, lS 1,
    by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_levels.step_claim_low`: the chain of `sS 2` (order `2, 3, 0, 1`),
`Y* = {2, 0}` and its last line `0`. -/
theorem lem_levels_step_claim_low_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ c' : WebChain (ℕ × ℕ), W.IsChain w₀ c' ∧ ∃ Ystar ⊆ c'.Y, ∃ b ∈ Ystar,
        ∀ a ∈ Ystar, a ≠ b → Sees c'.q a b :=
  ⟨DS, WS, 2, webS, by norm_num, (sS 2).c, by decide +kernel, {lS 2, lS 0}, by decide +kernel, lS 0,
    by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_levels.step_claim_legal`: the configuration of `fig:levels` (`w₀ = 2`,
`Y* = {a₃, a₄, a₅}`, first line `a₃` in `c`, last line `a₄` in `c'`). -/
theorem lem_levels_step_claim_legal_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ : ℕ), IsWindowedWeb D W ∧ 1 ≤ w₀ ∧
      ∃ c c' : WebChain (ℕ × ℕ), W.IsChain w₀ c ∧ W.IsChain w₀ c' ∧ c.k < c'.k ∧
        ∃ Ystar ⊆ c.Y ∩ c'.Y, Ystar.card = w₀ + 1 ∧
        ∃ a ∈ Ystar, (∀ b ∈ Ystar, b ≠ a → Sees c.q a b) ∧
        ∃ b ∈ Ystar, ∀ a' ∈ Ystar, a' ≠ b → Sees c'.q a' b :=
  ⟨_, WL, 2, webL, by norm_num, cL, cL', by decide +kernel, by decide +kernel, by decide +kernel,
    {aL 3, aL 4, aL 5}, by decide +kernel, by decide +kernel, aL 3, by decide +kernel,
    by decide +kernel, aL 4, by decide +kernel, by decide +kernel⟩

/-- Hypotheses of `lem_levels.step_claim`: the chains `CL = {cA, cB, cC}` of `WS` with the level
colouring `λ(c, x) = k_c - 1` (`L = 3`), and the chains `cA`, `cC` of the windows `2 < 3`. -/
theorem lem_levels_step_claim_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ C : Finset (WebChain (ℕ × ℕ)), (∀ c ∈ C, W.IsChain w₀ c) ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam ∧
      ∃ c ∈ C, ∃ c' ∈ C, c.k < c'.k ∧ ∃ j, j ∈ Finset.Icc 1 L :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, CL, levelsInput_CL.1, lamK, colouring_CL, cA,
    by decide +kernel, cC, by decide +kernel, by decide +kernel, 1, by decide⟩

/-- Hypotheses of `lem_levels.step_pair_count`: `CL`, `𝒴 = 𝒜` (four lines), `y' = 4`, `λ = lamK`. -/
theorem lem_levels_step_pair_count_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ),
        W.IsLevelsInput w₀ C Ycal y' ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, CL, WS.A, 4, levelsInput_CL, lamK, colouring_CL⟩

/-- Hypotheses of `lem_levels.step_sum_bound` (those of `lem_levels.step_pair_count`). -/
theorem lem_levels_step_sum_bound_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ),
        W.IsLevelsInput w₀ C Ycal y' ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam :=
  lem_levels_step_pair_count_hyps

/-- Hypotheses of `lem_levels.step_sum_s` (those of `lem_levels.step_pair_count`). -/
theorem lem_levels_step_sum_s_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ),
        W.IsLevelsInput w₀ C Ycal y' ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam :=
  lem_levels_step_pair_count_hyps

/-- Hypotheses of `lem_levels.step_s_pos`: the instance of `lem_levels_hyps`. -/
theorem lem_levels_step_s_pos_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ),
        W.IsLevelsInput w₀ C Ycal y' ∧
        2 * (w₀ : ℝ) * (L : ℝ) ^ 2 * y' * (C.card : ℝ) ^ 2 < (chainSizeSum C : ℝ) ^ 2 := by
  refine ⟨_, WB, 1, 3, webB, le_refl _, le_refl _, CB, WB.A, 19, levelsInput_CB, ?_⟩
  rw [card_CB, sum_CB]; norm_num

/-- Hypotheses of `lem_levels.step_chain_ineq`: one line, six chains `(k, q_k, {line})` of six
windows, `y' = 1`, `M = s = 6` (`2Ly' = 6 ≤ s`), and the level colouring `λ(c, x) = x + 1`. -/
theorem lem_levels_step_chain_ineq_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ) (M s : ℕ),
        W.IsLevelsInput w₀ C Ycal y' ∧ C.card = M ∧ chainSizeSum C = s ∧
        2 * (L : ℝ) * y' ≤ s ∧ (1 : ℝ) ≤ y' ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam :=
  ⟨_, W1, 1, 3, web1, le_refl _, le_refl _, C1, W1.A, 1, 6, 6, levelsInput_C1, by decide +kernel,
    by decide +kernel, by norm_num, le_refl _, lamX, colouring_C1⟩

/-- The statement accepts the witness (its hypotheses are exactly those of
`lem_levels_step_chain_ineq_hyps`). -/
example (h : Paper.Statements.lem_levels.step_chain_ineq) : True := by
  obtain ⟨D, W, w₀, L, hW, hw, hL, C, Ycal, y', M, s, hI, hM, hs, h1, h2, lam, hlam⟩ :=
    lem_levels_step_chain_ineq_hyps
  have := h _ D W w₀ L hW hw hL C Ycal y' M s hI hM hs h1 h2 lam hlam
  trivial

/-- Hypotheses of `lem_levels.step_contradiction`: `w₀ = 1`, `L = 3`, `y' = 1`, `M = 6`, `s = 6`. -/
theorem lem_levels_step_contradiction_hyps :
    ∃ w₀ L y' M s : ℝ, 0 < L ∧ 0 < y' ∧ s ^ 2 / (4 * L * y') ≤ w₀ * L * M ^ 2 / 2 :=
  ⟨1, 3, 1, 6, 6, by norm_num, by norm_num, by norm_num⟩

/-- Hypotheses of `sec_chains_levels.kst_remark`, with two distinct chains `cA ≠ cB` of the same
window. -/
theorem sec_chains_levels_kst_remark_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ),
        W.IsLevelsInput w₀ C Ycal y' ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam ∧
      ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ c.k = c'.k :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, CL, WS.A, 4, levelsInput_CL, lamK, colouring_CL, cA,
    by decide +kernel, cB, by decide +kernel, by decide +kernel, rfl⟩

/-- Hypotheses of `sec_chains_levels.kst_remark`, with two chains `cA`, `cC` of distinct windows. -/
theorem sec_chains_levels_kst_remark_hyps' :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)) (w₀ L : ℕ),
      IsWindowedWeb D W ∧ 1 ≤ w₀ ∧ 3 ≤ L ∧
      ∃ (C : Finset (WebChain (ℕ × ℕ))) (Ycal : Finset (List (ℕ × ℕ))) (y' : ℝ),
        W.IsLevelsInput w₀ C Ycal y' ∧
      ∃ lam : WebState (ℕ × ℕ) → ℕ, IsLevelColouring w₀ L C lam ∧
      ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ c.k ≠ c'.k :=
  ⟨DS, WS, 2, 3, webS, by norm_num, le_refl _, CL, WS.A, 4, levelsInput_CL, lamK, colouring_CL, cA,
    by decide +kernel, cC, by decide +kernel, by decide +kernel, by decide⟩

/-- Evaluation of the counting notions of `lem:levels` on `CL` with `λ = lamK`, `L = 3`, `𝒴 = 𝒜`:
there are `3 + 3 + 5 = 11` states; the four arcs of `H` are the legal transitions from `(cA, 0)` to
`(cC, 4)` and from `(cB, 0)` to `(cC, x')`, `x' ∈ {2, 3, 4}`; `n_1(a) = 1` and `n_2(a) = 1` for
every line `a`; no two chains share a line at the same level, so the sum of `binom(n_j(a), 2)` and
the common neighbours vanish. -/
theorem lem_levels_CL_eval :
    (statesOf CL).card = 11 ∧ (statesDigraph 2 CL).arcs =
        {(⟨cA, 0⟩, ⟨cC, 4⟩), (⟨cB, 0⟩, ⟨cC, 2⟩), (⟨cB, 0⟩, ⟨cC, 3⟩), (⟨cB, 0⟩, ⟨cC, 4⟩)} ∧
      (∀ a ∈ WS.A, nLev CL lamK a 1 = 1 ∧ nLev CL lamK a 2 = 1 ∧ nLev CL lamK a 3 = 0) ∧
      ∑ a ∈ WS.A, ∑ j ∈ Finset.Icc 1 3, (nLev CL lamK a j).choose 2 = 0 ∧
      ∑ a ∈ WS.A, ∑ j ∈ Finset.Icc 1 3, nLev CL lamK a j = chainSizeSum CL ∧
      commonNbrs WS.A 3 lamK cA cC = ∅ ∧ level lamK cC (lS 1) = 2 := by
  decide +kernel

/-- Hypotheses of `fig_levels`: the instance `WL` with `a_i = aL i`, the chains `cL`, `cL'` and the
function `lamL` with the drawn levels. -/
theorem fig_levels_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (W : WindowedWeb (ℕ × ℕ)), IsWindowedWeb D W ∧
      ∃ a : ℕ → List (ℕ × ℕ), (∀ i ∈ Finset.Icc 1 9, ∀ j ∈ Finset.Icc 1 9, a i = a j → i = j) ∧
      ∃ (c c' : WebChain (ℕ × ℕ)) (lam : WebState (ℕ × ℕ) → ℕ),
        W.IsChain 2 c ∧ W.IsChain 2 c' ∧ c.k < c'.k ∧
        c.Y = {a 1, a 2, a 3, a 4, a 5, a 6} ∧ c'.Y = {a 7, a 8, a 3, a 5, a 4, a 9} ∧
        [1, 2, 3, 4, 5, 6].Pairwise (fun i j => Sees c.q (a i) (a j)) ∧
        [7, 8, 3, 5, 4, 9].Pairwise (fun i j => Sees c'.q (a i) (a j)) ∧
        level lam c (a 1) = 1 ∧ level lam c (a 2) = 1 ∧ level lam c (a 3) = 2 ∧
        level lam c (a 4) = 2 ∧ level lam c (a 5) = 2 ∧ level lam c (a 6) = 3 ∧
        level lam c' (a 7) = 3 ∧ level lam c' (a 8) = 1 ∧ level lam c' (a 3) = 2 ∧
        level lam c' (a 5) = 2 ∧ level lam c' (a 4) = 2 ∧ level lam c' (a 9) = 3 :=
  ⟨_, WL, webL, aL, by decide +kernel, cL, cL', lamL, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Evaluation of the definitions on the instance of `fig:levels` (the assertions of its caption
that are finite computations). -/
theorem fig_levels_eval :
    cL.rank (aL 3) = 2 ∧ cL'.rank (aL 4) = 4 ∧ {aL 3, aL 4, aL 5} ⊆ cL.up 2 ∧
      cL.up 2 ∩ cL'.low 4 = {aL 3, aL 5} ∧ WebState.Legal 2 ⟨cL, 2⟩ ⟨cL', 4⟩ ∧
      lamL ⟨cL, 2⟩ = 2 ∧ lamL ⟨cL', 4⟩ = 2 ∧ ¬ IsLevelColouring 2 3 {cL, cL'} lamL := by
  decide +kernel

/-- Evaluation of the construction before `lem:seqpath` on `WS` (`L = 3`): the interfaces of the
clusters `S_1` (window `2`) and `S_2` (window `3`), the cluster `S_1` (the four pieces in the window
`2` and its two crossers: eight vertices, ten arcs), and the linkage `𝒫_1` (the gaps on the lines
`2` and `3`, from the column `3` to the column `4`). -/
theorem lem_seqpath_WS_eval :
    WS.clusterA sS US 1 = {(0, 2), (1, 2)} ∧ WS.clusterB sS US 1 = {(2, 3), (3, 3)} ∧
      WS.clusterA sS US 2 = {(2, 4), (3, 4)} ∧ WS.clusterB sS US 2 = {(0, 5), (1, 5)} ∧
      (WS.cluster sS US 1).verts.card = 8 ∧ (WS.cluster sS US 1).arcs.card = 10 ∧
      WS.gapLinkage sS US 1 = {[(2, 3), (2, 4)], [(3, 3), (3, 4)]} ∧
      ((WS.seqPathData sS US).part 1 2).verts.card = 16 := by
  decide +kernel

/-! ### Consistency of the witnesses with the statements

Each example applies a statement to the instance of its witness theorem, which checks that the
witness provides exactly the hypotheses of the statement, in order. -/

example (h : Paper.Statements.sec_chains.meet_in_window) : True := by
  obtain ⟨D, W, hW, k, hk, q, hq, a, ha, hm⟩ := sec_chains_meet_in_window_hyps
  have := h _ D W hW k hk q hq a ha hm
  trivial

example (h : Paper.Statements.sec_chains.first_vertices_distinct) : True := by
  obtain ⟨D, W, hW, k, hk, q, hq, a, ha, b, hb, hab, u, hu, v, hv⟩ :=
      sec_chains_first_vertices_distinct_hyps
  have := h _ D W hW k hk q hq a ha b hb hab u hu v hv
  trivial

example (h : Paper.Statements.sec_chains.line_order) : True := by
  obtain ⟨D, W, hW, k, hk, q, hq, Y, hY, hm⟩ := sec_chains_line_order_hyps
  have := h _ D W hW k hk q hq Y hY hm
  trivial

example (h : Paper.Statements.def_chain.low_wd) : True := by
  obtain ⟨D, W, w, hW, hw, c, hc, x, hx⟩ := def_chain_low_wd_hyps
  have := h _ D W w hW hw c hc x hx
  trivial

example (h : Paper.Statements.fig_transition) : True := by
  obtain ⟨D, W, hW, a, ha, c, c', hc, hc', hk, hY, hY', hp, hp'⟩ := fig_transition_hyps
  have := h _ D W hW a ha c c' hc hc' hk hY hY' hp hp'
  trivial

example (h : Paper.Statements.sec_chains_def.windows_increase) : True := by
  obtain ⟨D, W, w, hW, hw, l, hl⟩ := sec_chains_def_windows_increase_hyps
  have := h _ D W w hW hw l hl
  trivial

example (h : Paper.Statements.sec_chains_def.chain_subset) : True := by
  obtain ⟨D, W, w, hW, hw, k, q, Y, Y', hc, hY⟩ := sec_chains_def_chain_subset_hyps
  have := h _ D W w hW hw k q Y Y' hc hY
  trivial

example (h : Paper.Statements.lem_prune) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY⟩ := lem_prune_hyps
  have := h _ D W w hW hw k hk Y hY
  trivial

example (h : Paper.Statements.lem_prune.step_subset) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY, q, hq⟩ := lem_prune_step_subset_hyps
  have := h _ D W w hW hw k hk Y hY q hq
  trivial

example (h : Paper.Statements.lem_prune.step_not_rare) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY, q, hq, a, ha, b, hb, hs⟩ := lem_prune_step_not_rare_hyps
  have := h _ D W w hW hw k hk Y hY q hq a ha b hb hs
  trivial

example (h : Paper.Statements.lem_prune.step_chain) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY, q, hq⟩ := lem_prune_step_chain_hyps
  have := h _ D W w hW hw k hk Y hY q hq
  trivial

example (h : Paper.Statements.lem_prune.step_injection) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY, q, hq⟩ := lem_prune_step_injection_hyps
  have := h _ D W w hW hw k hk Y hY q hq
  trivial

example (h : Paper.Statements.lem_prune.step_sum) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY⟩ := lem_prune_step_sum_hyps
  have := h _ D W w hW hw k hk Y hY
  trivial

example (h : Paper.Statements.lem_prune.step_count) : True := by
  obtain ⟨D, W, w, hW, hw, k, hk, Y, hY⟩ := lem_prune_step_count_hyps
  have := h _ D W w hW hw k hk Y hY
  trivial

example (h : Paper.Statements.lem_levels) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, M, t, hI, hM, ht, h1, h2⟩ := lem_levels_hyps
  have := h _ D W w L hW hw hL C Y y M t hI hM ht h1 h2
  trivial

example (h : Paper.Statements.lem_levels.step_H_no_loops) : True := by
  obtain ⟨D, W, w, hW, hw⟩ := lem_levels_step_H_no_loops_hyps
  have := h _ D W w hW hw
  trivial

example (h : Paper.Statements.lem_levels.step_no_long_path) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, hC, P, hP, hl⟩ := lem_levels_step_no_long_path_hyps
  have := h _ D W w L hW hw hL C hC P hP hl
  trivial

example (h : Paper.Statements.lem_levels.step_grv) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, hC, hno⟩ := lem_levels_step_grv_hyps
  have := h _ D W w L hW hw hL C hC hno
  trivial

example (h : Paper.Statements.lem_levels.level_wd) : True := by
  obtain ⟨D, W, w, hW, hw, c, hc, a, ha⟩ := lem_levels_level_wd_hyps
  have := h _ D W w hW hw c hc a ha
  trivial

example (h : Paper.Statements.lem_levels.step_claim_up) : True := by
  obtain ⟨D, W, w, hW, hw, c, hc, Ys, hYs, a, ha, hf⟩ := lem_levels_step_claim_up_hyps
  have := h _ D W w hW hw c hc Ys hYs a ha hf
  trivial

example (h : Paper.Statements.lem_levels.step_claim_low) : True := by
  obtain ⟨D, W, w, hW, hw, c, hc, Ys, hYs, b, hb, hf⟩ := lem_levels_step_claim_low_hyps
  have := h _ D W w hW hw c hc Ys hYs b hb hf
  trivial

example (h : Paper.Statements.lem_levels.step_claim_legal) : True := by
  obtain ⟨D, W, w, hW, hw, c, c', hc, hc', hk, Ys, hYs, hcd, a, ha, hfa, b, hb, hfb⟩ :=
      lem_levels_step_claim_legal_hyps
  have := h _ D W w hW hw c c' hc hc' hk Ys hYs hcd a ha hfa b hb hfb
  trivial

example (h : Paper.Statements.lem_levels.step_claim) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, hC, lam, hlam, c, hc, c', hc', hk, j, hj⟩ :=
      lem_levels_step_claim_hyps
  have := h _ D W w L hW hw hL C hC lam hlam c hc c' hc' hk j hj
  trivial

example (h : Paper.Statements.lem_levels.step_pair_count) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, hI, lam, hlam⟩ := lem_levels_step_pair_count_hyps
  have := h _ D W w L hW hw hL C Y y hI lam hlam
  trivial

example (h : Paper.Statements.lem_levels.step_sum_bound) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, hI, lam, hlam⟩ := lem_levels_step_sum_bound_hyps
  have := h _ D W w L hW hw hL C Y y hI lam hlam
  trivial

example (h : Paper.Statements.lem_levels.step_sum_s) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, hI, lam, hlam⟩ := lem_levels_step_sum_s_hyps
  have := h _ D W w L hW hw hL C Y y hI lam hlam
  trivial

example (h : Paper.Statements.lem_levels.step_s_pos) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, hI, h2⟩ := lem_levels_step_s_pos_hyps
  have := h _ D W w L hW hw hL C Y y hI h2
  trivial

example (h : Paper.Statements.lem_levels.step_contradiction) : True := by
  obtain ⟨w, L, y, M, t, hL, hy, hh⟩ := lem_levels_step_contradiction_hyps
  have := h w L y M t hL hy hh
  trivial

example (h : Paper.Statements.sec_chains_levels.kst_remark) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, hI, lam, hlam, c, hc, c', hc', hne, -⟩ :=
      sec_chains_levels_kst_remark_hyps
  have := h _ D W w L hW hw hL C Y y hI lam hlam c hc c' hc' hne
  trivial

example (h : Paper.Statements.sec_chains_levels.kst_remark) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, C, Y, y, hI, lam, hlam, c, hc, c', hc', hne, -⟩ :=
      sec_chains_levels_kst_remark_hyps'
  have := h _ D W w L hW hw hL C Y y hI lam hlam c hc c' hc' hne
  trivial

example (h : Paper.Statements.fig_levels) : True := by
  obtain ⟨D, W, hW, a, ha, c, c', lam, hc, hc', hk, hY, hY', hp, hp', l1, l2, l3, l4, l5, l6, l7,
      l8, l9, l10, l11, l12⟩ :=
      fig_levels_hyps
  have := h _ D W hW a ha c c' lam hc hc' hk hY hY' hp hp' l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
  trivial

example (h : Paper.Statements.sec_chains_clusters.windows_increase) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, hs, i, j, hij, hj⟩ := sec_chains_clusters_windows_increase_hyps
  have := h _ D W w L hW hw hL s hs i j hij hj
  trivial

example (h : Paper.Statements.sec_chains_clusters.choose_U) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, hs⟩ := sec_chains_clusters_choose_U_hyps
  have := h _ D W w L hW hw hL s hs
  trivial

example (h : Paper.Statements.sec_chains_clusters.U_disjoint_ordered) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi⟩ := sec_chains_clusters_U_disjoint_ordered_hyps
  have := h _ D W w L hW hw hL s U hU i hi
  trivial

example (h : Paper.Statements.sec_chains_clusters.pieces_nonempty) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, a, ha⟩ :=
      sec_chains_clusters_pieces_nonempty_hyps
  have := h _ D W w L hW hw hL s U hU i hi a ha
  trivial

example (h : Paper.Statements.sec_chains_clusters.gap_wd) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, b, hb⟩ := sec_chains_clusters_gap_wd_hyps
  have := h _ D W w L hW hw hL s U hU i hi b hb
  trivial

example (h : Paper.Statements.lem_seqpath) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU⟩ := lem_seqpath_hyps
  have := h _ D W w L hW hw hL s U hU
  trivial

example (h : Paper.Statements.lem_seqpath.step_window) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi⟩ := lem_seqpath_step_window_hyps
  have := h _ D W w L hW hw hL s U hU i hi
  trivial

example (h : Paper.Statements.lem_seqpath.step_clusters_disjoint) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, j, hj, hij⟩ :=
      lem_seqpath_step_clusters_disjoint_hyps
  have := h _ D W w L hW hw hL s U hU i hi j hj hij
  trivial

example (h : Paper.Statements.lem_seqpath.step_interfaces) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi⟩ := lem_seqpath_step_interfaces_hyps
  have := h _ D W w L hW hw hL s U hU i hi
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_avoid_a) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, A', hA, X, hX⟩ :=
      lem_seqpath_step_wl_avoid_a_hyps
  have := h _ D W w L hW hw hL s U hU i hi A' hA X hX
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_avoid_b) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, B', hB, X, hX⟩ :=
      lem_seqpath_step_wl_avoid_b_hyps
  have := h _ D W w L hW hw hL s U hU i hi B' hB X hX
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_crossers) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, a, ha, b, hb⟩ :=
      lem_seqpath_step_wl_crossers_hyps
  have := h _ D W w L hW hw hL s U hU i hi a ha b hb
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_crossers_in_S) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, a, ha, q, hq, hm⟩ :=
      lem_seqpath_step_wl_crossers_in_S_hyps
  have := h _ D W w L hW hw hL s U hU i hi a ha q hq hm
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_crosser_avoids) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, A', hA, X, hX, a, ha, b, hb⟩ :=
      lem_seqpath_step_wl_crosser_avoids_hyps
  have := h _ D W w L hW hw hL s U hU i hi A' hA X hX a ha b hb
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_walk) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, A', hA, B', hB, X, a, ha, hsa, hda, b, hb, heb,
      hdb, q, hq, hs, hdq⟩ :=
      lem_seqpath_step_wl_walk_hyps
  have := h _ D W w L hW hw hL s U hU i hi A' hA B' hB X a ha hsa hda b hb heb hdb q hq hs hdq
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_path) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, A', hA, B', hB, hc, X, hX⟩ :=
      lem_seqpath_step_wl_path_hyps
  have := h _ D W w L hW hw hL s U hU i hi A' hA B' hB hc X hX
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_separator) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, A', hA, B', hB, hc, X, hX⟩ :=
      lem_seqpath_step_wl_separator_hyps
  have := h _ D W w L hW hw hL s U hU i hi A' hA B' hB hc X hX
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl_menger) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, A', hA, B', hB, hc⟩ :=
      lem_seqpath_step_wl_menger_hyps
  have := h _ D W w L hW hw hL s U hU i hi A' hA B' hB hc
  trivial

example (h : Paper.Statements.lem_seqpath.step_wl) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi⟩ := lem_seqpath_step_wl_hyps
  have := h _ D W w L hW hw hL s U hU i hi
  trivial

example (h : Paper.Statements.lem_seqpath.step_gaps_linkage) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi⟩ := lem_seqpath_step_gaps_linkage_hyps
  have := h _ D W w L hW hw hL s U hU i hi
  trivial

example (h : Paper.Statements.lem_seqpath.step_gaps_meet_ends) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, Q, hQ, v, hv, hcl⟩ :=
      lem_seqpath_step_gaps_meet_ends_hyps
  have := h _ D W w L hW hw hL s U hU i hi Q hQ v hv hcl
  trivial

example (h : Paper.Statements.lem_seqpath.step_gaps_same_line) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, j, hj, b, hb, b', hb', -, -⟩ :=
      lem_seqpath_step_gaps_same_line_hyps
  have := h _ D W w L hW hw hL s U hU i hi j hj b hb b' hb'
  trivial

example (h : Paper.Statements.lem_seqpath.step_gaps_same_line) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, j, hj, b, hb, b', hb', -⟩ :=
      lem_seqpath_step_gaps_same_line_hyps'
  have := h _ D W w L hW hw hL s U hU i hi j hj b hb b' hb'
  trivial

example (h : Paper.Statements.lem_seqpath.step_gaps_consecutive) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, hi'⟩ := lem_seqpath_step_gaps_consecutive_hyps
  have := h _ D W w L hW hw hL s U hU i hi hi'
  trivial

example (h : Paper.Statements.lem_seqpath.step_in_union) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU⟩ := lem_seqpath_step_in_union_hyps
  have := h _ D W w L hW hw hL s U hU
  trivial

example (h : Paper.Statements.lem_seqpath.step_is_path) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU⟩ := lem_seqpath_step_is_path_hyps
  have := h _ D W w L hW hw hL s U hU
  trivial

example (h : Paper.Statements.lem_seqpath.step_outer_interfaces) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU⟩ := lem_seqpath_step_outer_interfaces_hyps
  have := h _ D W w L hW hw hL s U hU
  trivial

example (h : Paper.Statements.lem_seqpath.step_gap_between) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, i, hi, b, hb, u, v, hu, hv, x, hx⟩ :=
      lem_seqpath_step_gap_between_hyps
  have := h _ D W w L hW hw hL s U hU i hi b hb u v hu hv x hx
  trivial

example (h : Paper.Statements.lem_seqpath.step_no_before) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, a, ha, u, v, hu, hv⟩ := lem_seqpath_step_no_before_hyps
  have := h _ D W w L hW hw hL s U hU a ha u v hu hv
  trivial

example (h : Paper.Statements.lem_seqpath.step_no_after) : True := by
  obtain ⟨D, W, w, L, hW, hw, hL, s, U, hU, b, hb, u, v, hu, hv⟩ := lem_seqpath_step_no_after_hyps
  have := h _ D W w L hW hw hL s U hU b hb u v hu hv
  trivial

end Paper.Checks
