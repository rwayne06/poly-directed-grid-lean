import Paper.Defs.Stage2
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-!
# Statements of Section 12, first half (`sec:stage2` to `sec:stage2-cuts`, lines 6504-7376)

One `def … : Prop` for every claim of the range: `thm:closing` (the full version of Stage 2), the
parameter facts of `sec:stage2-params`, the normal form (`lem:normalize`), linkages and paths through
spaced sets (`lem:spaced-routing`, `lem:spaced-path`), closing by walks (`lem:close-congestion`), forward
paths and rows, `lem:close-rows`, slices (`def:slice`, `lem:locate-cut`, `lem:slice-or-cycle`), and the
steps of their proofs.

Conventions (see `Paper.Defs.Stage2`). Statements that the paper makes in the standing setting of the
section quantify over the structures `Stage2Setting`, `Stage2Normal`, `Stage2Forward`, `Stage2Rows` and
`Stage2Cuts` (the setting, refined by the normalized base path, the forward paths, the rows and the
chain of cuts). Statements that the paper makes for an arbitrary path of well-linked sets (with their own
letters, such as `ŵ` and `p` in `lem:normalize`) quantify over all such paths. "There is a cycle" is
`HasCycle` (line 6588). Thresholds that depend on `n_*` and `γ` are real numbers; `r = |𝓡₀|` and
`s = (2r+1)ℓ+4` are natural numbers inside the setting.

Four remarks of the range have no statement of their own in this file. Line 6863
(`fig:stage2-spaced`): "in every case the linkage (thick blue) gains one path in the cluster of each
vertex of `X` and loses one in the cluster of each vertex of `Y`" describes the construction
(`lem_spaced_routing.step_X_succ` adds the path `T^*` that starts at `x_{k+1}`;
`lem_spaced_routing.step_reverse` does the same for `Y` in the reversed base path).

The other three say that something can happen: line 7109 (`fig:stage2-close-rows`, "a row can meet its
own auxiliary paths ..., so `W_R` can repeat a vertex"), line 7110 ("Outside `D₀[I]`, a row can also
meet the auxiliary paths of other rows") and the second half of line 7119 ("a cut need not separate the
clusters on the two sides of an index"). These possibility remarks are claims of the paper, and they are
proved, but by explicit instances in `Paper.Checks`, outside `Paper.Statements`: each instance lives in
the explicit Stage 2 setting `Paper.Checks.Stage2aSetting` (`w = 1`, `ℓ = 2`, with the explicit
thresholds of `def:closing-params`), a module of `Paper.Checks`, and the proof rule lets a proof in
`Paper.Proofs` use only Mathlib, `Paper.Defs`, `Paper.Lib` and its hypotheses, so no proof can import
that setting. The three remarks are therefore not among the claims composed in `Paper.Main`. The
instances:
* line 7109 is `Paper.Checks.fig_stage2_close_rows_repeat`, a return walk `W_R` that repeats a vertex;
* line 7110 is `Paper.Checks.fig_stage2_close_rows_other`, an instance of the hypotheses of
  `lem_close_rows.step_congestion` in which a row meets the auxiliary path of another row outside
  `D₀[I]`, so that a vertex lies on two walks `W_R`;
* the second half of line 7119 is `Paper.Checks.sec_stage2_cuts_not_separating`, a cut at which every
  row is simple and which splits a cluster, so that for no index `m` do the clusters `S_i`, `i ≤ m`,
  avoid `Bef(Ω)` while the clusters `S_i`, `i > m`, lie in it.

The first half of line 7119, "Every row is simple at a cut", is not a possibility remark but a universal
claim: it restates `lem:order-at-cut`(iii) (line 4254), the claim `lem_order_at_cut.iii` of
`Paper.Statements.Time`, for `G = D₀` and the rows `𝓡` as the linkage (a cut of the setting,
`Stage2Rows.Cut Ω`, is by definition `IsCut τ.R τ.D0 Ω`). Line 7135 recalls the same fact with a
reference to that item. Neither sentence has a statement of its own; `lem_order_at_cut.iii` carries
their content.

No statement assumes or claims the properties that the possibility remarks say can fail:
`lem_close_rows.step_congestion` uses only that every vertex lies on at most one row and on at most one
auxiliary path, and the definition of a slice (`Stage2Rows.IsSlice`) bounds the clusters on the wrong
side by (S1) and (S2).
-/

namespace Paper.Statements

open Paper.Defs

/-! ## `thm:closing` and its last assertion -/

/-- `thm:closing` (lines 6522-6526), orders of magnitude: "let `r₂ = r₂(w,ℓ)`, `w₂' = w₂'(w,ℓ)`, and
`ℓ₂' = ℓ₂'(w,ℓ)` be the positive integers of `def:closing-params`, for which
`r₂ = Θ(w^{20}ℓ^{20})`, `w₂' = Θ(w^{29}ℓ^{30})`, `ℓ₂' = Θ(w^{23}ℓ^{24})` (with absolute constants, for
all integers `w ≥ 1` and `ℓ ≥ 2`, as shown in `rem:closing-size`)."

Reading: `Θ` with absolute constants: there are reals `0 < c ≤ C` (written `0 < c`, `0 < C`) with
`c·w^a ℓ^b ≤ value ≤ C·w^a ℓ^b` for all integers `w ≥ 1`, `ℓ ≥ 2`. Positivity and integrality are the
claim `sec_stage2_params.thresholds_pos_int`. -/
def thm_closing.sizes : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      c * (w : ℝ) ^ 20 * (ℓ : ℝ) ^ 20 ≤ closingR2 w ℓ ∧
        closingR2 w ℓ ≤ C * (w : ℝ) ^ 20 * (ℓ : ℝ) ^ 20) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      c * (w : ℝ) ^ 29 * (ℓ : ℝ) ^ 30 ≤ closingW2 w ℓ ∧
        closingW2 w ℓ ≤ C * (w : ℝ) ^ 29 * (ℓ : ℝ) ^ 30) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      c * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24 ≤ closingEll2 w ℓ ∧
        closingEll2 w ℓ ≤ C * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24)

/-- `thm:closing` (lines 6521-6528), first assertion (Stage 2, full version): "Let `w ≥ 1` and `ℓ ≥ 2`
be integers, and let `r₂ = r₂(w,ℓ)`, `w₂' = w₂'(w,ℓ)`, and `ℓ₂' = ℓ₂'(w,ℓ)` be the positive integers of
`def:closing-params` ... Let `(𝓢,𝓟)` be a path of well-linked sets of width `w' ≥ w₂'` and length
`ℓ' ≥ ℓ₂'` in `D`, with clusters `S₀, …, S_ℓ'` and linkages `𝓟₀, …, 𝓟_{ℓ'-1}`. If `𝓚` is a
`B(S_ℓ')`-`A(S₀)`-linkage of order at least `r₂` in `D`, then `D((𝓢,𝓟) ∪ 𝓚)` contains a cycle of
well-linked sets of width `w` and length `ℓ`."

Readings: "`D((𝓢,𝓟) ∪ 𝓚)` contains a cycle of well-linked sets" means that the digraph
`D((𝓢,𝓟) ∪ 𝓚) = linkUnion 𝓚 (p.part 0 ℓ')` has a cycle of well-linked sets (`HasWLCycle`), that is,
one whose clusters and linkages lie in that union. "Order at least `r₂`" is `|𝓚| ≥ r₂`; the
comparisons with the real thresholds are taken in `ℝ`. -/
def thm_closing : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (w' ℓ' : ℕ), IsWLPath D p w' 0 ℓ' →
      closingW2 w ℓ ≤ (w' : ℝ) → closingEll2 w ℓ ≤ (ℓ' : ℝ) →
      ∀ K : Finset (List V), IsXYLinkage D (p.B ℓ') (p.A 0) K → closingR2 w ℓ ≤ (K.card : ℝ) →
        HasWLCycle (linkUnion K (p.part 0 ℓ')) w ℓ

/-- `thm:closing` (line 6529), second assertion: "In particular, if `(𝓢,𝓟)` is good, then `D`
contains a cycle of well-linked sets of width `w` and length `ℓ`." With the hypotheses of the first
assertion on `w`, `ℓ`, `w'`, `ℓ'` (the linkage `𝓚` is not assumed); "good" is `IsGoodWLPath`
(`B(S_ℓ')` well-linked to `A(S₀)` in `D`). -/
def thm_closing.good : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (w' ℓ' : ℕ), IsGoodWLPath D p w' 0 ℓ' →
      closingW2 w ℓ ≤ (w' : ℝ) → closingEll2 w ℓ ≤ (ℓ' : ℝ) → HasWLCycle D w ℓ

/-- Proof of the last assertion of `thm:closing` (lines 6535-6537): "if `(𝓢,𝓟)` is good, then
`B(S_ℓ')` is well-linked to `A(S₀)` in `D`. Since each of these two sets has `w'` vertices, and since
`w' ≥ w₂' ≥ r₂` (see `sec:stage2-check` for `w₂' ≥ r₂`), the digraph `D` contains a
`B(S_ℓ')`-`A(S₀)`-linkage `𝓚` of order `r₂`." -/
def thm_closing.step_good_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (w' ℓ' : ℕ), IsGoodWLPath D p w' 0 ℓ' →
      closingW2 w ℓ ≤ (w' : ℝ) → closingEll2 w ℓ ≤ (ℓ' : ℝ) →
      ∃ K : Finset (List V), IsXYLinkage D (p.B ℓ') (p.A 0) K ∧ (K.card : ℝ) = closingR2 w ℓ

/-- Proof of the last assertion of `thm:closing` (lines 6538-6539): "We apply the first assertion to
`(𝓢,𝓟)` and `𝓚`, and we obtain the required cycle in `D((𝓢,𝓟) ∪ 𝓚) ⊆ D`." The step formalized: a cycle
of well-linked sets in the digraph `D((𝓢,𝓟) ∪ 𝓚)` (for a path of well-linked sets and a linkage of
`D`) is one in `D`. This uses tacitly that a cycle of well-linked sets in a subgraph is one in `D` (the
analogue for cycles of `obs:wl-basic`(iii)). -/
def thm_closing.step_apply : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ) (p : WLData V) (w' ℓ' : ℕ)
    (K : Finset (List V)), IsWLPath D p w' 0 ℓ' → IsXYLinkage D (p.B ℓ') (p.A 0) K →
      HasWLCycle (linkUnion K (p.part 0 ℓ')) w ℓ → HasWLCycle D w ℓ

/-! ## Parameters and setting (`sec:stage2-params`) -/

/-- `sec:stage2-params` (line 6552): "A window (see `def:layout`) consists of `h₀` bands of `ℓ` cluster
indices, each followed by an unused index, so it has `g = h₀L` indices, where `L = ℓ+1`."

Formalization: the sentence is a sketch of `def:layout` (lines 7389-7391), which `Paper.Defs.Stage2b`
formalizes (`LayoutParams`, `Stage2Setting.layout`; the caption claim of `fig:stage2-layout` is
`fig_stage2_layout.window_bands`). Here the count is stated for `h₀`, `ℓ`, `g` of `def:closing-params`
and for a window placed anywhere: for every `a`, the `h₀` consecutive blocks `p = 1, …, h₀`, each made of
the band `[a+(p-1)L+1, a+(p-1)L+ℓ]` of `ℓ` indices followed by the unused index `a+pL`, together form
the interval `[a+1, a+g]`, which has `g` indices. For `w ≥ 1`, `ℓ ≥ 2`, as in `def:closing-params`. -/
def sec_stage2_params.roles_window : Prop :=
  ∀ w ℓ a : ℕ, 1 ≤ w → 2 ≤ ℓ →
    (Finset.Icc 1 (closingH0 w ℓ)).biUnion
        (fun p => Finset.Icc (a + (p - 1) * (ℓ + 1) + 1) (a + (p - 1) * (ℓ + 1) + ℓ) ∪
          {a + p * (ℓ + 1)}) = Finset.Icc (a + 1) (a + closingG w ℓ) ∧
      (Finset.Icc (a + 1) (a + closingG w ℓ)).card = closingG w ℓ

/-- `def:closing-params` (line 6571): "`h₀ = n₁/(4w₀) = 2^{10} w^2 L^2`". The value `closingH0` is
defined by the second expression; this claim is the equality with the first one (real division), for
`w ≥ 1` and `ℓ ≥ 2` as in the definition. -/
def def_closing_params.h0_eq : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    (closingN1 w ℓ : ℝ) / (4 * (closingW0 w : ℝ)) = (closingH0 w ℓ : ℝ)

/-- `def:closing-params` (line 6563), tacit, checked in `sec:stage2-check` (lines 8000-8002): the
parameters of (eq:dense-params) and (eq:gamma) are defined "at `(w₀,L,δ)`", that is, `w₀ ≥ 1` and
`L ≥ 3` are integers and `δ > 0` with `1/δ` an integer (`IsDensDelta`, line 4830). -/
def def_closing_params.dense_applicable : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    1 ≤ closingW0 w ∧ 3 ≤ closingL ℓ ∧ IsDensDelta (closingDelta w ℓ)

/-- `sec:stage2-params` (line 6576): "The closing thresholds are positive integer-valued polynomials in
`w` and `ℓ`". Polynomial part: there are polynomials with integer coefficients in two variables (`w`
is variable `0`, `ℓ` is variable `1`) whose values at all integers `w ≥ 1`, `ℓ ≥ 2` are `r₂`, `w₂'`,
`ℓ₂'`. (The integrality and positivity of the values is `sec_stage2_params.thresholds_pos_int`.)

Reading: "integer-valued polynomial" can also mean a polynomial with rational coefficients that takes
integer values; the formalization asks for integer coefficients, which implies that reading. The text
settles it: the check in `sec:stage2-check` (lines 8015-8016) says that each threshold "is obtained from
`w`, `ℓ` (with `L = ℓ+1`), and positive integer constants by sums and products. Hence, all of them are
polynomials in `w` and `ℓ` whose values at integers `w ≥ 1` and `ℓ ≥ 2` are positive integers", that is,
polynomials with (positive) integer coefficients. -/
def sec_stage2_params.thresholds_poly : Prop :=
  (∃ P : MvPolynomial (Fin 2) ℤ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      ((MvPolynomial.eval ![(w : ℤ), (ℓ : ℤ)] P : ℤ) : ℝ) = closingR2 w ℓ) ∧
  (∃ P : MvPolynomial (Fin 2) ℤ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      ((MvPolynomial.eval ![(w : ℤ), (ℓ : ℤ)] P : ℤ) : ℝ) = closingW2 w ℓ) ∧
  (∃ P : MvPolynomial (Fin 2) ℤ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      ((MvPolynomial.eval ![(w : ℤ), (ℓ : ℤ)] P : ℤ) : ℝ) = closingEll2 w ℓ)

/-- `sec:stage2-params` (line 6576) and `thm:closing` ("the positive integers of
`def:closing-params`"): for all integers `w ≥ 1` and `ℓ ≥ 2`, the closing thresholds `r₂`, `w₂'`, `ℓ₂'`
are positive integers. -/
def sec_stage2_params.thresholds_pos_int : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    (∃ n : ℕ, 0 < n ∧ closingR2 w ℓ = n) ∧ (∃ n : ℕ, 0 < n ∧ closingW2 w ℓ = n) ∧
      (∃ n : ℕ, 0 < n ∧ closingEll2 w ℓ = n)

/-- `sec:stage2-params` (line 6576): "and `r₂ ≤ w₂'`". -/
def sec_stage2_params.r2_le_w2 : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → closingR2 w ℓ ≤ closingW2 w ℓ

/-- `sec:stage2-params` (lines 6583-6585), well-definedness of the setting: "Let ...
`𝓡₀ ⊆ 𝓚` with `|𝓡₀| = r` ... where `𝓡₀` is chosen arbitrarily." Under the hypotheses of the first
assertion of `thm:closing`, such an `𝓡₀` exists, so the setting (`Stage2Setting`) can be formed with the
given `D`, `w`, `ℓ`, base path, `w'`, `ℓ'` and `𝓚`. -/
def sec_stage2_params.setting_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (w' ℓ' : ℕ), IsWLPath D p w' 0 ℓ' →
      closingW2 w ℓ ≤ (w' : ℝ) → closingEll2 w ℓ ≤ (ℓ' : ℝ) →
      ∀ K : Finset (List V), IsXYLinkage D (p.B ℓ') (p.A 0) K → closingR2 w ℓ ≤ (K.card : ℝ) →
        ∃ σ : Stage2Setting V, σ.D = D ∧ σ.w = w ∧ σ.ℓ = ℓ ∧ σ.base = p ∧ σ.w' = w' ∧
          σ.ℓ' = ℓ' ∧ σ.K = K

/-- `sec:stage2-params` (line 6584, "`r = r₂`") and `def:closing-params` (lines 6571-6572): in the
setting, the natural numbers `r = |𝓡₀|`, `s = (2r+1)ℓ+4` and `b = 4r+4m₁` (`Stage2Setting.r`, `.s`,
`.b`) are the parameters `r₂`, `s`, `b` of `def:closing-params`. -/
def sec_stage2_params.setting_values : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    (σ.r : ℝ) = closingR2 σ.w σ.ℓ ∧ (σ.s : ℝ) = closingS σ.w σ.ℓ ∧ (σ.b : ℝ) = closingB σ.w σ.ℓ

/-- `sec:stage2-params` (line 6589): "Since `D̄ ⊆ D((𝓢,𝓟) ∪ 𝓚)`, `thm:closing` is proved as soon as one
of the following lemmas provides a cycle". Formalization: a cycle (of well-linked sets of width `w` and
length `ℓ` in `D̄`) is a cycle of well-linked sets in `D((𝓢,𝓟) ∪ 𝓚)`, the conclusion of `thm:closing`
(tacitly, a cycle of well-linked sets in a subgraph is one in the larger digraph). -/
def sec_stage2_params.reduction : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    σ.HasCycle → HasWLCycle (linkUnion σ.K (σ.base.part 0 σ.ℓ')) σ.w σ.ℓ

/-- `eq:stage2-reserves` (line 6593), first inequality: "`3w ≤ r`" (with `r = r₂`), for all integers
`w ≥ 1`, `ℓ ≥ 2`. -/
def eq_stage2_reserves.r_ge_3w : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → (3 * w : ℝ) ≤ closingR2 w ℓ

/-- `eq:stage2-reserves` (line 6593): "`r < h`" (with `r = r₂`, `h = w₂'`). -/
def eq_stage2_reserves.r_lt_h : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → closingR2 w ℓ < closingW2 w ℓ

/-- `eq:stage2-reserves` (line 6593): "`h ≤ w'`" (with `h = w₂'`), in the setting (this is the
hypothesis `w' ≥ w₂'` of `thm:closing`, line 8041). -/
def eq_stage2_reserves.h_le_wp : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V), closingW2 σ.w σ.ℓ ≤ (σ.w' : ℝ)

/-- `eq:stage2-reserves` (line 6593): "`n_* ≥ n₁ + 3w(P+2) + 36w^2`". -/
def eq_stage2_reserves.nstar_ge : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    (closingN1 w ℓ : ℝ) + 3 * w * ((closingP w ℓ : ℝ) + 2) + 36 * (w : ℝ) ^ 2 ≤ closingNStar w ℓ

/-- `eq:stage2-reserves` (line 6593): "`γ ≥ 2n₁`". -/
def eq_stage2_reserves.gamma_ge : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → 2 * (closingN1 w ℓ : ℝ) ≤ closingGamma w ℓ

/-- `eq:stage2-more` (line 6597): "`h - 4r ≥ γr`" (with `h = w₂'`, `r = r₂`; real subtraction). -/
def eq_stage2_more.h_sub : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → closingGamma w ℓ * closingR2 w ℓ ≤ closingW2 w ℓ - 4 * closingR2 w ℓ

/-- `eq:stage2-more` (line 6597): "`P ≥ 1`". -/
def eq_stage2_more.P_pos : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → 1 ≤ closingP w ℓ

/-- `eq:stage2-more` (line 6597): "`h₀ ≥ 6w`". -/
def eq_stage2_more.h0_ge : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → 6 * w ≤ closingH0 w ℓ

/-- `eq:stage2-more` (line 6597): "`bg ≥ 2r`" (with `r = r₂`). -/
def eq_stage2_more.bg_ge : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → 2 * closingR2 w ℓ ≤ closingB w ℓ * closingG w ℓ

/-- `eq:stage2-more` (line 6598): "`ℓ' ≥ ℓ₂'`", in the setting (the hypothesis of `thm:closing`). -/
def eq_stage2_more.ell_ge : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V), closingEll2 σ.w σ.ℓ ≤ (σ.ℓ' : ℝ)

/-- `eq:stage2-more` (line 6598): "`ℓ₂' > (P+2)bg + (P+1)s`". -/
def eq_stage2_more.ell2_gt : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ + ((closingP w ℓ : ℝ) + 1) * closingS w ℓ <
      closingEll2 w ℓ

/-- `eq:stage2-more` (line 6598): "`ℓ' > 2r`", in the setting (with `r = r₂`). -/
def eq_stage2_more.ell_gt_2r : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V), 2 * closingR2 σ.w σ.ℓ < (σ.ℓ' : ℝ)

/-- `eq:stage2-hole-reserves` (line 6604): "`n₁ = 4w₀h₀`". -/
def eq_stage2_hole_reserves.n1_eq : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → closingN1 w ℓ = 4 * closingW0 w * closingH0 w ℓ

/-- `eq:stage2-hole-reserves` (line 6605): "`m₁ > 2(w₀-1)n₁^2/h₀`" (real arithmetic). -/
def eq_stage2_hole_reserves.m1_gt : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    2 * ((closingW0 w : ℝ) - 1) * (closingN1 w ℓ : ℝ) ^ 2 / (closingH0 w ℓ : ℝ) < closingM1 w ℓ

/-- `eq:stage2-hole-reserves` (line 6606): "`K₂ > 16w₀L`". -/
def eq_stage2_hole_reserves.K2_gt : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → 16 * closingW0 w * closingL ℓ < closingK2 w ℓ

/-- `eq:stage2-hole-reserves` (line 6606): "`h₀ > 32w₀^2L^2`". -/
def eq_stage2_hole_reserves.h0_gt : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → 32 * closingW0 w ^ 2 * closingL ℓ ^ 2 < closingH0 w ℓ

/-! ## The base path (`sec:stage2-base`): normal form -/

/-- Lines 6626-6627: "Note that every vertex of `D₀` belongs to exactly one cluster, since the clusters
are disjoint and every joining path is a single arc. Hence, `f` is well defined." For every path of
well-linked sets in normal form (clusters `S₀, …, S_len`, any width `ŵ`): every vertex of the union
`D₀` lies in exactly one cluster, and its index `nfIndex` is the index of that cluster. -/
def sec_stage2_base.f_well_defined : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ v ∈ (p.part 0 len).verts, (∃! i, i ≤ len ∧ v ∈ (p.S i).verts) ∧
      ∀ i, i ≤ len → v ∈ (p.S i).verts → nfIndex p len v = i

/-- Line 6630: "Each joining linkage `𝓟_i` is a `B(S_i)`-`A(S_{i+1})`-linkage of order
`|B(S_i)| = |A(S_{i+1})|`, so each vertex of `B(S_i)` starts exactly one arc of `𝓟_i`, and each vertex
of `A(S_{i+1})` ends exactly one, by `obs:full-linkage`." For a path in normal form; "an arc of `𝓟_i`"
is a path `[u, v]` of `𝓟_i` (a single arc). -/
def sec_stage2_base.joining_arcs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len → ∀ i, i < len →
      (p.P i).card = (p.B i).card ∧ (p.B i).card = (p.A (i + 1)).card ∧
      (∀ u ∈ p.B i, ∃! v, [u, v] ∈ p.P i) ∧ (∀ v ∈ p.A (i + 1), ∃! u, [u, v] ∈ p.P i)

/-- Lines 6631-6638: "Since every arc `(u,v)` of `D₀` lies in a cluster or in a joining linkage, we
have `f(v) = f(u)`, or `f(v) = f(u)+1`, `(u,v) ∈ 𝓟_{f(u)}`, with `u ∈ B(S_{f(u)})` and
`v ∈ A(S_{f(u)+1})` in the latter case." Reading: "`(u,v) ∈ 𝓟_{f(u)}`" says that the single-arc path
`[u, v]` belongs to `𝓟_{f(u)}`. -/
def sec_stage2_base.arc_index : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ u v : V, (u, v) ∈ (p.part 0 len).arcs →
      nfIndex p len v = nfIndex p len u ∨
        (nfIndex p len v = nfIndex p len u + 1 ∧ [u, v] ∈ p.P (nfIndex p len u) ∧
          u ∈ p.B (nfIndex p len u) ∧ v ∈ p.A (nfIndex p len u + 1))

/-- `eq:stage2-monotone` (lines 6639-6642): "Consequently, along every path `Q` of `D₀`, `f` is
non-decreasing and increases by at most one at each arc." "A path of `D₀`" is a path of the digraph
`D₀`; "non-decreasing along `Q`" is `NondecAlong` (Section 3.1). -/
def eq_stage2_monotone : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ Q, IsPath (p.part 0 len) Q →
      NondecAlong (nfIndex p len) Q ∧ ∀ e ∈ listArcs Q, nfIndex p len e.2 ≤ nfIndex p len e.1 + 1

/-- Line 6643: "Thus, `f(V(Q))` is an interval." For every path `Q` of `D₀`, the set of indices of its
vertices is a (non-empty) integer interval `[i, j]`. -/
def sec_stage2_base.image_interval : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ Q, IsPath (p.part 0 len) Q → ∃ i j, i ≤ j ∧ Q.toFinset.image (nfIndex p len) = Finset.Icc i j

/-- Line 6644: "Moreover, we have `V(D₀[I]) = ⋃_{i ∈ I} V(S_i)`" for every interval
`I = [i,j] ⊆ [0, len]` (non-empty). -/
def sec_stage2_base.part_vertices : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i j, i ≤ j → j ≤ len → (p.part i j).verts = (Finset.Icc i j).biUnion (fun k => (p.S k).verts)

/-- Line 6644: "and hence parts with disjoint index intervals are disjoint." -/
def sec_stage2_base.part_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i j i' j', i ≤ j → j ≤ len → i' ≤ j' → j' ≤ len →
      Disjoint (Finset.Icc i j) (Finset.Icc i' j') → VDisjoint (p.part i j) (p.part i' j')

/-- Line 6645: "Every part is again the union of a path of well-linked sets in normal form, by
`obs:wl-basic`(ii)." The part `D₀[i,j]` is the union of the path from `S_i` to `S_j` (clusters
`S_i, …, S_j`, linkages `𝓟_i, …, 𝓟_{j-1}`, shifted numbering), which is a path of well-linked sets of
the same width in normal form. -/
def sec_stage2_base.part_normal_form : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i j, i ≤ j → j ≤ len → IsWLPath D p ŵ i j ∧ IsNormalForm p i j

/-- `fig:stage2-normal`, caption (lines 6672-6675): "A path of well-linked sets in normal form, with
clusters `S₀, …, S₄`. ... Every vertex has an index, shown above its cluster, and only the arcs of the
linkages (the arrows between consecutive clusters) increase it. The vertices `x`, `y`, and `z` (in red)
form a spaced set." Formalization for every path in normal form with clusters `S₀, …, S₄` (any width):
an arc of `D₀` that changes the index is an arc of a joining linkage; and vertices `x ∈ V(S₀)`,
`y ∈ V(S₂)`, `z ∈ V(S₄)` (their clusters in the drawing) form a spaced set. -/
def fig_stage2_normal.caption : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ : ℕ),
    IsWLPath D p ŵ 0 4 → IsNormalForm p 0 4 →
    (∀ u v : V, (u, v) ∈ (p.part 0 4).arcs → nfIndex p 4 u ≠ nfIndex p 4 v → ∃ i < 4, [u, v] ∈ p.P i) ∧
    ∀ x y z : V, x ∈ (p.S 0).verts → y ∈ (p.S 2).verts → z ∈ (p.S 4).verts → IsSpaced p 4 {x, y, z}

/-- `lem:normalize` (lines 6681-6687): "Let `(𝓢,𝓟)` be a path of well-linked sets of width `ŵ` and
length `p` in `D`, with clusters `S₀, …, S_p` and linkages `𝓟₀, …, 𝓟_{p-1}`. Then `D` contains a path of
well-linked sets `(𝓢',𝓟')` in normal form, of width `ŵ` and length `p`, with clusters `S'₀, …, S'_p`
and linkages `𝓟'₀, …, 𝓟'_{p-1}`, such that `A(S'₀) = A(S₀)`, `B(S'_p) = B(S_p)`,
`D(𝓢',𝓟') ⊆ D(𝓢,𝓟)`."

Reading: the lemma uses its own letters `ŵ`, `p` and does not refer to the setting of the section, so
it is stated for every digraph and every path of well-linked sets (the length is `len` here). -/
def lem_normalize : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len →
    ∃ p' : WLData V, IsWLPath D p' ŵ 0 len ∧ IsNormalForm p' 0 len ∧ p'.A 0 = p.A 0 ∧
      p'.B len = p.B len ∧ (p'.part 0 len).IsSubgraph (p.part 0 len)

/-- Proof of `lem:normalize` (line 6693): "For every `Q ∈ 𝓟_i`, let `α_Q` be its second vertex, which
exists because the ends of `Q` lie in distinct clusters." Every joining path has at least two
vertices. -/
def lem_normalize.alpha_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → ∀ i, i < len → ∀ Q ∈ p.P i, 2 ≤ Q.length

/-- Proof of `lem:normalize` (lines 6695-6700): "let `G₀ = S₀` ... `G_i = S_i ∪ ⋃_{Q ∈ 𝓟_{i-1}}
Q[α_Q, en(Q)]` ... The digraphs `G_i` are pairwise disjoint, since the clusters are pairwise disjoint,
the linkages are pairwise disjoint, and every path of `𝓟_{i-1}` meets the clusters only in its ends, by
`obs:wl-basic`(i)." (`normG`.) -/
def lem_normalize.G_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len →
    ∀ i j, i ≤ len → j ≤ len → i ≠ j → VDisjoint (normG p i) (normG p j)

/-- Proof of `lem:normalize` (line 6701): "Moreover, `|A'_i| = ŵ`, since `A'₀ = A(S₀)` and the paths of
each `𝓟_{i-1}` are disjoint." (`normA`.) -/
def lem_normalize.A_card : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → ∀ i, i ≤ len → (normA p i).card = ŵ

/-- Proof of `lem:normalize` (line 6702): "Furthermore, `A'_i` is disjoint from `B(S_i)`, since each
vertex of `A'_i` is an inner vertex of a path of `𝓟_{i-1}` or a vertex of `A(S_i)`." -/
def lem_normalize.A_disj_B : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → ∀ i, i ≤ len → Disjoint (normA p i) (p.B i)

/-- Proof of `lem:normalize` (lines 6703-6704): "Finally, `A'_i` is well-linked to `B(S_i)` in `G_i`.
For `i = 0`, this holds by assumption, and otherwise we obtain it by prepending the tails of the paths
of `𝓟_{i-1}` to the linkages in `S_i`." -/
def lem_normalize.A_wl_G : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → ∀ i, i ≤ len → WellLinkedTo (normG p i) (normA p i) (p.B i)

/-- Proof of `lem:normalize` (lines 6706-6707): "Let `S'_i` be the union of all `A'_i`-`B(S_i)`-paths in
`G_i`, with `A'_i` and `B(S_i)` as its interfaces. Since the width is positive, `S'_i` contains both
interfaces." (`normS`.) -/
def lem_normalize.S_contains_interfaces : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → ∀ i, i ≤ len →
      normA p i ⊆ (normS p i).verts ∧ p.B i ⊆ (normS p i).verts

/-- Proof of `lem:normalize` (line 6708): "Moreover, as `S'_i` contains every linkage of `G_i` from a
subset of `A'_i` to a subset of `B(S_i)`, we conclude that `A'_i` is still well-linked to `B(S_i)` in
`S'_i`." -/
def lem_normalize.S_wl : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → ∀ i, i ≤ len → WellLinkedTo (normS p i) (normA p i) (p.B i)

/-- Proof of `lem:normalize` (line 6709): "By construction, every vertex of `S'_i` lies on an
`A'_i`-`B(S_i)`-path in `S'_i`, and hence the new path of well-linked sets is strict." (The new data
`normData p`, with clusters `S'_i` and interfaces `A'_i`, `B(S_i)`.) -/
def lem_normalize.strict : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsStrict (normData p) 0 len

/-- Proof of `lem:normalize` (lines 6710-6711): "The retained first arcs are pairwise disjoint, and they
meet the new clusters only in their prescribed ends. Hence, `(𝓢',𝓟')` is a path of well-linked sets in
normal form, of width `ŵ` and length `p`, with `A(S'₀) = A(S₀)`, `B(S'_p) = B(S_p)`, and
`D(𝓢',𝓟') ⊆ D(𝓢,𝓟)`, as required." Here `(𝓢',𝓟') = normData p`, whose linkages are
`𝓟'_i = {Q[st(Q), α_Q] | Q ∈ 𝓟_i}`. -/
def lem_normalize.arcs_ok : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len →
    IsWLPath D (normData p) ŵ 0 len ∧ IsNormalForm (normData p) 0 len ∧
      (normData p).A 0 = p.A 0 ∧ (normData p).B len = p.B len ∧
      ((normData p).part 0 len).IsSubgraph (p.part 0 len)

/-- Lines 6714-6716: "we apply `lem:normalize` to the base path and replace it by the path in normal
form that the lemma provides." Well-definedness of the replacement: every setting extends to a setting
with a normalized base path (`Stage2Normal`). -/
def sec_stage2_base.normalize_base : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    ∃ τ : Stage2Normal V, τ.toStage2Setting = σ

/-- Lines 6717-6718: "The width `w'`, the length `ℓ'`, and the sets `A(S₀)` and `B(S_ℓ')` do not change,
so `𝓡₀` is still a `B(S_ℓ')`-`A(S₀)`-linkage of order `r`. Moreover, the union `D₀` of the new base path
is a subgraph of the union of the old one, and hence `D(𝓡₀ ∪ D₀) ⊆ D̄`." -/
def sec_stage2_base.normalized_base_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V),
    IsXYLinkage τ.D (τ.nf.B τ.ℓ') (τ.nf.A 0) τ.R0 ∧ τ.R0.card = τ.r ∧
      (linkUnion τ.R0 τ.D0).IsSubgraph τ.Dbar

/-! ## Spaced sets: `lem:spaced-routing` -/

/-- `lem:spaced-routing` (lines 6723-6726): "Let `1 ≤ q ≤ w'`, and let `X, Y ⊆ V(D₀)` be spaced sets with
`|X| = |Y| = q` and `f(x) ≤ f(y)-2` for all `x ∈ X` and `y ∈ Y`. Then `D₀[min f(X), max f(Y)]` contains an
`X`-`Y`-linkage of order `q`." In the setting with the normalized base path. Readings:
`f(x) ≤ f(y)-2` is written `f(x)+2 ≤ f(y)` (no truncated subtraction); "contains" means a linkage of the
digraph `D₀[min f(X), max f(Y)]`. -/
def lem_spaced_routing : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (q : ℕ) (X Y : Finset V),
    1 ≤ q → q ≤ τ.w' → τ.Spaced X → τ.Spaced Y → X.card = q → Y.card = q →
    (∀ x ∈ X, ∀ y ∈ Y, τ.f x + 2 ≤ τ.f y) →
    ∃ L, IsXYLinkage (τ.nf.part (τ.minIdx X) (τ.maxIdx Y)) X Y L ∧ L.card = q

/-- Proof of `lem:spaced-routing`, fact (a) (lines 6870-6871): "Let `e ∈ [0,ℓ']`, let `v ∈ V(S_e)`, and
let `t` be an integer with `0 ≤ t < w'`. Then `S_e` contains a linkage of order `t+1` to `B(S_e)` whose
starts are `v` and `t` vertices of `A(S_e) ∖ {v}`."

Reading (lines 6905-6906: "facts (a) and (b), and with them the construction above, use only that the
base path is in normal form and has width `w'`"): stated for every path of well-linked sets in normal
form, of any width `ŵ` (the paper's `w'`) and length `len` (the paper's `ℓ'`), since the proof applies it
also to the reversed base path. "Starts are `v` and `t` vertices of `A(S_e) ∖ {v}`": the set of starts is
`{v} ∪ T` with `T ⊆ A(S_e) ∖ {v}`, `|T| = t`. -/
def lem_spaced_routing.fact_a : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ (e : ℕ) (v : V) (t : ℕ), e ≤ len → v ∈ (p.S e).verts → t < ŵ →
      ∃ (T : Finset V) (L : Finset (List V)), T ⊆ (p.A e).erase v ∧ T.card = t ∧
        IsXYLinkage (p.S e) (insert v T) (p.B e) L ∧ L.card = t + 1 ∧ starts L = insert v T

/-- Proof of fact (a) (line 6876): "by strictness, `v` lies on an `A(S_e)`-`B(S_e)`-path `Q` in `S_e`,
and so `{Q[v, en(Q)]}` is a `{v}`-`{en(Q)}`-linkage of order `1` in `S_e`." (General normal-form path, as
for fact (a).) -/
def lem_spaced_routing.fact_a.step_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ (e : ℕ) (v : V), e ≤ len → v ∈ (p.S e).verts →
      ∃ (Q : List V) (y : V), IsPath (p.S e) Q ∧ IsXYPath (p.A e) (p.B e) Q ∧ v ∈ Q ∧ EndsAt Q y ∧
        IsXYLinkage (p.S e) {v} {y} {subpath Q v y}

/-- Proof of fact (a) (line 6877): "Moreover, `S_e` contains an `A(S_e)`-`B(S_e)`-linkage of order `w'`,
since `A(S_e)` is well-linked to `B(S_e)` in `S_e`." -/
def lem_spaced_routing.fact_a.step_full : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ e, e ≤ len → ∃ L, IsXYLinkage (p.S e) (p.A e) (p.B e) L ∧ L.card = ŵ

/-- Proof of fact (a) (lines 6878-6879): "We apply `prop:pym` in `S_e` with `X₁ = {v}`, `Y₁ = {en(Q)}`,
`X₂ = A(S_e)`, and `Y₂ = B(S_e)`. Since `Y₁ ⊆ Y₂`, the proposition gives us a set `A'` with
`v ∈ A' ⊆ A(S_e) ∪ {v}` and an `A'`-`B(S_e)`-linkage of order `|A'| = w'` in `S_e`." -/
def lem_spaced_routing.fact_a.step_pym : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ (e : ℕ) (v y : V), e ≤ len → v ∈ (p.S e).verts → y ∈ p.B e →
    ∀ L₁, IsXYLinkage (p.S e) {v} {y} L₁ → L₁.card = 1 →
    ∀ L₂, IsXYLinkage (p.S e) (p.A e) (p.B e) L₂ → L₂.card = ŵ →
      ∃ (A' : Finset V) (L : Finset (List V)), v ∈ A' ∧ A' ⊆ insert v (p.A e) ∧
        IsXYLinkage (p.S e) A' (p.B e) L ∧ L.card = A'.card ∧ A'.card = ŵ

/-- Proof of fact (a) (lines 6880-6881): "By `obs:full-linkage`, one path of this linkage starts at `v`,
and its other `w'-1` paths start in `A' ∖ {v} ⊆ A(S_e) ∖ {v}`. Since `t < w'`, we may keep `t` of these
other paths together with the path that starts at `v`, and we obtain a linkage of order `t+1` to
`B(S_e)` whose starts are `v` and `t` vertices of `A(S_e) ∖ {v}`, as claimed." -/
def lem_spaced_routing.fact_a.step_select : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ (e : ℕ) (v : V) (t : ℕ), e ≤ len → v ∈ (p.S e).verts → t < ŵ →
    ∀ (A' : Finset V) (L : Finset (List V)), v ∈ A' → A' ⊆ insert v (p.A e) →
      IsXYLinkage (p.S e) A' (p.B e) L → L.card = A'.card → A'.card = ŵ →
      ∃ (T : Finset V) (L' : Finset (List V)), T ⊆ (p.A e).erase v ∧ T.card = t ∧
        IsXYLinkage (p.S e) (insert v T) (p.B e) L' ∧ L'.card = t + 1 ∧ starts L' = insert v T

/-- Proof of `lem:spaced-routing`, fact (b) (lines 6872-6874): "Let `i₀ ≤ i` and `i+2 ≤ j ≤ j₀` be indices
in `[0,ℓ']`, and let `t ≥ 1`. Let `𝓛₁` be a linkage of order `t` in `D₀[i₀,i]` with `en(𝓛₁) ⊆ B(S_i)`,
and let `𝓛₂` be a linkage of order `t` in `D₀[j,j₀]` with `st(𝓛₂) ⊆ A(S_j)`. Then `D₀[i₀,j₀]` contains a
`st(𝓛₁)`-`en(𝓛₂)`-linkage of order `t` that meets `D₀[j,j₀]` only in `V(𝓛₂)`." For every path in normal
form (as fact (a)). "Meets `D₀[j,j₀]` only in `V(𝓛₂)`": every vertex of the new linkage that lies in
`D₀[j,j₀]` is a vertex of `𝓛₂`. -/
def lem_spaced_routing.fact_b : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i₀ i j j₀ t : ℕ, i₀ ≤ i → i + 2 ≤ j → j ≤ j₀ → j₀ ≤ len → 1 ≤ t →
    ∀ L₁ L₂ : Finset (List V), IsLinkage (p.part i₀ i) L₁ → L₁.card = t → ends L₁ ⊆ p.B i →
      IsLinkage (p.part j j₀) L₂ → L₂.card = t → starts L₂ ⊆ p.A j →
      ∃ L, IsXYLinkage (p.part i₀ j₀) (starts L₁) (ends L₂) L ∧ L.card = t ∧
        ∀ Q ∈ L, ∀ x ∈ Q, x ∈ (p.part j j₀).verts → x ∈ linkVerts L₂

/-- Proof of fact (b) (lines 6884-6886): "Let `𝓜₁ ⊆ 𝓟_i` consist of the arcs leaving `en(𝓛₁)`, and let
`𝓜₂ ⊆ 𝓟_{j-1}` consist of the arcs entering `st(𝓛₂)`. Since each vertex of `B(S_i)` starts exactly one
arc of `𝓟_i`, and each vertex of `A(S_j)` ends exactly one arc of `𝓟_{j-1}`, both `𝓜₁` and `𝓜₂` have
order `t`. Moreover, `st(𝓜₁) = en(𝓛₁)`, `en(𝓜₁) ⊆ A(S_{i+1})`, `st(𝓜₂) ⊆ B(S_{j-1})`, and
`en(𝓜₂) = st(𝓛₂)`." (In the situation of fact (b).) -/
def lem_spaced_routing.fact_b.step_M : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i₀ i j j₀ t : ℕ, i₀ ≤ i → i + 2 ≤ j → j ≤ j₀ → j₀ ≤ len → 1 ≤ t →
    ∀ L₁ L₂ : Finset (List V), IsLinkage (p.part i₀ i) L₁ → L₁.card = t → ends L₁ ⊆ p.B i →
      IsLinkage (p.part j j₀) L₂ → L₂.card = t → starts L₂ ⊆ p.A j →
      ∃ M₁ M₂ : Finset (List V), M₁ ⊆ p.P i ∧ M₂ ⊆ p.P (j - 1) ∧ M₁.card = t ∧ M₂.card = t ∧
        starts M₁ = ends L₁ ∧ ends M₁ ⊆ p.A (i + 1) ∧ starts M₂ ⊆ p.B (j - 1) ∧ ends M₂ = starts L₂

/-- Proof of fact (b) (line 6887): "Since `i+1 ≤ j-1`, by `lem:consecutive` there is an
`en(𝓜₁)`-`st(𝓜₂)`-linkage `𝓝` of order `t` in `D₀[i+1,j-1]`, and we have `st(𝓝) = en(𝓜₁)` and
`en(𝓝) = st(𝓜₂)` by `obs:full-linkage`." Formalization: for all `X ⊆ A(S_{i+1})`, `Y ⊆ B(S_{j-1})` with
`|X| = |Y| = t` (the roles of `en(𝓜₁)` and `st(𝓜₂)`). The letter `𝓝` is local here. -/
def lem_spaced_routing.fact_b.step_N : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i j t : ℕ, i + 2 ≤ j → j ≤ len →
    ∀ X Y : Finset V, X ⊆ p.A (i + 1) → Y ⊆ p.B (j - 1) → X.card = t → Y.card = t →
      ∃ N, IsXYLinkage (p.part (i + 1) (j - 1)) X Y N ∧ N.card = t ∧ starts N = X ∧ ends N = Y

/-- Proof of fact (b) (lines 6888-6889): "We apply `lem:s3-parts`(iii) to the intervals `[i₀,i]`,
`[i+1,j-1]`, and `[j,j₀]`, with the linkages `𝓛₁`, `𝓝`, and `𝓛₂` and the sublinkages `𝓜₁` and `𝓜₂`. The
resulting concatenation is a `st(𝓛₁)`-`en(𝓛₂)`-linkage of order `t` in `D₀[i₀,j₀]`, and each of its paths
meets `D₀[j,j₀]` exactly in its piece in `𝓛₂`, as claimed." The conclusion is that of fact (b). -/
def lem_spaced_routing.fact_b.step_concat : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ i₀ i j j₀ t : ℕ, i₀ ≤ i → i + 2 ≤ j → j ≤ j₀ → j₀ ≤ len → 1 ≤ t →
    ∀ L₁ M₁ N M₂ L₂ : Finset (List V),
      IsLinkage (p.part i₀ i) L₁ → L₁.card = t →
      M₁ ⊆ p.P i → starts M₁ = ends L₁ →
      IsLinkage (p.part (i + 1) (j - 1)) N → N.card = t → ends M₁ = starts N →
      M₂ ⊆ p.P (j - 1) → ends N = starts M₂ →
      IsLinkage (p.part j j₀) L₂ → L₂.card = t → ends M₂ = starts L₂ →
      ∃ L, IsXYLinkage (p.part i₀ j₀) (starts L₁) (ends L₂) L ∧ L.card = t ∧
        ∀ Q ∈ L, ∀ x ∈ Q, x ∈ (p.part j j₀).verts → x ∈ linkVerts L₂

/-- Proof of `lem:spaced-routing` (lines 6891-6900): "We write `X = {x₁, …, x_q}` with
`f(x₁) < ⋯ < f(x_q)`, and we let `e_k = f(x_k)`. Since `X` is spaced, we have `e_{k+1} ≥ e_k+2` for
`k < q`. By induction on `k ∈ [q]`, we construct a linkage `𝓧_k` of order `k` in `D₀[e₁,e_k]` from
`{x₁, …, x_k}` to a subset of `B(S_{e_k})`. ..." Formalization: the result of the induction, for every
spaced set (every prefix `{x₁, …, x_k}` of a spaced set is spaced, with `max f = e_k`): a spaced set `X`
with `1 ≤ |X| ≤ ŵ` has a linkage of order `|X|` in `D₀[min f(X), max f(X)]` with set of starts `X` and
ends in `B(S_{max f(X)})`. For every path in normal form of width `ŵ` (lines 6905-6906, see fact (a)).
The base case ("We obtain `𝓧₁` by applying (a) with `e=e₁`, `v=x₁`, and `t=0`") is an application of
`lem_spaced_routing.fact_a`; the inductive step (lines 6896-6900) is `lem_spaced_routing.step_X_succ`. -/
def lem_spaced_routing.step_X_induction : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ X : Finset V, IsSpaced p len X → 1 ≤ X.card → X.card ≤ ŵ →
      ∃ L, IsLinkage (p.part (nfMinIdx p len X) (nfMaxIdx p len X)) L ∧ L.card = X.card ∧
        starts L = X ∧ ends L ⊆ p.B (nfMaxIdx p len X)

/-- Proof of `lem:spaced-routing`, the inductive step (lines 6896-6900): "Now let `k<q`, and assume that
we have constructed `𝓧_k`. Since `k<q≤w'`, we may apply (a) with `e=e_{k+1}`, `v=x_{k+1}`, and `t=k`.
Let `T^*` be the path of the resulting linkage that starts at `x_{k+1}`, and let `𝓛₂` consist of its
other `k` paths, which start in `A(S_{e_{k+1}})`. By (b) with `i₀=e₁`, `i=e_k`, `j=j₀=e_{k+1}`, `t=k`,
and `𝓛₁=𝓧_k`, there is a linkage of order `k` in `D₀[e₁,e_{k+1}]` from `{x₁,…,x_k}` to `en(𝓛₂)` that
meets `S_{e_{k+1}}` only in `V(𝓛₂)`. The paths of this linkage avoid `T^*`, which lies in
`S_{e_{k+1}}`, so we obtain `𝓧_{k+1}` by adding `T^*` to it."

Formalization, for every path in normal form of width `ŵ` (lines 6905-6906, see fact (a)): `X'` is
`{x₁, …, x_k}` with `1 ≤ k = |X'| < ŵ` (the condition `k < q ≤ w'`), so that `e₁ = min f(X')` and
`e_k = max f(X')`; `x` is `x_{k+1}`, a vertex of `D₀` with `max f(X') + 2 ≤ f(x)` (that is,
`e_{k+1} ≥ e_k + 2`); `𝓧_k` is a linkage of order `k` in `D₀[min f(X'), max f(X')]` with `st(𝓧_k) = X'`
and `en(𝓧_k) ⊆ B(S_{max f(X')})`, as constructed so far. Conclusion: a linkage `𝓧_{k+1}` of order
`k+1` in `D₀[min f(X'), f(x)]` from `X' ∪ {x}` to a subset of `B(S_{f(x)})`. The spacing of `X'` is
not used by the step and is not assumed. -/
def lem_spaced_routing.step_X_succ : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ (X' : Finset V) (x : V), 1 ≤ X'.card → X'.card < ŵ → x ∈ (p.part 0 len).verts →
      nfMaxIdx p len X' + 2 ≤ nfIndex p len x →
    ∀ Xk : Finset (List V), IsLinkage (p.part (nfMinIdx p len X') (nfMaxIdx p len X')) Xk →
      Xk.card = X'.card → starts Xk = X' → ends Xk ⊆ p.B (nfMaxIdx p len X') →
      ∃ L, IsLinkage (p.part (nfMinIdx p len X') (nfIndex p len x)) L ∧ L.card = X'.card + 1 ∧
        starts L = insert x X' ∧ ends L ⊆ p.B (nfIndex p len x)

/-- Proof of `lem:spaced-routing` (lines 6902-6903): "We now handle `Y` by the same construction in the
reversed base path in `D^rev` (see `lem:reverse`). This path has the same width `w'`, and since reversal
preserves strictness and single joining arcs, it is again in normal form". (`WLData.revPath`.) -/
def lem_spaced_routing.step_reverse.reverse_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    IsWLPath D.rev (p.revPath len) ŵ 0 len ∧ IsNormalForm (p.revPath len) 0 len

/-- Proof of `lem:spaced-routing` (line 6903): "... it is again in normal form, with the index
`ℓ'-f`." For every vertex of `D₀`, its index in the reversed path is `len - f(v)` (natural subtraction,
`f(v) ≤ len`). -/
def lem_spaced_routing.step_reverse.reverse_index : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ v ∈ (p.part 0 len).verts, nfIndex (p.revPath len) len v = len - nfIndex p len v

/-- Proof of `lem:spaced-routing` (line 6904): "Its part on `[ℓ'-j, ℓ'-i]` is `D₀[i,j]^rev`, and the two
interfaces of its cluster `S_i^rev` are `B(S_i)` and `A(S_i)`, in this order." -/
def lem_spaced_routing.step_reverse.reverse_part : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    (∀ i j, i ≤ j → j ≤ len → (p.revPath len).part (len - j) (len - i) = (p.part i j).rev) ∧
    ∀ i, i ≤ len → (p.revPath len).S (len - i) = (p.S i).rev ∧
      (p.revPath len).A (len - i) = p.B i ∧ (p.revPath len).B (len - i) = p.A i

/-- Proof of `lem:spaced-routing` (lines 6905-6908): "Thus, facts (a) and (b), and with them the
construction above, use only that the base path is in normal form and has width `w'`. Hence, by applying
this construction to `Y`, which is also spaced in the reversed base path, we obtain a linkage of order `q`
in `D₀[min f(Y), max f(Y)]^rev` from `Y` to a subset of `A(S_{min f(Y)})`. By reversing its paths, we
obtain a linkage `𝓨` of order `q` in `D₀[min f(Y), max f(Y)]` from a subset of `A(S_{min f(Y)})` to
`Y`." For every path in normal form of width `ŵ` and every spaced `Y` with `1 ≤ |Y| ≤ ŵ`. -/
def lem_spaced_routing.step_reverse : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ Y : Finset V, IsSpaced p len Y → 1 ≤ Y.card → Y.card ≤ ŵ →
      ∃ L, IsLinkage (p.part (nfMinIdx p len Y) (nfMaxIdx p len Y)) L ∧ L.card = Y.card ∧
        ends L = Y ∧ starts L ⊆ p.A (nfMinIdx p len Y)

/-- Proof of `lem:spaced-routing` (lines 6909-6910): "Finally, we have `max f(X)+2 ≤ min f(Y)` by
hypothesis. We apply (b) with `i₀ = min f(X)`, `i = max f(X)`, `j = min f(Y)`, `j₀ = max f(Y)`, `t = q`,
`𝓛₁ = 𝓧_q`, and `𝓛₂ = 𝓨`, and obtain a `st(𝓧_q)`-`en(𝓨)`-linkage, that is, an `X`-`Y`-linkage, of
order `q` in `D₀[min f(X), max f(Y)]`, as required." In the setting of the lemma, for linkages `𝓧_q`
and `𝓨` with the properties provided by the previous steps. -/
def lem_spaced_routing.step_final : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (q : ℕ) (X Y : Finset V),
    1 ≤ q → q ≤ τ.w' → τ.Spaced X → τ.Spaced Y → X.card = q → Y.card = q →
    (∀ x ∈ X, ∀ y ∈ Y, τ.f x + 2 ≤ τ.f y) →
    ∀ Xq Yq : Finset (List V),
      IsLinkage (τ.nf.part (τ.minIdx X) (τ.maxIdx X)) Xq → Xq.card = q → starts Xq = X →
      ends Xq ⊆ τ.nf.B (τ.maxIdx X) →
      IsLinkage (τ.nf.part (τ.minIdx Y) (τ.maxIdx Y)) Yq → Yq.card = q → ends Yq = Y →
      starts Yq ⊆ τ.nf.A (τ.minIdx Y) →
      ∃ L, IsXYLinkage (τ.nf.part (τ.minIdx X) (τ.maxIdx Y)) X Y L ∧ L.card = q

/-- `fig:stage2-spaced`, caption, top panel (lines 6852-6856): "It shows one way to turn an
`A(S_e)`-`B(S_e)`-linkage `𝓛` of order `w'` with `v ∉ V(𝓛)` into an `A'`-`B(S_e)`-linkage of order `w'`
like the one in the proof of fact (a). By strictness, `v` lies on an `A(S_e)`-`B(S_e)`-path `Q` (dashed)
in `S_e`, and `Q` first meets the linkage `𝓛` after `v` at a vertex `z` of a path `T ∈ 𝓛`. Replacing `T`
by `Q[v,z]·T[z,en(T)]` (thick blue), we obtain a linkage of order `w'` to `B(S_e)` whose starts are `v`
and `w'-1` vertices of `A(S_e) ∖ {v}`." Formalization (for every path in normal form of width `ŵ`, as
fact (a)): from such `𝓛` one obtains a linkage as in `lem_spaced_routing.fact_a.step_pym`. -/
def fig_stage2_spaced.caption_top : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ (e : ℕ) (v : V), e ≤ len → v ∈ (p.S e).verts →
    ∀ L : Finset (List V), IsXYLinkage (p.S e) (p.A e) (p.B e) L → L.card = ŵ → v ∉ linkVerts L →
      ∃ (A' : Finset V) (L' : Finset (List V)), v ∈ A' ∧ A' ⊆ insert v ((p.A e).erase v) ∧
        IsXYLinkage (p.S e) A' (p.B e) L' ∧ L'.card = ŵ ∧ A'.card = ŵ ∧ starts L' = A'

/-- `fig:stage2-spaced`, caption, bottom panel (lines 6857-6858): "The bottom panel shows the part
`D₀[min f(X), max f(Y)]` for sample sets `X = {x₁,x₂,x₃}` and `Y = {y₁,y₂,y₃}` ... The six indices
`e₁, e₁+2, …, e₁+10` of these vertices are as close as the hypotheses allow." Reading: under the
hypotheses of `lem:spaced-routing` with `q = 3`, consecutive indices of the six vertices differ by at
least `2`, so `max f(Y) ≥ min f(X) + 10` (the drawn instance attains this). For every path in normal
form. -/
def fig_stage2_spaced.caption_indices : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (p : WLData V) (ŵ len : ℕ),
    IsWLPath D p ŵ 0 len → IsNormalForm p 0 len →
    ∀ X Y : Finset V, IsSpaced p len X → IsSpaced p len Y → X.card = 3 → Y.card = 3 →
      (∀ x ∈ X, ∀ y ∈ Y, nfIndex p len x + 2 ≤ nfIndex p len y) →
      nfMinIdx p len X + 10 ≤ nfMaxIdx p len Y

/-! ## `lem:spaced-path` -/

/-- `lem:spaced-path` (lines 6917-6920): "Let `t ≥ 1`, and let `u₁, …, u_t ∈ V(D₀)` with
`f(u_{i+1}) ≥ f(u_i)+2` for `i ∈ [t-1]`. Then `D₀[f(u₁), f(u_t)]` contains a path that starts in
`A(S_{f(u₁)})`, ends in `B(S_{f(u_t)})`, and passes through `u₁, …, u_t` in this order." In the
setting with the normalized base path; the vertices are `u 1, …, u t`. "Passes through `u₁, …, u_t` in
this order": every `u_i` is a vertex of the path and `u_i` precedes `u_{i+1}` on it. -/
def lem_spaced_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (t : ℕ) (u : ℕ → V), 1 ≤ t →
    (∀ i, 1 ≤ i → i ≤ t → u i ∈ τ.D0.verts) →
    (∀ i, 1 ≤ i → i < t → τ.f (u i) + 2 ≤ τ.f (u (i + 1))) →
    ∃ Q, IsPath (τ.nf.part (τ.f (u 1)) (τ.f (u t))) Q ∧
      (∃ a ∈ τ.nf.A (τ.f (u 1)), StartsAt Q a) ∧ (∃ b ∈ τ.nf.B (τ.f (u t)), EndsAt Q b) ∧
      (∀ i, 1 ≤ i → i ≤ t → u i ∈ Q) ∧ ∀ i, 1 ≤ i → i < t → Precedes Q (u i) (u (i + 1))

/-- Proof of `lem:spaced-path` (lines 6923-6924): "For each `i ∈ [t]`, let `j_i = f(u_i)`. By
strictness, we may choose an `A(S_{j_i})`-`B(S_{j_i})`-path `Q_i` through `u_i` in `S_{j_i}`." -/
def lem_spaced_path.step_Q : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (v : V), v ∈ τ.D0.verts →
    ∃ Q, IsPath (τ.nf.S (τ.f v)) Q ∧ IsXYPath (τ.nf.A (τ.f v)) (τ.nf.B (τ.f v)) Q ∧ v ∈ Q

/-- Proof of `lem:spaced-path` (line 6925): "For `i < t`, the unique joining arc leaving `en(Q_i)` has
head `a_i ∈ A(S_{j_i+1})`, and the unique joining arc entering `st(Q_{i+1})` has tail
`b_i ∈ B(S_{j_{i+1}-1})`." Formalization: for every `j < ℓ'`, every vertex `x ∈ B(S_j)` is the tail of
exactly one arc `[x, a]` of `𝓟_j`, whose head lies in `A(S_{j+1})`, and every vertex `y ∈ A(S_{j+1})` is
the head of exactly one arc `[b, y]` of `𝓟_j`, whose tail lies in `B(S_j)` (uniqueness within the
joining linkage of the cluster). -/
def lem_spaced_path.step_arcs : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (j : ℕ), j < τ.ℓ' →
    (∀ x ∈ τ.nf.B j, ∃! a, [x, a] ∈ τ.nf.P j) ∧ (∀ x a, [x, a] ∈ τ.nf.P j → a ∈ τ.nf.A (j + 1)) ∧
    (∀ y ∈ τ.nf.A (j + 1), ∃! b, [b, y] ∈ τ.nf.P j) ∧ (∀ b y, [b, y] ∈ τ.nf.P j → b ∈ τ.nf.B j)

/-- Proof of `lem:spaced-path` (line 6926): "Since `j_i+1 ≤ j_{i+1}-1`, by `lem:consecutive` there is a
path from `a_i` to `b_i` in `D₀[j_i+1, j_{i+1}-1]`." For all `j + 2 ≤ j' ≤ ℓ'`, `a ∈ A(S_{j+1})`,
`b ∈ B(S_{j'-1})`. -/
def lem_spaced_path.step_connect : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (j j' : ℕ), j + 2 ≤ j' → j' ≤ τ.ℓ' →
    ∀ a ∈ τ.nf.A (j + 1), ∀ b ∈ τ.nf.B (j' - 1),
      ∃ Q, IsPath (τ.nf.part (j + 1) (j' - 1)) Q ∧ StartsAt Q a ∧ EndsAt Q b

/-- Proof of `lem:spaced-path` (lines 6927-6929): "We concatenate the paths `Q_i`, these joining arcs,
and these connecting paths, in the natural order. The index intervals of the clusters `S_{j_i}` and of
the parts between them are pairwise disjoint. Hence, this concatenation is a path in `D₀[f(u₁), f(u_t)]`
that starts in `A(S_{f(u₁)})`, ends in `B(S_{f(u_t)})`, and passes through `u₁, …, u_t` in this order, as
required." Formalization: given paths `Q_i = Qs i` (as in `step_Q`) and connecting paths `C_i = Cs i`
(as in `step_connect`) joined by joining arcs `[en(Q_i), a_i] ∈ 𝓟_{j_i}` and
`[b_i, st(Q_{i+1})] ∈ 𝓟_{j_{i+1}-1}`, the conclusion of the lemma holds. -/
def lem_spaced_path.step_concat : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (t : ℕ) (u : ℕ → V), 1 ≤ t →
    (∀ i, 1 ≤ i → i ≤ t → u i ∈ τ.D0.verts) →
    (∀ i, 1 ≤ i → i < t → τ.f (u i) + 2 ≤ τ.f (u (i + 1))) →
    ∀ Qs Cs : ℕ → List V,
      (∀ i, 1 ≤ i → i ≤ t → IsPath (τ.nf.S (τ.f (u i))) (Qs i) ∧
        IsXYPath (τ.nf.A (τ.f (u i))) (τ.nf.B (τ.f (u i))) (Qs i) ∧ u i ∈ Qs i) →
      (∀ i, 1 ≤ i → i < t → IsPath (τ.nf.part (τ.f (u i) + 1) (τ.f (u (i + 1)) - 1)) (Cs i) ∧
        ∃ x a b y : V, EndsAt (Qs i) x ∧ StartsAt (Cs i) a ∧ EndsAt (Cs i) b ∧
          StartsAt (Qs (i + 1)) y ∧ [x, a] ∈ τ.nf.P (τ.f (u i)) ∧
          [b, y] ∈ τ.nf.P (τ.f (u (i + 1)) - 1)) →
      ∃ Q, IsPath (τ.nf.part (τ.f (u 1)) (τ.f (u t))) Q ∧
        (∃ a ∈ τ.nf.A (τ.f (u 1)), StartsAt Q a) ∧ (∃ b ∈ τ.nf.B (τ.f (u t)), EndsAt Q b) ∧
        (∀ i, 1 ≤ i → i ≤ t → u i ∈ Q) ∧ ∀ i, 1 ≤ i → i < t → Precedes Q (u i) (u (i + 1))

/-! ## `lem:close-congestion` -/

/-- `lem:close-congestion` (lines 6938-6943): "Let `(𝓢'',𝓟'')` be a path of well-linked sets in `D` of
width at least `w₀` and length `ℓ-1`, with clusters `S''₁, …, S''_ℓ` and linkages `𝓟''₁, …, 𝓟''_{ℓ-1}`.
Let `𝓦` be a family of `w₀` walks in `D` that start at distinct vertices of `B(S''_ℓ)` and end at
distinct vertices of `A(S''₁)`. Suppose that every vertex of `D` is traversed by at most three walks of
`𝓦`, and that no walk of `𝓦` traverses a vertex of `D(𝓢'',𝓟'')` at a position other than its first and
its last. Then `D(𝓢'',𝓟'')` together with the walks of `𝓦` contains a cycle of well-linked sets of
width `w` and length `ℓ`."

Readings: `w`, `ℓ` and `w₀ = 3w` are those of the setting, with its hypotheses `w ≥ 1`, `ℓ ≥ 2`; the
lemma refers to no other object of the setting, so it is stated for every digraph `D`. The clusters are
`p.S 1, …, p.S ℓ` (shifted numbering). The family is a finite set `𝓦` of `w₀` walks whose starts (and
ends) are pairwise distinct. "Traversed by at most three walks" counts walks (`CongestionAtMost`). "At a
position other than its first and its last" is `VisitsOnlyAtEnds`. "`D(𝓢'',𝓟'')` together with the walks
of `𝓦` contains a cycle": the digraph `D(𝓢'',𝓟'') ∪ D_𝓦 = linkUnion 𝓦 (p.part 1 ℓ)` has a cycle of
well-linked sets. -/
def lem_close_congestion : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (ŵ : ℕ), closingW0 w ≤ ŵ → IsWLPath D p ŵ 1 ℓ →
    ∀ W : Finset (List V), W.card = closingW0 w → (∀ Q ∈ W, IsWalk D Q) →
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) → Set.InjOn List.head? (W : Set (List V)) →
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) → Set.InjOn List.getLast? (W : Set (List V)) →
      CongestionAtMost W 3 → (∀ Q ∈ W, VisitsOnlyAtEnds Q (p.part 1 ℓ).verts) →
      HasWLCycle (linkUnion W (p.part 1 ℓ)) w ℓ

/-- Proof of `lem:close-congestion` (lines 6946-6947): "Let `X_st` and `X_en` be the sets of starts and of
ends of the walks of `𝓦`, and let `D_𝓦` be the union of these walks. By `obs:walk-path`, we replace each
walk by a path from its start to its end all of whose vertices and arcs are vertices and arcs of the
walk." Formalization: there is a choice `φ` of such a path for each walk (a path of the digraph
`listGraph Q` formed by the walk `Q`, with the same first and last vertex). Stated for the walks of
`lem:close-congestion` (only "walks of `D`" is used). -/
def lem_close_congestion.step_paths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : Finset (List V)), (∀ Q ∈ W, IsWalk D Q) →
    ∃ φ : List V → List V, ∀ Q ∈ W,
      IsPath (listGraph Q) (φ Q) ∧ (φ Q).head? = Q.head? ∧ (φ Q).getLast? = Q.getLast?

/-- Proof of `lem:close-congestion` (lines 6948-6949): "Every `X_st`-`X_en`-separator in `D_𝓦` meets all
`w₀ = 3w` resulting paths. Since each of its vertices lies on at most three of them, it has size at least
`w`." With the hypotheses of `lem:close-congestion` and the paths `φ Q` of `step_paths`;
`X_st = st(𝓦)`, `X_en = en(𝓦)`, `D_𝓦 = linkGraph 𝓦`. -/
def lem_close_congestion.step_separator : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (ŵ : ℕ), closingW0 w ≤ ŵ → IsWLPath D p ŵ 1 ℓ →
    ∀ W : Finset (List V), W.card = closingW0 w → (∀ Q ∈ W, IsWalk D Q) →
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) → Set.InjOn List.head? (W : Set (List V)) →
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) → Set.InjOn List.getLast? (W : Set (List V)) →
      CongestionAtMost W 3 → (∀ Q ∈ W, VisitsOnlyAtEnds Q (p.part 1 ℓ).verts) →
      ∀ φ : List V → List V, (∀ Q ∈ W,
        IsPath (listGraph Q) (φ Q) ∧ (φ Q).head? = Q.head? ∧ (φ Q).getLast? = Q.getLast?) →
      ∀ Z : Finset V, IsSeparator (linkGraph W) (starts W) (ends W) Z → w ≤ Z.card

/-- Proof of `lem:close-congestion` (line 6950): "Hence, by `prop:menger`, `D_𝓦` contains an
`X_st`-`X_en`-linkage `𝓡^*` of order `w`." -/
def lem_close_congestion.step_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (W : Finset (List V)) (w : ℕ),
    (∀ Z : Finset V, IsSeparator (linkGraph W) (starts W) (ends W) Z → w ≤ Z.card) →
    ∃ Rs, IsXYLinkage (linkGraph W) (starts W) (ends W) Rs ∧ Rs.card = w

/-- Proof of `lem:close-congestion` (lines 6952-6953): "Note that every vertex of `D(𝓢'',𝓟'')` that lies
in `D_𝓦` either belongs to `X_st` and has in-degree zero in `D_𝓦`, or belongs to `X_en` and has out-degree
zero in `D_𝓦`. Indeed, `X_st` and `X_en` lie in distinct clusters, and the walks visit `D(𝓢'',𝓟'')` only
at their first and last positions." -/
def lem_close_congestion.step_degrees : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (ŵ : ℕ), closingW0 w ≤ ŵ → IsWLPath D p ŵ 1 ℓ →
    ∀ W : Finset (List V), W.card = closingW0 w → (∀ Q ∈ W, IsWalk D Q) →
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) → Set.InjOn List.head? (W : Set (List V)) →
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) → Set.InjOn List.getLast? (W : Set (List V)) →
      CongestionAtMost W 3 → (∀ Q ∈ W, VisitsOnlyAtEnds Q (p.part 1 ℓ).verts) →
      ∀ v ∈ (p.part 1 ℓ).verts, v ∈ (linkGraph W).verts →
        (v ∈ starts W ∧ (linkGraph W).inDeg v = 0) ∨ (v ∈ ends W ∧ (linkGraph W).outDeg v = 0)

/-- Proof of `lem:close-congestion` (line 6954): "Thus, every path of `𝓡^*` meets `D(𝓢'',𝓟'')` only at
its ends." From the degree property of `step_degrees`, for an `X_st`-`X_en`-linkage `𝓡^*` of `D_𝓦`. -/
def lem_close_congestion.step_meet_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (W : Finset (List V)) (U : Finset V),
    (∀ v ∈ U, v ∈ (linkGraph W).verts →
      (v ∈ starts W ∧ (linkGraph W).inDeg v = 0) ∨ (v ∈ ends W ∧ (linkGraph W).outDeg v = 0)) →
    ∀ Rs, IsXYLinkage (linkGraph W) (starts W) (ends W) Rs →
      ∀ Q ∈ Rs, ∀ v ∈ Q, v ∈ U → StartsAt Q v ∨ EndsAt Q v

/-- Proof of `lem:close-congestion` (lines 6955-6956): "By `rem:restrict`, there is a consistent
restriction of `(𝓢'',𝓟'')` to width `w` whose first outer interface is `en(𝓡^*)` and whose last outer
interface is `st(𝓡^*)`. By appending `𝓡^*` to it as the return linkage, we see that `D(𝓢'',𝓟'')` together
with the walks of `𝓦` contains a cycle of well-linked sets of width `w` and length `ℓ`, as required." -/
def lem_close_congestion.step_cycle : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (w ℓ : ℕ), 1 ≤ w → 2 ≤ ℓ →
    ∀ (p : WLData V) (ŵ : ℕ), closingW0 w ≤ ŵ → IsWLPath D p ŵ 1 ℓ →
    ∀ W : Finset (List V), W.card = closingW0 w → (∀ Q ∈ W, IsWalk D Q) →
      (∀ Q ∈ W, ∃ b ∈ p.B ℓ, StartsAt Q b) → Set.InjOn List.head? (W : Set (List V)) →
      (∀ Q ∈ W, ∃ a ∈ p.A 1, EndsAt Q a) → Set.InjOn List.getLast? (W : Set (List V)) →
      ∀ Rs, IsXYLinkage (linkGraph W) (starts W) (ends W) Rs → Rs.card = w →
        (∀ Q ∈ Rs, ∀ v ∈ Q, v ∈ (p.part 1 ℓ).verts → StartsAt Q v ∨ EndsAt Q v) →
        HasWLCycle (linkUnion W (p.part 1 ℓ)) w ℓ

/-! ## The two linkages (`sec:stage2-linkages`) -/

/-- Lines 6965-6966: "By `lem:consecutive`, applied to the base path with `i = 0` and `j = ℓ'`, the set
`A(S₀)` is well-linked to `B(S_ℓ')` in the part from `S₀` to `S_ℓ'`, which is `D₀`." -/
def sec_stage2_linkages.forward_wl : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V), WellLinkedTo τ.D0 (τ.nf.A 0) (τ.nf.B τ.ℓ')

/-- Lines 6967-6968: "Since `h ≤ w'` by (eq:stage2-reserves), we can choose subsets of `A(S₀)` and of
`B(S_ℓ')` of size `h` and join them by an `A(S₀)`-`B(S_ℓ')`-linkage `𝓕` of order `h` in `D₀`." (With
`h = w₂'`; the order is compared with the real threshold.) -/
def sec_stage2_linkages.forward_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V),
    ∃ F : Finset (List V), IsXYLinkage τ.D0 (τ.nf.A 0) (τ.nf.B τ.ℓ') F ∧
      (F.card : ℝ) = closingW2 τ.w τ.ℓ

/-- Line 6969: "Every forward path `F` satisfies `f(st(F)) = 0` and `f(en(F)) = ℓ'`, and `f(V(F))` is an
interval by (eq:stage2-monotone)." -/
def sec_stage2_linkages.forward_index : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Forward V), ∀ Q ∈ τ.F,
    (∀ x, StartsAt Q x → τ.f x = 0) ∧ (∀ y, EndsAt Q y → τ.f y = τ.ℓ') ∧
      ∃ i j, i ≤ j ∧ Q.toFinset.image τ.f = Finset.Icc i j

/-- `eq:stage2-forward` (lines 6970-6973): "Hence, every forward path meets every cluster `S_i`,
`i ∈ [0,ℓ']`." ("Meets": has a vertex in `V(S_i)`.) -/
def eq_stage2_forward : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Forward V), ∀ Q ∈ τ.F, ∀ i, i ≤ τ.ℓ' →
    ∃ v ∈ Q, v ∈ (τ.nf.S i).verts

/-- Lines 6975-6977: "By `lem:reroute-exists`, applied with `G = D₀` and `G₀ = D(𝓕)`, we reroute `𝓡₀` to
a linkage `𝓡` that is both `D₀`-minimal and `𝓕`-minimal." Well-definedness of the rows: every setting
with forward paths has such a linkage (`IsRerouting` against `D₀`, and `𝓕`-minimal). -/
def sec_stage2_linkages.rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Forward V),
    ∃ R : Finset (List V), IsRerouting τ.R0 τ.D0 R ∧ IsLinkMinimal τ.F R

/-- Lines 6978-6979: "The linkage `𝓡` has order `r = |st(𝓡₀)| = |en(𝓡₀)|` and lies in
`D(𝓡₀ ∪ D₀) ⊆ D̄`." -/
def sec_stage2_linkages.rows_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V),
    τ.R.card = τ.r ∧ (starts τ.R0).card = τ.r ∧ (ends τ.R0).card = τ.r ∧
      IsLinkage (linkUnion τ.R0 τ.D0) τ.R ∧ (linkUnion τ.R0 τ.D0).IsSubgraph τ.Dbar

/-- `eq:stage2-rows` (lines 6980-6986): "Moreover, rerouting keeps the set of starts and the set of ends,
as noted after `lem:reroute-exists`. Hence, we have `st(𝓡) = st(𝓡₀) ⊆ B(S_ℓ')`,
`en(𝓡) = en(𝓡₀) ⊆ A(S₀)`, `D(𝓡 ∪ D₀) ⊆ D(𝓡₀ ∪ D₀) ⊆ D̄`." -/
def eq_stage2_rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V),
    starts τ.R = starts τ.R0 ∧ starts τ.R0 ⊆ τ.nf.B τ.ℓ' ∧ ends τ.R = ends τ.R0 ∧
      ends τ.R0 ⊆ τ.nf.A 0 ∧ (linkUnion τ.R τ.D0).IsSubgraph (linkUnion τ.R0 τ.D0) ∧
      (linkUnion τ.R0 τ.D0).IsSubgraph τ.Dbar

/-! ## `lem:close-rows` -/

/-- `lem:close-rows` (lines 6991-6999): "Let `I = [y₁,y₂] ⊆ [1,ℓ'-1]` be an interval of `ℓ` integers, and
let `𝓡'` be a set of `w₀` rows. Suppose that (a) no row of `𝓡'` has a vertex in `D₀[I]`; or (b) every
`R ∈ 𝓡'` has a vertex `z_R ∈ B(S_{y₂})` such that `R[z_R, en(R)]` meets `D₀[I]` only in `z_R`. Then there
is a cycle."

Readings: "an interval of `ℓ` integers" is `y₂ - y₁ + 1 = ℓ`, written `y₁ + ℓ = y₂ + 1`;
`[y₁,y₂] ⊆ [1,ℓ'-1]` is `1 ≤ y₁` and `y₂ + 1 ≤ ℓ'`; "a set of `w₀` rows" is `𝓡' ⊆ 𝓡` with
`|𝓡'| = w₀`; the hypothesis is the disjunction of (a) and (b); `R[z_R, en(R)]` is `densSuffixFrom R z_R`;
"there is a cycle" is `HasCycle` (line 6588). -/
def lem_close_rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ R' ⊆ τ.R, R'.card = τ.w0 →
      ((∀ Q ∈ R', ∀ v ∈ Q, v ∉ (τ.nf.part y₁ y₂).verts) ∨
        (∀ Q ∈ R', ∃ z ∈ τ.nf.B y₂, z ∈ Q ∧
          ∀ x ∈ densSuffixFrom Q z, x ∈ (τ.nf.part y₁ y₂).verts → x = z)) →
      τ.HasCycle

/-- Proof of `lem:close-rows` (lines 7006-7008): "Using `lem:consecutive`, we route a linkage of order
`w₀` from `en(𝓡')` to `B(S_{y₁-1})` through `D₀[0,y₁-1]`, and we append the arcs of `𝓟_{y₁-1}` that leave
the ends of this linkage. The result is a linkage `𝓧₁` of order `w₀` from `en(𝓡')` to `A(S_{y₁})` that
lies in `D₀[0,y₁]` and meets `D₀[I]` only at its ends." (`Stage2Rows.IsAuxX1`.) -/
def lem_close_rows.step_X1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ R' ⊆ τ.R, R'.card = τ.w0 → ∃ X₁, τ.IsAuxX1 y₁ y₂ R' X₁

/-- Proof of `lem:close-rows` (lines 7009-7010): "In case (a), we similarly route a linkage of order `w₀`
from `A(S_{y₂+1})` to `st(𝓡')` through `D₀[y₂+1,ℓ']`, and we prepend the arcs of `𝓟_{y₂}` that enter the
starts of this linkage. The result is a linkage `𝓧₂` of order `w₀` from `B(S_{y₂})` to `st(𝓡')` that lies
in `D₀[y₂,ℓ']` and meets `D₀[I]` only at its starts." (`Stage2Rows.IsAuxX2`.) -/
def lem_close_rows.step_X2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ R' ⊆ τ.R, R'.card = τ.w0 → τ.CloseRowsCaseA y₁ y₂ R' → ∃ X₂, τ.IsAuxX2 y₁ y₂ R' X₂

/-- Proof of `lem:close-rows` (line 7011): "Note that these constructions use `w₀ ≤ w'`, by
(eq:stage2-reserves), and `1 ≤ y₁ < y₂ ≤ ℓ'-1`, since `I ⊆ [1,ℓ'-1]` has `ℓ ≥ 2` elements." -/
def lem_close_rows.step_params : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    τ.w0 ≤ τ.w' ∧ 1 ≤ y₁ ∧ y₁ < y₂ ∧ y₂ + 1 ≤ τ.ℓ'

/-- Proof of `lem:close-rows` (lines 7013-7023): "For `R ∈ 𝓡'`, let `X₁(R)` be the path of `𝓧₁` that
starts at `en(R)`, and, in case (a), let `X₂(R)` be the path of `𝓧₂` that ends at `st(R)`. We now form
the return walks `W_R = X₂(R)·R·X₁(R)` in case (a), `R[z_R,en(R)]·X₁(R)` in case (b). ... The starts of
these walks are distinct vertices of `B(S_{y₂})`, and their ends are distinct vertices of `A(S_{y₁})`."
Formalization: for the family `W = {W_R | R ∈ 𝓡'}` (`IsReturnWalkFamily`), `|W| = w₀`, its members are
walks of `D(𝓡 ∪ D₀) = Γ`, and their starts (ends) are pairwise distinct vertices of `B(S_{y₂})`
(`A(S_{y₁})`). -/
def lem_close_rows.step_walks : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ R' ⊆ τ.R, R'.card = τ.w0 → ∀ X₁, τ.IsAuxX1 y₁ y₂ R' X₁ →
    ∀ W, τ.IsReturnWalkFamily y₁ y₂ R' X₁ W →
      W.card = τ.w0 ∧ (∀ Q ∈ W, IsWalk τ.Gamma Q) ∧
        (∀ Q ∈ W, ∃ b ∈ τ.nf.B y₂, StartsAt Q b) ∧ Set.InjOn List.head? (W : Set (List V)) ∧
        (∀ Q ∈ W, ∃ a ∈ τ.nf.A y₁, EndsAt Q a) ∧ Set.InjOn List.getLast? (W : Set (List V))

/-- Proof of `lem:close-rows` (line 7024): "By the hypotheses on the rows and by the locations of the
auxiliary linkages, each walk visits `D₀[I]` only at its first and last positions." -/
def lem_close_rows.step_visits : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ R' ⊆ τ.R, R'.card = τ.w0 → ∀ X₁, τ.IsAuxX1 y₁ y₂ R' X₁ →
    ∀ W, τ.IsReturnWalkFamily y₁ y₂ R' X₁ W →
      ∀ Q ∈ W, VisitsOnlyAtEnds Q (τ.nf.part y₁ y₂).verts

/-- Proof of `lem:close-rows` (lines 7025-7026): "Every vertex lies on at most one row and on at most one
auxiliary path, since `𝓧₁` and `𝓧₂` occupy disjoint index intervals. Thus, the walks have vertex
congestion at most two." -/
def lem_close_rows.step_congestion : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ R' ⊆ τ.R, R'.card = τ.w0 → ∀ X₁, τ.IsAuxX1 y₁ y₂ R' X₁ →
    ∀ W, τ.IsReturnWalkFamily y₁ y₂ R' X₁ W → CongestionAtMost W 2

/-- Proof of `lem:close-rows` (lines 7027-7028): "We apply `lem:close-congestion` to the walks `W_R` and to
the path of well-linked sets from `S_{y₁}` to `S_{y₂}`, whose union is `D₀[I]` and which has width
`w' ≥ w₀` and length `ℓ-1`. We obtain a cycle of well-linked sets of width `w` and length `ℓ` in
`D(𝓡 ∪ D₀) ⊆ D̄`, that is, a cycle, as required." For any family of `w₀` walks of `Γ` with the
properties of the previous steps. -/
def lem_close_rows.step_apply : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (y₁ y₂ : ℕ),
    1 ≤ y₁ → y₂ + 1 ≤ τ.ℓ' → y₁ + τ.ℓ = y₂ + 1 →
    ∀ W : Finset (List V), W.card = τ.w0 → (∀ Q ∈ W, IsWalk τ.Gamma Q) →
      (∀ Q ∈ W, ∃ b ∈ τ.nf.B y₂, StartsAt Q b) → Set.InjOn List.head? (W : Set (List V)) →
      (∀ Q ∈ W, ∃ a ∈ τ.nf.A y₁, EndsAt Q a) → Set.InjOn List.getLast? (W : Set (List V)) →
      CongestionAtMost W 2 → (∀ Q ∈ W, VisitsOnlyAtEnds Q (τ.nf.part y₁ y₂).verts) →
      τ.HasCycle

/-! ## Cuts and slices (`sec:stage2-cuts`) -/

/-- Lines 7128-7134: "By `lem:reroute-exists`, `𝓡` is a `D₀`-minimal linkage of order `r`. We apply the
results of `sec:time` with `G = D₀`. ... We fix cuts `∅ = Ω₀ ⊆ Ω₁ ⊆ ⋯ ⊆ Ω_M = V(𝓝)` as in
`lem:chain-of-cuts`". Well-definedness of the chain: every setting with rows has a chain of cuts with
the properties of `lem:chain-of-cuts` for `G = D₀`. -/
def sec_stage2_cuts.chain_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V),
    ∃ (M : ℕ) (Ω : ℕ → Finset (V × Bool)), IsCutChain τ.R τ.D0 M Ω ∧ SeparatesRowArcs τ.R τ.D0 M Ω

/-- Line 7131: "Then `Γ = D(𝓡 ∪ D₀)`, which is a subgraph of `D̄` by (eq:stage2-rows)". -/
def sec_stage2_cuts.gamma_sub : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V), τ.Gamma.IsSubgraph τ.Dbar

/-- Line 7134: "Hence, `Bef(Ω₀) = ∅` and `Bef(Ω_M) = V(Γ)`." -/
def sec_stage2_cuts.bef_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V),
    τ.Bef (τ.Ω 0) = ∅ ∧ τ.Bef (τ.Ω τ.M) = τ.Gamma.verts

/-- Line 7149: "Note that the clusters `S_{m+1}` and `S_{m+2}` are subject to no condition at `m`."
Formalization: if `Bef(Ω)` and `Bef(Ω')` agree on every cluster other than `S_{m+1}` and `S_{m+2}`, then
`Ω` has (S1) (resp. (S2)) at `m` if and only if `Ω'` does. -/
def def_slice.no_condition : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (m : ℤ) (Ω Ω' : Finset (V × Bool)),
    (∀ i, i ≤ τ.ℓ' → (i : ℤ) ≠ m + 1 → (i : ℤ) ≠ m + 2 →
      ∀ v ∈ (τ.nf.S i).verts, (v ∈ τ.Bef Ω ↔ v ∈ τ.Bef Ω')) →
    (τ.S1 Ω m ↔ τ.S1 Ω' m) ∧ (τ.S2 Ω m ↔ τ.S2 Ω' m)

/-- Lines 7150-7151: "Moreover, if `Ω` has (S1) at `m`, then it has (S1) at every integer `m' ≤ m`, and if
it has (S2) at `m`, then it has (S2) at every integer `m' ≥ m`. Indeed, the clusters counted at `m'` are
among those counted at `m`." -/
def def_slice.monotone : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω : Finset (V × Bool)) (m m' : ℤ),
    (m' ≤ m → τ.S1 Ω m → τ.S1 Ω m') ∧ (m ≤ m' → τ.S2 Ω m → τ.S2 Ω m')

/-- `fig:stage2-slice`, caption (lines 7175-7176): "a cluster contained in `Bef(Ω)` directly followed by
one disjoint from it would put the `w' > 2r` vertices of an interface into `X(Ω)`." Formalization: for a
closed `Ω`, if `V(S_j) ⊆ Bef(Ω)` and `V(S_{j+1}) ∩ Bef(Ω) = ∅`, then `A(S_{j+1}) ⊆ X(Ω)`; and `w' > 2r`. -/
def fig_stage2_slice.caption : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω : Finset (V × Bool)) (j : ℕ),
    τ.Closed Ω → j < τ.ℓ' → (τ.nf.S j).verts ⊆ τ.Bef Ω → Disjoint (τ.nf.S (j + 1)).verts (τ.Bef Ω) →
    τ.nf.A (j + 1) ⊆ τ.Xs Ω ∧ 2 * τ.r < τ.w'

/-- `lem:locate-cut` (lines 7183-7186): "Let `m` be an integer. If a cut does not have (S1) at `m+1`, then
it has (S2) at `m`." Reading: "a cut" is any cut of `𝓝` (the residual digraph of the rows and `D₀`). -/
def lem_locate_cut : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (m : ℤ) (Ω : Finset (V × Bool)),
    τ.Cut Ω → ¬ τ.S1 Ω (m + 1) → τ.S2 Ω m

/-- Proof of `lem:locate-cut` (lines 7189-7191): "assume that a cut `Ω` has neither (S1) at `m+1` nor (S2)
at `m`. Then we can choose `2r+1` vertices of `Bef(Ω)` in distinct clusters of index at most `m+1`, and
`2r+1` vertices outside `Bef(Ω)` in distinct clusters of index at least `m+3`. By keeping every other
vertex of each of these two sets, in the order of their indices, we obtain spaced sets `U` and `U'` of size
`r+1`." -/
def lem_locate_cut.step_choose : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (m : ℤ) (Ω : Finset (V × Bool)),
    τ.Cut Ω → ¬ τ.S1 Ω (m + 1) → ¬ τ.S2 Ω m →
    ∃ U U' : Finset V, τ.Spaced U ∧ U.card = τ.r + 1 ∧ U ⊆ τ.Bef Ω ∧
      (∀ x ∈ U, (τ.f x : ℤ) ≤ m + 1) ∧ τ.Spaced U' ∧ U'.card = τ.r + 1 ∧ Disjoint U' (τ.Bef Ω) ∧
      ∀ x ∈ U', m + 3 ≤ (τ.f x : ℤ)

/-- Proof of `lem:locate-cut` (line 7192): "Since `r+1 ≤ w'` and the indices in `U` are at most `m+1`
while those in `U'` are at least `m+3`, `lem:spaced-routing` gives us `r+1` disjoint paths from `U` to
`U'` in `D₀`." -/
def lem_locate_cut.step_route : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (m : ℤ) (U U' : Finset V),
    τ.Spaced U → U.card = τ.r + 1 → (∀ x ∈ U, (τ.f x : ℤ) ≤ m + 1) →
    τ.Spaced U' → U'.card = τ.r + 1 → (∀ x ∈ U', m + 3 ≤ (τ.f x : ℤ)) →
    ∃ L, IsXYLinkage τ.D0 U U' L ∧ L.card = τ.r + 1

/-- Proof of `lem:locate-cut` (lines 7193-7194): "One of these paths avoids `X(Ω)`, whose size is at most
`r`. This path starts in `Bef(Ω)` and ends outside it, which contradicts `lem:order-at-cut`(i), since `Ω`
is closed." -/
def lem_locate_cut.step_contradiction : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω : Finset (V × Bool)) (U U' : Finset V)
    (L : Finset (List V)), τ.Cut Ω → U ⊆ τ.Bef Ω → Disjoint U' (τ.Bef Ω) →
    IsXYLinkage τ.D0 U U' L → L.card = τ.r + 1 → False

/-! ## `lem:slice-or-cycle` -/

/-- `lem:slice-or-cycle` (lines 7199-7202): "Let `d ≥ 0` be an integer, and let
`J₀, …, J_d ⊆ [2r,ℓ'-1]` be intervals of `s` integers, in increasing order: `max J_t < min J_{t+1}` for
`t < d`. Then there is a cycle, or there are slices `Ω^{(0)} ⊇ Ω^{(1)} ⊇ ⋯ ⊇ Ω^{(d)}` at indices
`m_t ∈ J_t`, with `m_t ≤ max J_t - 2`, such that all but fewer than `w₀` rows are simple at each slice."

Readings: `J_t = [q t, q t + s - 1]` ("intervals of `s` integers"); `J_t ⊆ [2r,ℓ'-1]` is
`2r ≤ q t` and `q t + s ≤ ℓ'`; `max J_t < min J_{t+1}` is `q t + s ≤ q (t+1)`; `m_t ∈ J_t` with
`m_t ≤ max J_t - 2` is `q t ≤ m t` and `m t + 3 ≤ q t + s`; "all but fewer than `w₀` rows are simple" is
`|{R ∈ 𝓡 | R not simple at Ω^{(t)}}| < w₀`. Stated in the setting with the fixed chain of cuts
(`Stage2Cuts`), in which the paper states it (the conclusion does not involve the chain). -/
def lem_slice_or_cycle : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (d : ℕ) (q : ℕ → ℕ),
    (∀ t, t ≤ d → 2 * τ.r ≤ q t ∧ q t + τ.s ≤ τ.ℓ') → (∀ t, t < d → q t + τ.s ≤ q (t + 1)) →
    τ.HasCycle ∨
      ∃ (Ωs : ℕ → Finset (V × Bool)) (m : ℕ → ℕ),
        (∀ t, t ≤ d → τ.IsSlice (Ωs t) (m t) ∧ q t ≤ m t ∧ m t + 3 ≤ q t + τ.s ∧
          (τ.nonSimple (Ωs t)).card < τ.w0) ∧
        ∀ t, t < d → Ωs (t + 1) ⊆ Ωs t

/-- Proof of `lem:slice-or-cycle` (lines 7205-7206): "Let `q = min J` and `q' = max J - 2 = q+(2r+1)ℓ+1`,
as `|J| = s = (2r+1)ℓ+4`." In `ℤ`: `q + s - 1 - 2 = q + (2r+1)ℓ + 1`. -/
def lem_slice_or_cycle.step_q : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V) (q : ℕ),
    (q : ℤ) + σ.s - 1 - 2 = q + (2 * σ.r + 1) * σ.ℓ + 1

/-- Proof of `lem:slice-or-cycle` (lines 7207-7209): "The empty cut `Ω₀` has (S1) at `q'`, while the full
cut `Ω_M` fails it. Indeed, we have `q' ≥ 2r`, and the `2r+1` non-empty clusters `S₀, …, S_{2r}` exist
since `ℓ' > 2r`. Let `i ≥ 1` be the first index for which `Ω_i` fails (S1) at `q'`." Formalization: for
every integer `q' ≥ 2r`, `Ω₀` has (S1) at `q'`, `Ω_M` does not, and the first such index
`i = firstFailS1 q'` satisfies `1 ≤ i ≤ M`, `Ω_i` fails (S1) at `q'` and `Ω_{i-1}` has it. -/
def lem_slice_or_cycle.step_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (q' : ℤ), 2 * (τ.r : ℤ) ≤ q' →
    τ.S1 (τ.Ω 0) q' ∧ ¬ τ.S1 (τ.Ω τ.M) q' ∧
      1 ≤ τ.firstFailS1 q' ∧ τ.firstFailS1 q' ≤ τ.M ∧ ¬ τ.S1 (τ.Ω (τ.firstFailS1 q')) q' ∧
      τ.S1 (τ.Ω (τ.firstFailS1 q' - 1)) q'

/-- Proof of `lem:slice-or-cycle` (lines 7211-7214), first case: "suppose that `Ω_i` has (S1) at `q`, and
let `m ∈ [q,q']` be the largest integer at which it does. Then `m < q'`, and `Ω_i` fails (S1) at `m+1` by
the choice of `m`, so it has (S2) at `m` by `lem:locate-cut`. Since `Ω_i` is a cut, it is closed,
`|X(Ω_i)| ≤ r`, and every row is simple at it. Thus, `Ω_i` is the required slice." For an interval
`J = [q, q+s-1] ⊆ [2r, ℓ'-1]`, `q' = q+s-3` and `i = firstFailS1 q'`. (`lem:order-at-cut`(iii) gives
`|X(Ω_i)| ≤ |𝓡|`, and `|𝓡| = |𝓡₀| = r`.) -/
def lem_slice_or_cycle.step_case1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (q : ℕ), 2 * τ.r ≤ q → q + τ.s ≤ τ.ℓ' →
    τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q →
    ∃ m : ℕ, q ≤ m ∧ (m : ℤ) < (q : ℤ) + τ.s - 3 ∧
      τ.IsSlice (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) m ∧
      ∀ Q ∈ τ.R, IsSimpleAt Q (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3)))

/-- Proof of `lem:slice-or-cycle` (lines 7216-7223), second case: "Now suppose that `Ω_i` fails (S1) at
`q`. By `lem:locate-cut`, it then has (S2) at `q-1`, and so at most `2r` clusters of index at least `q+2`
are not contained in `Bef(Ω_i)`. We partition `[q+2,q']`, which has `(2r+1)ℓ` indices, into `2r+1`
intervals of `ℓ` indices. Hence, one of them, say `Y = [m-ℓ+1,m]`, satisfies `V(D₀[Y]) ⊆ Bef(Ω_i)`. Note
that `Y ⊆ [1,ℓ'-1]`, and that `m ∈ J` and `m ≤ max J - 2`." With `Y = [y₁, m]`, `y₁ + ℓ = m + 1`. -/
def lem_slice_or_cycle.step_case2_Y : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (q : ℕ), 2 * τ.r ≤ q → q + τ.s ≤ τ.ℓ' →
    ¬ τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q →
    τ.S2 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) ((q : ℤ) - 1) ∧
      ∃ y₁ m : ℕ, y₁ + τ.ℓ = m + 1 ∧ q + 2 ≤ y₁ ∧ (m : ℤ) ≤ (q : ℤ) + τ.s - 3 ∧
        (τ.nf.part y₁ m).verts ⊆ τ.Bef (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) ∧
        1 ≤ y₁ ∧ m + 1 ≤ τ.ℓ'

/-- Proof of `lem:slice-or-cycle` (lines 7316-7324): "We call a vertex `v` of `Γ` high if `v ∈ V(D₀)` and
`f(v) > m`, and low otherwise. We let `H_m = {v^-, v^+ | v is high}` ... The splice is the set
`Ω^m = Ω_{i-1} ∪ (Ω_i ∩ H_m)`. Since `Ω_{i-1} ⊆ Ω_i`, each copy of a high vertex lies in `Ω^m` if and
only if it lies in `Ω_i`, and each copy of a low vertex lies in `Ω^m` if and only if it lies in
`Ω_{i-1}`. In particular, `Ω_{i-1} ⊆ Ω^m ⊆ Ω_i`." For any sets `Ω ⊆ Ω'` (the roles of `Ω_{i-1}`, `Ω_i`)
and `m`. -/
def lem_slice_or_cycle.step_splice_def : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω Ω' : Finset (V × Bool)) (m : ℕ), Ω ⊆ Ω' →
    (∀ (v : V) (b : Bool), v ∈ τ.D0.verts → m < τ.f v → ((v, b) ∈ τ.splice Ω Ω' m ↔ (v, b) ∈ Ω')) ∧
    (∀ (v : V) (b : Bool), ¬ (v ∈ τ.D0.verts ∧ m < τ.f v) →
      ((v, b) ∈ τ.splice Ω Ω' m ↔ (v, b) ∈ Ω)) ∧
    Ω ⊆ τ.splice Ω Ω' m ∧ τ.splice Ω Ω' m ⊆ Ω'

/-- Proof of `lem:slice-or-cycle` (lines 7325-7326): "Indeed, `H_m` is closed, since every arc `(u,v)` of
`D₀` with `f(u) > m` satisfies `f(v) ≥ f(u) > m`, by (eq:stage2-monotone)." -/
def lem_slice_or_cycle.step_splice_closed.H_closed : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (m : ℕ), τ.Closed (τ.highCopies m)

/-- Proof of `lem:slice-or-cycle` (lines 7326-7327): "unions and intersections of closed sets are closed,
since an arc of type (N4) that leaves a union or an intersection of two sets leaves one of the two sets."
For the residual digraph of any linkage and subgraph (`def:cuts`). -/
def lem_slice_or_cycle.step_splice_closed.union_inter : Prop :=
  ∀ (V : Type) [DecidableEq V] (R : Finset (List V)) (G : Digraph V) (Ω Ω' : Finset (V × Bool)),
    IsClosedSet R G Ω → IsClosedSet R G Ω' →
    IsClosedSet R G (Ω ∪ Ω') ∧ IsClosedSet R G (Ω ∩ Ω')

/-- Proof of `lem:slice-or-cycle` (lines 7325-7327): "The set `Ω^m` is closed. ... The cuts `Ω_{i-1}` and
`Ω_i` are also closed". For closed sets `Ω`, `Ω'`. -/
def lem_slice_or_cycle.step_splice_closed : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω Ω' : Finset (V × Bool)) (m : ℕ),
    τ.Closed Ω → τ.Closed Ω' → τ.Closed (τ.splice Ω Ω' m)

/-- Proof of `lem:slice-or-cycle` (lines 7328-7331): "Since `H_m` contains either both copies of a vertex
or neither of them, we also have `X(Ω^m) ⊆ X(Ω_{i-1}) ∪ X(Ω_i)`, `|X(Ω^m)| ≤ 2r`." For cuts `Ω ⊆ Ω'`
(the bound uses `|X(Ω)|, |X(Ω')| ≤ |𝓡|` by `lem:order-at-cut`(iii), and `|𝓡| = |𝓡₀| = r`). -/
def lem_slice_or_cycle.step_splice_X : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω Ω' : Finset (V × Bool)) (m : ℕ),
    τ.Cut Ω → τ.Cut Ω' → Ω ⊆ Ω' →
    τ.Xs (τ.splice Ω Ω' m) ⊆ τ.Xs Ω ∪ τ.Xs Ω' ∧ (τ.Xs (τ.splice Ω Ω' m)).card ≤ 2 * τ.r

/-- Proof of `lem:slice-or-cycle` (lines 7332-7333): "`Ω^m` agrees with `Ω_{i-1}` on the clusters of index
at most `m` ... `Ω^m` agrees with `Ω_i` on the clusters of index at least `m+3`" (indeed on all clusters
of index greater than `m`, caption of `fig:stage2-splice`). "Agrees on a cluster": the same vertices of
the cluster lie in `Bef`. -/
def lem_slice_or_cycle.step_splice_slice.agree : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω Ω' : Finset (V × Bool)) (m : ℕ), Ω ⊆ Ω' →
    ∀ j, j ≤ τ.ℓ' → ∀ v ∈ (τ.nf.S j).verts,
      (j ≤ m → (v ∈ τ.Bef (τ.splice Ω Ω' m) ↔ v ∈ τ.Bef Ω)) ∧
      (m < j → (v ∈ τ.Bef (τ.splice Ω Ω' m) ↔ v ∈ τ.Bef Ω'))

/-- Proof of `lem:slice-or-cycle` (lines 7332-7334): "and so it has (S1) at `m`, since `Ω_{i-1}` has (S1)
at `q' ≥ m`. Similarly, ... and so it has (S2) at `m`, since `Ω_i` has (S2) at `q-1 ≤ m`. Thus, `Ω^m` is a
slice at `m`." With the closedness and the bound on `X(Ω^m)` of the previous steps as hypotheses. -/
def lem_slice_or_cycle.step_splice_slice : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω Ω' : Finset (V × Bool)) (m : ℕ) (q q' : ℤ),
    Ω ⊆ Ω' → τ.Closed (τ.splice Ω Ω' m) → (τ.Xs (τ.splice Ω Ω' m)).card ≤ 2 * τ.r →
    τ.S1 Ω q' → (m : ℤ) ≤ q' → τ.S2 Ω' (q - 1) → q - 1 ≤ (m : ℤ) →
    τ.IsSlice (τ.splice Ω Ω' m) m

/-- Proof of `lem:slice-or-cycle` (lines 7336-7337): "we let `Δ = Ω_i ∖ Ω_{i-1}`. For each row `R`, its
entries in `Δ` form a consecutive segment of `seq(R)`, since both cuts meet `seq(R)` in initial segments."
For cuts `Ω ⊆ Ω'`: there are positions `a ≤ b ≤ |seq(R)|` such that the entries of `seq(R)` in `Ω' ∖ Ω`
are exactly those at the positions `k` with `a ≤ k < b`. -/
def lem_slice_or_cycle.step_segment : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Rows V) (Ω Ω' : Finset (V × Bool)),
    τ.Cut Ω → τ.Cut Ω' → Ω ⊆ Ω' → ∀ Q ∈ τ.R,
      ∃ a b : ℕ, a ≤ b ∧ b ≤ (auxSeq Q).length ∧
        ∀ (k : ℕ) (x : V × Bool), (auxSeq Q)[k]? = some x → (x ∈ Ω' \ Ω ↔ a ≤ k ∧ k < b)

/-- Proof of `lem:slice-or-cycle` (lines 7338-7339): "If two consecutive entries of this segment are
`u^+, v^-`, then `(u,v)` is an arc of `R`, and this arc belongs to `D₀`. Indeed, since the cuts of the
chain are nested and both entries lie in `Δ`, every cut of the chain contains either both entries or
neither, and so an arc outside `D₀` would contradict `lem:chain-of-cuts`." For `Δ = Ω_i ∖ Ω_{i-1}` with
`1 ≤ i ≤ M`. -/
def lem_slice_or_cycle.step_arc_in_D0 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (i : ℕ), 1 ≤ i → i ≤ τ.M →
    ∀ Q ∈ τ.R, ∀ (k : ℕ) (u v : V), (auxSeq Q)[k]? = some (auxPos u) →
      (auxSeq Q)[k + 1]? = some (auxNeg v) →
      auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) → auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) →
      (u, v) ∈ listArcs Q ∧ (u, v) ∈ τ.D0.arcs

/-- Proof of `lem:slice-or-cycle` (lines 7340-7341): "Along such an arc, the index stays fixed or
increases by one, and the two copies of a vertex are either both high or both low. Hence, the high
entries form a suffix of the segment." For the segment `[a, b)` of the entries of `seq(R)` in
`Δ = Ω_i ∖ Ω_{i-1}`: if the entry at position `k` is high (lies in `H_m`), so is every entry of the
segment at a later position. -/
def lem_slice_or_cycle.step_high_suffix : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (i m : ℕ), 1 ≤ i → i ≤ τ.M →
    ∀ Q ∈ τ.R, ∀ a b : ℕ,
      (∀ (k : ℕ) (x : V × Bool), (auxSeq Q)[k]? = some x →
        (x ∈ τ.Ω i \ τ.Ω (i - 1) ↔ a ≤ k ∧ k < b)) →
      ∀ (k k' : ℕ) (x x' : V × Bool), (auxSeq Q)[k]? = some x → (auxSeq Q)[k']? = some x' →
        a ≤ k → k ≤ k' → k' < b → x ∈ τ.highCopies m → x' ∈ τ.highCopies m

/-- Proof of `lem:slice-or-cycle` (lines 7343-7347): "By the definition of `Ω^m`, an entry in `Δ` lies in
`Ω^m` if and only if it is high. The entries before the segment lie in `Ω_{i-1} ⊆ Ω^m`, and those after
it lie outside `Ω_i ⊇ Ω^m`. Therefore, a row can fail to be simple at `Ω^m` only if its segment contains
a low-to-high transition `u^+, v^-`, with `f(u) = m` and `f(v) = m+1` ... and we let `z_R = u ∈ B(S_m)`."
For `1 ≤ i ≤ M`, every row not simple at the splice of `Ω_{i-1}` and `Ω_i` at `m` has consecutive
entries `u^+, v^-` in `Δ`, with `u` low, `v` high, `f(u) = m`, `f(v) = m+1`, and `u ∈ B(S_m)`. -/
def lem_slice_or_cycle.step_nonsimple : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (i m : ℕ), 1 ≤ i → i ≤ τ.M →
    ∀ Q ∈ τ.R, ¬ IsSimpleAt Q (τ.splice (τ.Ω (i - 1)) (τ.Ω i) m) →
      ∃ (k : ℕ) (u v : V), (auxSeq Q)[k]? = some (auxPos u) ∧ (auxSeq Q)[k + 1]? = some (auxNeg v) ∧
        auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) ∧ auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) ∧
        auxPos u ∉ τ.highCopies m ∧ auxNeg v ∈ τ.highCopies m ∧
        τ.f u = m ∧ τ.f v = m + 1 ∧ u ∈ τ.nf.B m

/-- `fig:stage2-splice`, caption of panel (b) (line 7311): "The low-to-high transition `u^+,v^-` comes
from an arc of `𝓟_m`, and `z_R=u`." Formalization: for `1 ≤ i ≤ M` and a row `R`, two consecutive
entries `u^+, v^-` of `seq(R)` in `Δ = Ω_i ∖ Ω_{i-1}` with `u` low and `v` high (a low-to-high
transition, as in `lem_slice_or_cycle.step_nonsimple`) come from the arc `[u, v]` of `𝓟_m` (a path of
the joining linkage `𝓟_m` that is a single arc). "`z_R = u`" is the definition of `z_R` (line 7347).
The other assertions of the caption are `lem_slice_or_cycle.step_splice_slice.agree` and
`lem_slice_or_cycle.step_splice_slice` ("agrees with ... ; hence, it inherits ..."; the strips of the
sample are drawn according to them), `lem_slice_or_cycle.step_segment`,
`lem_slice_or_cycle.step_high_suffix` and `lem_slice_or_cycle.step_close.meet`; the sample values are
`fig_stage2_splice.caption_sample`. -/
def fig_stage2_splice.caption_arc : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (i m : ℕ), 1 ≤ i → i ≤ τ.M →
    ∀ Q ∈ τ.R, ∀ (k : ℕ) (u v : V), (auxSeq Q)[k]? = some (auxPos u) →
      (auxSeq Q)[k + 1]? = some (auxNeg v) →
      auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) → auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) →
      auxPos u ∉ τ.highCopies m → auxNeg v ∈ τ.highCopies m →
      [u, v] ∈ τ.nf.P m

/-- `fig:stage2-splice`, caption of panel (a) (lines 7299, 7303): "A sample configuration with `r=1` and
`ℓ=2`, so that `J=[q,q+9]` and `q'=q+7`. ... The interval `[q+2,q']` is partitioned into `2r+1=3`
intervals of `ℓ` indices." The computed values, from `|J| = s = (2r+1)ℓ+4` (the formula `stage2SOf`, of
which `Stage2Setting.s` is the value in the setting) and `q' = max J - 2` (line 7206), for every integer
`q`: `s = stage2SOf 1 2 = 10`; `max J = q + s - 1 = q + 9` (for `J = [q, q+s-1]`, the reading of
`lem_slice_or_cycle`); `q' = max J - 2 = q + 7`; with `q' = q + s - 3` as in `Stage2Cuts.SingleSlice`,
the interval `[q+2, q']` has `(2r+1)ℓ = 6` indices; and `2r+1 = 3`. The sample values lie outside the
setting of the section (where `r ≥ 3w ≥ 3`), so the formula is evaluated directly, not through a
`Stage2Setting`. -/
def fig_stage2_splice.caption_sample : Prop :=
  stage2SOf 1 2 = 10 ∧ ∀ q : ℤ, q + (stage2SOf 1 2 : ℤ) - 1 = q + 9 ∧ q + (stage2SOf 1 2 : ℤ) - 1 - 2 = q + 7 ∧
    (q + (stage2SOf 1 2 : ℤ) - 3) - (q + 2) + 1 = (2 * 1 + 1) * 2 ∧ (2 * 1 + 1 : ℤ) = 3

/-- Proof of `lem:slice-or-cycle` (lines 7349-7350): "For every vertex `x` of a chosen row `R` after
`z_R`, either `x^+` lies in the high suffix of the segment, and so `f(x) > m`, or `x^+ ∉ Ω_i`, and so
`x ∉ Bef(Ω_i)`. In both cases, we have `x ∉ V(D₀[Y])`. Hence, `R[z_R,en(R)]` meets `D₀[Y]` only in
`z_R`". For `Y = [y₁, m]` with `V(D₀[Y]) ⊆ Bef(Ω_i)` and a low-to-high transition `u^+, v^-` of the row
in `Δ` (as in `step_nonsimple`), `z_R = u`. The alternative "`x⁺ ∉ Ω_i`" for an entry after the segment
uses line 7344 ("those after it lie outside `Ω_i`"), that is, that the cut `Ω_{i-1}` also meets
`seq(R)` in an initial segment (line 7337, `lem:order-at-cut`(iii)), so that an entry after `u⁺ ∉ Ω_{i-1}`
is not in `Ω_{i-1}` either. -/
def lem_slice_or_cycle.step_close.meet : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (i m y₁ : ℕ), 1 ≤ i → i ≤ τ.M →
    y₁ + τ.ℓ = m + 1 → (τ.nf.part y₁ m).verts ⊆ τ.Bef (τ.Ω i) →
    ∀ Q ∈ τ.R, ∀ (k : ℕ) (u v : V), (auxSeq Q)[k]? = some (auxPos u) →
      (auxSeq Q)[k + 1]? = some (auxNeg v) →
      auxPos u ∈ τ.Ω i \ τ.Ω (i - 1) → auxNeg v ∈ τ.Ω i \ τ.Ω (i - 1) →
      auxPos u ∉ τ.highCopies m → auxNeg v ∈ τ.highCopies m →
      ∀ x ∈ densSuffixFrom Q u, x ∈ (τ.nf.part y₁ m).verts → x = u

/-- Proof of `lem:slice-or-cycle` (lines 7346-7351): "Otherwise, we choose `w₀` rows that are not simple
at `Ω^m` and one such transition `u^+, v^-` on each chosen row `R`, and we let `z_R = u ∈ B(S_m)`. ...
and we obtain a cycle by `lem:close-rows`(b), applied with `I = Y`." For `1 ≤ i ≤ M` and
`Y = [y₁, m] ⊆ [1, ℓ'-1]` with `V(D₀[Y]) ⊆ Bef(Ω_i)`: if at least `w₀` rows are not simple at the splice
of `Ω_{i-1}` and `Ω_i` at `m`, there is a cycle. -/
def lem_slice_or_cycle.step_close : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (i m y₁ : ℕ), 1 ≤ i → i ≤ τ.M →
    y₁ + τ.ℓ = m + 1 → 1 ≤ y₁ → m + 1 ≤ τ.ℓ' → (τ.nf.part y₁ m).verts ⊆ τ.Bef (τ.Ω i) →
    τ.w0 ≤ (τ.nonSimple (τ.splice (τ.Ω (i - 1)) (τ.Ω i) m)).card → τ.HasCycle

/-- Proof of `lem:slice-or-cycle` (lines 7205-7351), the construction for a single interval: "We first
consider a single interval `J` among `J₀, …, J_d`, and we construct a cycle or a slice at an index
`m ∈ J` with `m ≤ max J - 2` at which all but fewer than `w₀` rows are simple." Formalization, for
`J = [q, q+s-1] ⊆ [2r, ℓ'-1]`: there is a cycle, or there are `m` and a slice `Ω` as constructed
(`Stage2Cuts.SingleSlice`: `Ω = Ω_i` in the first case, the splice `Ω^m` in the second). -/
def lem_slice_or_cycle.step_single : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (q : ℕ), 2 * τ.r ≤ q → q + τ.s ≤ τ.ℓ' →
    τ.HasCycle ∨ ∃ (m : ℕ) (Ω : Finset (V × Bool)), τ.SingleSlice q m Ω

/-- Proof of `lem:slice-or-cycle` (lines 7353-7368): "Finally, we apply this construction to every `J_t`,
and we show that the resulting slices are nested. ... By construction, `Ω^{(t)}` is `Ω_{i_t}` or a splice
of `Ω_{i_t-1}` and `Ω_{i_t}`, and so `Ω_{i_t-1} ⊆ Ω^{(t)} ⊆ Ω_{i_t}`. Since `max J_t - 2` increases with
`t`, and failing (S1) at an index implies failing it at every larger index, `i_t` is non-increasing in
`t`. ... Hence, `Ω^{(0)} ⊇ Ω^{(1)} ⊇ ⋯ ⊇ Ω^{(d)}` are slices at indices `m_t ∈ J_t` with
`m_t ≤ max J_t - 2`, and all but fewer than `w₀` rows are simple at each of them, as required."
Formalization: if the single-interval construction gives a slice for every `J_t`, then slices as in the
conclusion of the lemma exist (nested). -/
def lem_slice_or_cycle.step_nesting : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V) (d : ℕ) (q : ℕ → ℕ),
    (∀ t, t ≤ d → 2 * τ.r ≤ q t ∧ q t + τ.s ≤ τ.ℓ') → (∀ t, t < d → q t + τ.s ≤ q (t + 1)) →
    (∀ t, t ≤ d → ∃ (m : ℕ) (Ω : Finset (V × Bool)), τ.SingleSlice (q t) m Ω) →
    ∃ (Ωs : ℕ → Finset (V × Bool)) (m : ℕ → ℕ),
      (∀ t, t ≤ d → τ.IsSlice (Ωs t) (m t) ∧ q t ≤ m t ∧ m t + 3 ≤ q t + τ.s ∧
        (τ.nonSimple (Ωs t)).card < τ.w0) ∧
      ∀ t, t < d → Ωs (t + 1) ⊆ Ωs t

end Paper.Statements
