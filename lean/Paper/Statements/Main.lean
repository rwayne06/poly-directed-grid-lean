import Paper.Defs.Main

/-!
# Claims of Section 14 (`sec:main`, main.tex lines 9894-10174)

The parameters `w'`, `ℓ'`, `p` and `lem:pk-degree`, the proof steps of `thm:grid-main` (whose statement
is in `Paper.Statements.Intro`) and its form with `f = p` used in the rest of the paper, the packing and
covering of cycles (`def:nu-tau`, `prop:cycle-packing`, `lem:butterfly-cycles`, `cor:younger`), and the
Erdős–Pósa property of strongly connected patterns (`prop:akkw`, `cor:strong-pattern`).
-/

namespace Paper.Statements

open Paper.Defs Polynomial

/-! ### The parameters `w'`, `ℓ'`, `p` and `lem:pk-degree` -/

/-- `eq:pk` (lines 9907-9910): "Let `p` be the bound of `thm:stage1` on `t_P(w,ℓ)` at `w = w'(k)` and
`ℓ = ℓ'(k)`, that is, `p(k) = 6·2^{54126} w'(k)^{4512} ℓ'(k)^{2100} (ℓ'(k)+4)^{3064}`."

Formalization: for every `k`, `p(k)` (`pk k`) is the bound `6·2^{54126} w^{4512} ℓ^{2100} (ℓ+4)^{3064}` of
`thm:stage1` (line 6325) at `w = w'(k)`, `ℓ = ℓ'(k)` (a definitional identity, stated in `ℤ`). -/
def sec_main.p_is_stage1_bound : Prop :=
  ∀ k : ℕ, (pk k : ℤ) =
    6 * 2 ^ 54126 * (wPrime k : ℤ) ^ 4512 * (lPrime k : ℤ) ^ 2100 * ((lPrime k : ℤ) + 4) ^ 3064

/-- `lem:pk-degree` (lines 9914-9917): "The polynomials `w'`, `ℓ'`, and `p` have degrees `2 320`, `1 852`,
and `20 031 568`, respectively. Moreover, for every integer `k ≥ 2`, the numbers `w'(k)`, `ℓ'(k)`, and
`p(k)` are positive integers."

Formalization: `w'`, `ℓ'`, `p` are the functions `wPrime`, `lPrime`, `pk : ℕ → ℕ` of `eq:main-wl` and
`eq:pk`; "the polynomial has degree `d`" is `IsPolynomialOfDegree f 2 d` (a polynomial of degree `d`
agrees with `f` at every integer `k ≥ 2`; it is unique). The values are natural numbers, so "positive
integers" is positivity. Readings: the domain `k ≥ 2` is the one on which `w₃`, `ℓ₃` are defined
(`thm:stage3`: "For every integer `k ≥ 2`"). -/
def lem_pk_degree : Prop :=
  IsPolynomialOfDegree wPrime 2 2320 ∧ IsPolynomialOfDegree lPrime 2 1852 ∧
    IsPolynomialOfDegree pk 2 20031568 ∧
    ∀ k : ℕ, 2 ≤ k → 0 < wPrime k ∧ 0 < lPrime k ∧ 0 < pk k

/-- Proof of `lem:pk-degree` (line 9920): "By `thm:stage3`, the polynomials `w₃` and `ℓ₃` have degrees
`deg w₃ = 20` and `deg ℓ₃ = 58`." (Restatement of a part of `thm:stage3`, in the form
`IsPolynomialOfDegree`.) -/
def lem_pk_degree.step_deg_stage3 : Prop :=
  IsPolynomialOfDegree w₃ 2 20 ∧ IsPolynomialOfDegree ℓ₃ 2 58

/-- Proof of `lem:pk-degree` (line 9921): "Note that the degree of a product is the sum of the degrees of
its factors, that taking a power multiplies the degree by the exponent, and that adding a constant does
not change a positive degree."

Formalization over `ℚ[X]`: for non-zero `P, Q`, `deg(PQ) = deg P + deg Q`; `deg(P^n) = n · deg P`; if
`deg P > 0`, then `deg(P + c) = deg P` for every constant `c`. ("Degree" is `natDegree`; the product rule
is read for non-zero factors, the degree of `0` being undefined in the usual convention.) -/
def lem_pk_degree.step_degree_rules : Prop :=
  (∀ P Q : ℚ[X], P ≠ 0 → Q ≠ 0 → (P * Q).natDegree = P.natDegree + Q.natDegree) ∧
  (∀ (P : ℚ[X]) (n : ℕ), (P ^ n).natDegree = n * P.natDegree) ∧
  ∀ (P : ℚ[X]) (c : ℚ), 0 < P.natDegree → (P + C c).natDegree = P.natDegree

/-- Proof of `lem:pk-degree` (line 9924): "`deg w' = 29·20 + 30·58 = 2 320`" (by `eq:main-wl`).

Formalization: if `P₃` and `L₃` are polynomials of degrees `20` and `58` that agree with `w₃` and `ℓ₃` at
every integer `k ≥ 2`, then the polynomial `2^{211} 3^{11} P₃^{29} (L₃+1)^{30}` of `eq:main-wl` agrees
with `w'` at every integer `k ≥ 2` and has degree `29·20 + 30·58 = 2 320`. -/
def lem_pk_degree.step_deg_wprime : Prop :=
  ∀ P₃ L₃ : ℚ[X], P₃.natDegree = 20 → L₃.natDegree = 58 →
    (∀ k : ℕ, 2 ≤ k → P₃.eval (k : ℚ) = (w₃ k : ℚ)) → (∀ k : ℕ, 2 ≤ k → L₃.eval (k : ℚ) = (ℓ₃ k : ℚ)) →
    (C (2 ^ 211 * 3 ^ 11) * P₃ ^ 29 * (L₃ + 1) ^ 30).natDegree = 29 * 20 + 30 * 58 ∧
    29 * 20 + 30 * 58 = 2320 ∧
    ∀ k : ℕ, 2 ≤ k → (C (2 ^ 211 * 3 ^ 11) * P₃ ^ 29 * (L₃ + 1) ^ 30).eval (k : ℚ) = (wPrime k : ℚ)

/-- Proof of `lem:pk-degree` (line 9925): "`deg ℓ' = 23·20 + 24·58 = 1 852`" (by `eq:main-wl`; see
`lem_pk_degree.step_deg_wprime`). -/
def lem_pk_degree.step_deg_lprime : Prop :=
  ∀ P₃ L₃ : ℚ[X], P₃.natDegree = 20 → L₃.natDegree = 58 →
    (∀ k : ℕ, 2 ≤ k → P₃.eval (k : ℚ) = (w₃ k : ℚ)) → (∀ k : ℕ, 2 ≤ k → L₃.eval (k : ℚ) = (ℓ₃ k : ℚ)) →
    (C (2 ^ 162 * 3 ^ 8) * P₃ ^ 23 * (L₃ + 1) ^ 24).natDegree = 23 * 20 + 24 * 58 ∧
    23 * 20 + 24 * 58 = 1852 ∧
    ∀ k : ℕ, 2 ≤ k → (C (2 ^ 162 * 3 ^ 8) * P₃ ^ 23 * (L₃ + 1) ^ 24).eval (k : ℚ) = (lPrime k : ℚ)

/-- Proof of `lem:pk-degree` (line 9926): "`deg p = 4512·2 320 + (2100+3064)·1 852 = 20 031 568`" (by
`eq:pk`).

Formalization: if `W'` and `L'` are polynomials of degrees `2 320` and `1 852` that agree with `w'` and
`ℓ'` at every integer `k ≥ 2`, then the polynomial `6·2^{54126} W'^{4512} L'^{2100} (L'+4)^{3064}` of
`eq:pk` agrees with `p` at every integer `k ≥ 2` and has degree `4512·2320 + (2100+3064)·1852 =
20 031 568`. -/
def lem_pk_degree.step_deg_p : Prop :=
  ∀ W' L' : ℚ[X], W'.natDegree = 2320 → L'.natDegree = 1852 →
    (∀ k : ℕ, 2 ≤ k → W'.eval (k : ℚ) = (wPrime k : ℚ)) →
    (∀ k : ℕ, 2 ≤ k → L'.eval (k : ℚ) = (lPrime k : ℚ)) →
    (C (6 * 2 ^ 54126) * W' ^ 4512 * L' ^ 2100 * (L' + 4) ^ 3064).natDegree =
      4512 * 2320 + (2100 + 3064) * 1852 ∧
    4512 * 2320 + (2100 + 3064) * 1852 = 20031568 ∧
    ∀ k : ℕ, 2 ≤ k →
      (C (6 * 2 ^ 54126) * W' ^ 4512 * L' ^ 2100 * (L' + 4) ^ 3064).eval (k : ℚ) = (pk k : ℚ)

/-- Proof of `lem:pk-degree` (lines 9928-9929): "Finally, let `k ≥ 2` be an integer. By `thm:stage3`, the
numbers `w₃(k)` and `ℓ₃(k)` are positive integers." (Restatement of a part of `thm:stage3`.) -/
def lem_pk_degree.step_pos_stage3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → 0 < w₃ k ∧ 0 < ℓ₃ k

/-- Proof of `lem:pk-degree` (line 9930): "Therefore, by (`eq:main-wl`) and (`eq:pk`), the numbers `w'(k)`,
`ℓ'(k)`, and `p(k)` are positive integers, as desired." Formalization: if `w₃(k)` and `ℓ₃(k)` are
positive, then so are `w'(k)`, `ℓ'(k)` and `p(k)` (natural numbers). -/
def lem_pk_degree.step_positive : Prop :=
  ∀ k : ℕ, 0 < w₃ k → 0 < ℓ₃ k → 0 < wPrime k ∧ 0 < lPrime k ∧ 0 < pk k

/-- Line 9906: "As we check in the proof of `thm:grid-main`, these values meet the closing thresholds (see
`def:closing-params`) for a cycle of well-linked sets of width `w₃(k)` and length `ℓ₃(k)`."

Formalization: for every integer `k ≥ 2`, `w₂'(w₃(k), ℓ₃(k)) ≤ w'(k)` and `ℓ₂'(w₃(k), ℓ₃(k)) ≤ ℓ'(k)`
(the hypotheses `w' ≥ w₂'`, `ℓ' ≥ ℓ₂'` of `thm:closing`; the closing thresholds are real-valued in
`Paper.Defs.Stage2`). -/
def sec_main.closing_thresholds_met : Prop :=
  ∀ k : ℕ, 2 ≤ k → closingW2 (w₃ k) (ℓ₃ k) ≤ (wPrime k : ℝ) ∧ closingEll2 (w₃ k) (ℓ₃ k) ≤ (lPrime k : ℝ)

/-! ### The proof of `thm:grid-main` (statement in `Paper.Statements.Intro`) -/

/-- Proof of `thm:grid-main` (line 9936): "By `lem:pk-degree`, the polynomial `p` defined in (`eq:pk`) has
degree `20 031 568`."

Formalization of what the proof takes from it (tacit): the function `f = p` of the proof satisfies
`f(k) = O(k^{20 031 568})`, in the form of `thm_grid_main`: there is a constant `C ∈ ℕ` with
`p(k) ≤ C k^{20 031 568}` for every integer `k ≥ 2` (a polynomial of degree `d` is at most the sum of the
absolute values of its coefficients times `k^d` for `k ≥ 1`). -/
def thm_grid_main.step_deg : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → pk k ≤ C * k ^ 20031568

/-- Proof of `thm:grid-main` (line 9938): "We let `w = w₃(k)` and `ℓ = ℓ₃(k)`, which are positive integers
with `ℓ ≥ 2` by `thm:stage3`." -/
def thm_grid_main.step_wl : Prop :=
  ∀ k : ℕ, 2 ≤ k → 1 ≤ w₃ k ∧ 2 ≤ ℓ₃ k

/-- Proof of `thm:grid-main` (lines 9939-9943): "By `thm:stage1`, `rem:closing-size`, by
(`eq:stage2-ell2bound`), and by the definitions (`eq:main-wl`) and (`eq:pk`), the thresholds of Stage 1
and Stage 2 satisfy `t_P(w'(k), ℓ'(k)) ≤ p(k)`, `w₂'(w,ℓ) = w'(k)`, `ℓ₂'(w,ℓ) ≤ ℓ'(k)`."

Formalization: for every integer `k ≥ 2`, with `w = w₃(k)` and `ℓ = ℓ₃(k)`: `t_P(w'(k), ℓ'(k)) ≤ p(k)`
(in `ℤ`; `tPwl` of `Paper.Defs.Stage1`), `w₂'(w, ℓ) = w'(k)` and `ℓ₂'(w, ℓ) ≤ ℓ'(k)` (in `ℝ`;
`closingW2`, `closingEll2` of `Paper.Defs.Stage2`). -/
def thm_grid_main.step_thresholds : Prop :=
  ∀ k : ℕ, 2 ≤ k → tPwl (wPrime k) (lPrime k) ≤ (pk k : ℤ) ∧
    closingW2 (w₃ k) (ℓ₃ k) = (wPrime k : ℝ) ∧ closingEll2 (w₃ k) (ℓ₃ k) ≤ (lPrime k : ℝ)

/-- Proof of `thm:grid-main` (line 9945): "Therefore, by `thm:stage1`, `D` contains a good path of
well-linked sets of width `w'(k)` and length `ℓ'(k)`." In the setting of the proof: `k ≥ 2` and
`dtw(D) ≥ p(k)` (line 9937). -/
def thm_grid_main.step_good_path : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), (pk k : ℤ) ≤ dtw D →
    HasGoodWLPath D (wPrime k) (lPrime k)

/-- Proof of `thm:grid-main` (line 9946): "We apply the last assertion of `thm:closing` to this path and
obtain a cycle of well-linked sets of width `w` and length `ℓ` in `D`." Formalization: for `k ≥ 2`, a good
path of well-linked sets of width `w'(k)` and length `ℓ'(k)` in `D` gives a cycle of well-linked sets of
width `w₃(k)` and length `ℓ₃(k)` in `D`. -/
def thm_grid_main.step_cycle : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    HasGoodWLPath D (wPrime k) (lPrime k) → HasWLCycle D (w₃ k) (ℓ₃ k)

/-- Proof of `thm:grid-main` (line 9947): "Hence, by `thm:stage3`, `D` contains the cylindrical grid `G_k`
as a butterfly minor." Formalization: for `k ≥ 2`, a cycle of well-linked sets of width `w₃(k)` and length
`ℓ₃(k)` in `D` gives `G_k` as a butterfly minor of `D`. -/
def thm_grid_main.step_grid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    HasWLCycle D (w₃ k) (ℓ₃ k) → IsButterflyMinor (cylGrid k) D

/-- Lines 9950-9951: "Since, by `lem:pk-degree`, the polynomial `p` has degree `20 031 568` and `p(k)` is a
positive integer for every integer `k ≥ 2`, the proof above shows that `thm:grid-main` holds with
`f(k) = p(k)` for every integer `k ≥ 2`. In the rest of this article, we use `thm:grid-main` in this form."

Formalization (the form used by `cor:younger`, `cor:strong-pattern`, line 10204 and
`thm:long-cycle-algorithm`): for every integer `k ≥ 2` and every digraph `D` with `dtw(D) ≥ p(k)`
(in `ℤ`), the cylindrical grid `G_k` is a butterfly minor of `D`. (The degree and positivity of `p` are
`lem_pk_degree`; the existential statement is `thm_grid_main`.) -/
def sec_main.grid_main_p : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), (pk k : ℤ) ≤ dtw D →
    IsButterflyMinor (cylGrid k) D

/-! ### Packing and covering cycles (`sec:main-younger`) -/

/-- `def:nu-tau` (line 9961), tacit well-definedness: "We write `ν(D)` for the maximum number of pairwise
disjoint cycles in `D`." The maximum exists: some family of `ν(D)` pairwise disjoint cycles exists, and
every family of pairwise disjoint cycles has at most `ν(D)` members (`nu` is defined as a supremum in
`ℕ`; the claim says that it is attained and is an upper bound, which holds since the families are
bounded in size by `|V(D)|`). -/
def def_nu_tau.nu_well_defined : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    (∃ C : Finset (List V), IsCyclePacking D C ∧ C.card = nu D) ∧
    ∀ C : Finset (List V), IsCyclePacking D C → C.card ≤ nu D

/-- `def:nu-tau` (line 9962): "In particular, `ν(D) = 0` if and only if `D` is acyclic." -/
def def_nu_tau.nu_zero_iff_acyclic : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), nu D = 0 ↔ IsAcyclic D

/-- Line 9966: "Note that `V(D)` is a feedback vertex set of `D`, since `D - V(D)` has no vertex, and so
`τ(D)` is well defined."

Formalization: `V(D)` is a feedback vertex set, and the minimum defining `τ(D)` is attained and is a
lower bound for the sizes of all feedback vertex sets (`tau` is an infimum in `ℕ`; "well defined" is
read as: this infimum is a minimum). -/
def sec_main_younger.tau_well_defined : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    IsFeedbackVertexSet D D.verts ∧
    (∃ X : Finset V, IsFeedbackVertexSet D X ∧ X.card = tau D) ∧
    ∀ X : Finset V, IsFeedbackVertexSet D X → tau D ≤ X.card

/-- Line 9967: "Moreover, every feedback vertex set of `D` contains a vertex of each of `ν(D)` pairwise
disjoint cycles, and hence `ν(D) ≤ τ(D)`." -/
def sec_main_younger.nu_le_tau : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), nu D ≤ tau D

/-- Line 9967, the justification in `sec_main_younger.nu_le_tau`: "every feedback vertex set of `D` contains
a vertex of each of `ν(D)` pairwise disjoint cycles". Formalization: for every feedback vertex set `X` of
`D` and every family `C` of pairwise disjoint cycles of `D`, every cycle of `C` has a vertex in `X`. -/
def sec_main_younger.nu_le_tau.step_meets : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (X : Finset V) (C : Finset (List V)),
    IsFeedbackVertexSet D X → IsCyclePacking D C → ∀ c ∈ C, ∃ x ∈ X, x ∈ c

/-- Line 9984: "`prop:akkw` in `sec:main-patterns`, applied to the directed cycle of length two with
`k = ν(D)+1`, gives the same weaker bound", namely the bound `τ(D) ≤ (dtw(D)+1)(ν(D)+1)` of line 9983.

Formalization: for every digraph `D`, `τ(D) ≤ (dtw(D)+1)(ν(D)+1)`, in `ℤ` (`dtw(D) = -1` for the
vertexless digraph). The derivation from `prop:akkw` (with `H` the directed cycle of length two,
`twoCycle`) is the proof of this claim; it uses the tacit fact `sec_main_younger.c2_model_iff_cycle`. -/
def sec_main_younger.akkw_c2_weaker : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), (tau D : ℤ) ≤ (dtw D + 1) * ((nu D : ℤ) + 1)

/-- Line 9984, tacit: the `C₂`-models are the subgraphs that contain a cycle. A digraph `F` contains the
directed cycle of length two (`twoCycle`) as a butterfly minor if and only if `F` contains a cycle. (Used
to read `prop:akkw` for `H = C₂` as a statement about cycles: `D - X` has no `C₂`-model if and only if it
is acyclic.) -/
def sec_main_younger.c2_model_iff_cycle : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V), IsButterflyMinor twoCycle F ↔ ∃ c, IsCycle F c

/-- `prop:cycle-packing` (lines 9977-9979; "Adapted from [AKKW16, Lemma 4.2] and [MMPRS22, conference
version, Lemma 3]", proved in the paper): "Every digraph `D` satisfies `τ(D) ≤ (dtw(D)+1)ν(D)`."

Formalization: in `ℤ`, since `dtw(D) = -1` for the vertexless digraph (`def:dtw`). -/
def prop_cycle_packing : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), (tau D : ℤ) ≤ (dtw D + 1) * (nu D : ℤ)

/-- Proof of `prop:cycle-packing` (line 9988): "If `D` has no vertices, then both sides are zero, since
`dtw(D) = -1`." -/
def prop_cycle_packing.step_empty : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts = ∅ →
    tau D = 0 ∧ nu D = 0 ∧ dtw D + 1 = 0

/-- Proof of `prop:cycle-packing` (lines 9989-9990): "Otherwise, let `w = dtw(D)`, and let
`(Y, (Θ_e), (Ω_y))` be an arboreal decomposition of `D` of width `w` (see `def:dtw`). ... let
`Γ_y = Ω_y ∪ ⋃_{e∼y} Θ_e`, so that `|Γ_y| ≤ w+1`."

Formalization: (1) a digraph with a vertex has an arboreal decomposition of width `dtw(D)` (the minimum
of `def:dtw` is attained; this is the first part of `def_dtw.wd`, which the step cites, "see `def:dtw`");
(2) in every arboreal decomposition of width `w`, every vertex `y` of the arborescence has `|Γ_y| ≤ w + 1`
(`nodeBag`). -/
def prop_cycle_packing.step_gamma : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    (D.verts.Nonempty → ∃ Y Θ Ω, IsArborealDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω = dtw D) ∧
    ∀ Y Θ Ω, IsArborealDecomp D Y Θ Ω → ∀ y ∈ Y.verts,
      ((nodeBag Y Θ Ω y).card : ℤ) ≤ decompWidth Y Θ Ω + 1

/-- Proof of `prop:cycle-packing` (lines 9991-9992): "We show, by induction on `ν(D[S])`, that every set
`S ⊆ V(D)` satisfies `τ(D[S]) ≤ (w+1) ν(D[S])`."

Formalization: for every arboreal decomposition of `D`, with `w` its width, every `S ⊆ V(D)` satisfies
`τ(D[S]) ≤ (w+1)ν(D[S])` (in `ℤ`). The paper applies this to a decomposition of width `w = dtw(D)`; the
induction does not use the minimality of the width. -/
def prop_cycle_packing.step_induction : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V), IsArborealDecomp D Y Θ Ω → ∀ S : Finset V, S ⊆ D.verts →
      (tau (D.induce S) : ℤ) ≤ (decompWidth Y Θ Ω + 1) * (nu (D.induce S) : ℤ)

/-- Proof of `prop:cycle-packing` (line 9992): "The case `S = V(D)` is the desired inequality", since
`D[V(D)] = D`. -/
def prop_cycle_packing.step_whole : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.induce D.verts = D

/-- Proof of `prop:cycle-packing` (line 9993): "If `D[S]` is acyclic, then `τ(D[S]) = 0`, and the
inequality holds." Formalization: an acyclic digraph has `τ = 0` (the empty set is a feedback vertex
set); applied to `D[S]`. -/
def prop_cycle_packing.step_acyclic : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), IsAcyclic D → tau D = 0

/-- Proof of `prop:cycle-packing` (lines 9994-9995): "Otherwise, let `r` be the root of `Y`. Since every
vertex of `Y` is reachable from `r`, we have `V_r = V(D)`, and so `D[S ∩ V_r] = D[S]` contains a cycle."

Formalization: for an arboreal decomposition with root `r`, `V_r = V(D)` (`reachBags`). -/
def prop_cycle_packing.step_root : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (r : ℕ), IsArborealDecomp D Y Θ Ω → IsArborescence Y r →
      reachBags Y Ω r = D.verts

/-- Proof of `prop:cycle-packing` (line 9997): "since `z` is farther from `r` than `y`", for an out-neighbor
`z` of `y` in `Y`.

Formalization: in an arborescence `Y` with root `r` (`IsArborescence Y r`), for every arc `yz` of `Y`, the
distance from `r` to `z` is larger than the distance from `r` to `y` (`arcDist`, the least number of arcs
of a path from `r`; read as the usual distance in `Y`, see `arcDist`). -/
def prop_cycle_packing.step_farther : Prop :=
  ∀ (Y : Digraph ℕ) (r y z : ℕ), IsArborescence Y r → (y, z) ∈ Y.arcs → arcDist Y r y < arcDist Y r z

/-- Proof of `prop:cycle-packing` (lines 9996-9997): "Hence, we can choose a vertex `y` of `Y` at maximum
distance from `r` such that `D[S ∩ V_y]` contains a cycle `C₀`. Then `D[S ∩ V_z]` is acyclic for every
out-neighbor `z` of `y` in `Y`, since `z` is farther from `r` than `y`."

Formalization (the two sentences together): for an arboreal decomposition `(Y, Θ, Ω)` of `D` and a root
`r` of `Y` ("let `r` be the root of `Y`", line 9994), if `S ⊆ V(D)` and `D[S]` is not acyclic, there is a
vertex `y` of `Y` such that (1) `D[S ∩ V_y]` contains a cycle `C₀`; (2) `y` is at maximum distance from `r`
among the vertices `y'` of `Y` for which `D[S ∩ V_{y'}]` contains a cycle (the distance `arcDist`, the
usual distance in `Y`); and (3) `D[S ∩ V_z]` is acyclic for every arc `yz` of `Y`. The justification of
(3), "`z` is farther from `r` than `y`", is the step `prop_cycle_packing.step_farther`. -/
def prop_cycle_packing.step_choose_y : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (S : Finset V) (r : ℕ), IsArborealDecomp D Y Θ Ω → IsArborescence Y r →
      S ⊆ D.verts → ¬ IsAcyclic (D.induce S) →
      ∃ y ∈ Y.verts, (∃ C₀, IsCycle (D.induce (S ∩ reachBags Y Ω y)) C₀) ∧
        (∀ y' ∈ Y.verts, (∃ C, IsCycle (D.induce (S ∩ reachBags Y Ω y')) C) →
          arcDist Y r y' ≤ arcDist Y r y) ∧
        ∀ z, (y, z) ∈ Y.arcs → IsAcyclic (D.induce (S ∩ reachBags Y Ω z))

/-- Proof of `prop:cycle-packing` (line 9999, the claim): "We claim that no cycle of `D[S] - Γ_y` meets
`V_y`."

Formalization: in the setting of the proof (an arboreal decomposition, `S ⊆ V(D)`, a vertex `y` of `Y`
such that `D[S ∩ V_z]` is acyclic for every out-neighbour `z` of `y`), every cycle of `D[S] - Γ_y` is
disjoint from `V_y`. -/
def prop_cycle_packing.step_claim : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (S : Finset V) (y : ℕ), IsArborealDecomp D Y Θ Ω → S ⊆ D.verts →
      y ∈ Y.verts → (∀ z, (y, z) ∈ Y.arcs → IsAcyclic (D.induce (S ∩ reachBags Y Ω z))) →
      ∀ C, IsCycle ((D.induce S).deleteVerts (nodeBag Y Θ Ω y)) C →
        Disjoint C.toFinset (reachBags Y Ω y)

/-- Proof of `prop:cycle-packing` (lines 10000-10001): "Since `V_y` is the union of `Ω_y` and of the sets
`V_z` over the out-neighbors `z` of `y`, and since `C` avoids `Ω_y ⊆ Γ_y`, it meets `V_z` for some
out-neighbor `z` of `y`."

Formalization: the structural fact used, `V_y = Ω_y ∪ ⋃_{yz ∈ E(Y)} V_z` (the consequence for `C` is
immediate). -/
def prop_cycle_packing.step_claim_decomp : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (y : ℕ), IsArborealDecomp D Y Θ Ω → y ∈ Y.verts →
      reachBags Y Ω y = Ω y ∪ (Y.arcs.filter (fun e => e.1 = y)).biUnion (fun e => reachBags Y Ω e.2)

/-- Proof of `prop:cycle-packing` (lines 10002-10004): "By `def:dtw`, the set `V_z` is `Θ_{yz}`-normal,
and `C` avoids `Θ_{yz} ⊆ Γ_y`. Hence, `C` has no vertex outside `V_z` (see `fig:normal`), since
otherwise the closed walk along `C` from a vertex of `V_z` back to this vertex would contradict the
normality of `V_z`."

Formalization: (1) for every arc `yz` of `Y`, `V_z` is `Θ_{yz}`-normal (it is the union of the bags of
the subtree below `yz`); (2) a cycle of `D` that avoids `Θ` and meets a `Θ`-normal set `Ω` lies in `Ω`
(the caption claim `fig_normal.cycle_in_normal`, which the step cites, "see `fig:normal`"). -/
def prop_cycle_packing.step_claim_normal : Prop :=
  (∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) (e : ℕ × ℕ), IsArborealDecomp D Y Θ Ω → e ∈ Y.arcs →
      IsNormal D (Θ e) (reachBags Y Ω e.2)) ∧
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Θ Ω : Finset V) (C : List V),
    IsNormal D Θ Ω → IsCycle D C → Disjoint C.toFinset Θ → ¬ Disjoint C.toFinset Ω → C.toFinset ⊆ Ω

/-- Proof of `prop:cycle-packing` (lines 10006-10007): "Let `S' = S ∖ (V_y ∪ Γ_y)`. By the claim, every
cycle of `D[S] - Γ_y` is a cycle of `D[S']`."

Formalization: for arbitrary sets `S`, `Γ` (for `Γ_y`) and `V_y`: if no cycle of `D[S] - Γ` meets `V_y`,
then every cycle of `D[S] - Γ` is a cycle of `D[S ∖ (V_y ∪ Γ)]`. -/
def prop_cycle_packing.step_cycles_in_S' : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (S Γ Vy : Finset V),
    (∀ C, IsCycle ((D.induce S).deleteVerts Γ) C → Disjoint C.toFinset Vy) →
    ∀ C, IsCycle ((D.induce S).deleteVerts Γ) C → IsCycle (D.induce (S \ (Vy ∪ Γ))) C

/-- Proof of `prop:cycle-packing` (line 10008): "Moreover, `C₀` is disjoint from `S'`, so adding `C₀` to a
family of pairwise disjoint cycles of `D[S']` yields a larger family of pairwise disjoint cycles of
`D[S]`, and hence `ν(D[S']) ≤ ν(D[S]) - 1`."

Formalization: for `S' ⊆ S` and a cycle `C₀` of `D[S]` disjoint from `S'`,
`ν(D[S']) + 1 ≤ ν(D[S])` (no truncated subtraction). In the proof, `C₀` is a cycle of
`D[S ∩ V_y]`, hence of `D[S]`, and `S' ∩ V_y = ∅`. -/
def prop_cycle_packing.step_nu_drop : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (S S' : Finset V) (C₀ : List V),
    S' ⊆ S → IsCycle (D.induce S) C₀ → Disjoint C₀.toFinset S' →
      nu (D.induce S') + 1 ≤ nu (D.induce S)

/-- Proof of `prop:cycle-packing` (line 10009): "By the induction hypothesis, `D[S']` has a feedback
vertex set `F` with `|F| ≤ (w+1)(ν(D[S]) - 1)`."

Formalization: if `τ(D[S']) ≤ (w+1)ν(D[S'])` (the induction hypothesis at `S'`, applicable since
`ν(D[S']) < ν(D[S])`), `ν(D[S']) + 1 ≤ ν(D[S])` and `w + 1 ≥ 0`, then `D[S']` has a feedback vertex set
`F` with `|F| ≤ (w+1)(ν(D[S]) - 1)` (in `ℤ`). -/
def prop_cycle_packing.step_IH : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (S S' : Finset V) (w : ℤ), 0 ≤ w + 1 →
    (tau (D.induce S') : ℤ) ≤ (w + 1) * (nu (D.induce S') : ℤ) →
    nu (D.induce S') + 1 ≤ nu (D.induce S) →
    ∃ F : Finset V, IsFeedbackVertexSet (D.induce S') F ∧
      (F.card : ℤ) ≤ (w + 1) * ((nu (D.induce S) : ℤ) - 1)

/-- Proof of `prop:cycle-packing` (line 10010): "Hence, `(Γ_y ∩ S) ∪ F` is a feedback vertex set of
`D[S]` of size at most `(w+1)ν(D[S])`, as desired."

Formalization: for `S ⊆ V(D)`, sets `Γ` (with `|Γ| ≤ w + 1`) and `V_y`, `S' = S ∖ (V_y ∪ Γ)`: if every
cycle of `D[S] - Γ` is a cycle of `D[S']`, and `F` is a feedback vertex set of `D[S']` with
`|F| ≤ (w+1)(ν(D[S]) - 1)`, then `(Γ ∩ S) ∪ F` is a feedback vertex set of `D[S]` with
`|(Γ ∩ S) ∪ F| ≤ (w+1)ν(D[S])`. -/
def prop_cycle_packing.step_fvs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (S Γ Vy F : Finset V) (w : ℤ), S ⊆ D.verts →
    (Γ.card : ℤ) ≤ w + 1 →
    (∀ C, IsCycle ((D.induce S).deleteVerts Γ) C → IsCycle (D.induce (S \ (Vy ∪ Γ))) C) →
    IsFeedbackVertexSet (D.induce (S \ (Vy ∪ Γ))) F →
    (F.card : ℤ) ≤ (w + 1) * ((nu (D.induce S) : ℤ) - 1) →
    IsFeedbackVertexSet (D.induce S) ((Γ ∩ S) ∪ F) ∧
      (((Γ ∩ S) ∪ F).card : ℤ) ≤ (w + 1) * (nu (D.induce S) : ℤ)

/-- `lem:butterfly-cycles` (lines 10015-10018): "Let `k ≥ 1` and `ℓ ≥ 2` be integers, and let `M` be a
butterfly minor of a digraph `D`. If `M` contains `k` pairwise disjoint cycles of length at least `ℓ`,
then so does `D`."

Formalization: `M` may live on another vertex type `W` (butterfly minors are defined up to
isomorphism). The hypotheses `k ≥ 1` and `ℓ ≥ 2` are kept as stated. -/
def lem_butterfly_cycles : Prop :=
  ∀ k ℓ : ℕ, 1 ≤ k → 2 ≤ ℓ → ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (D : Digraph V)
    (M : Digraph W), IsButterflyMinor M D → HasLongCyclePacking M k ℓ → HasLongCyclePacking D k ℓ

/-- Proof of `lem:butterfly-cycles` (line 10021): "Since every cycle of a subgraph of `D` is a cycle of
`D`, it suffices to undo one butterfly contraction". Formalization of the first part: a family of `k`
pairwise disjoint cycles of length at least `ℓ` in a subgraph `F` of `D` is such a family in `D`. -/
def lem_butterfly_cycles.step_reduce : Prop :=
  ∀ (V : Type) [DecidableEq V] (k ℓ : ℕ) (F D : Digraph V), F.IsSubgraph D →
    HasLongCyclePacking F k ℓ → HasLongCyclePacking D k ℓ

/-- Proof of `lem:butterfly-cycles`, tacit: butterfly minors are taken up to isomorphism
(`def:butterfly`), and an isomorphism maps `k` pairwise disjoint cycles of length at least `ℓ` to such
cycles. If `G` is isomorphic to `M` and `M` contains them, so does `G`. -/
def lem_butterfly_cycles.step_iso : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (k ℓ : ℕ) (G : Digraph V) (M : Digraph W),
    IsIso G M → HasLongCyclePacking M k ℓ → HasLongCyclePacking G k ℓ

/-- Proof of `lem:butterfly-cycles` (lines 10021-10023): "say of an arc `uv` into a new vertex `x`.
Consider `k` pairwise disjoint cycles of length at least `ℓ` in the digraph obtained by this contraction.
At most one of them uses `x`, and the others already exist in the original digraph and avoid `u` and
`v`."

Formalization: in `contract F u v h` the new vertex `x` is represented by `u` (see `contract`). A cycle
of the contracted digraph that does not contain `u` is a cycle of `F` and does not contain `v`. ("At most
one of them uses `x`" is the disjointness of the cycles.) -/
def lem_butterfly_cycles.step_others : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs) (c : List V),
    IsCycle (contract F u v h) c → u ∉ c → IsCycle F c ∧ v ∉ c

/-- Proof of `lem:butterfly-cycles` (lines 10024-10027): "We first suppose that `uv` is the only arc
leaving `u`. Then the cycle through `x` must leave `x` along an arc that originally leaves `v`, and its arc
entering `x` originally ends at either `u` or `v`. We replace `x` by the path `uv` in the first case and
by the vertex `v` in the second case. In both cases, we lift the cycle through `x` to the original
digraph without shortening it or meeting the other cycles."

Formalization: if `uv` is the only arc of `F` leaving `u`, then every cycle `c` of `contract F u v h`
through the new vertex (`u`) lifts to a cycle `c'` of `F` that is at least as long and whose vertices lie
in those of `c` together with `v` (so it meets no cycle that avoids `u` and `v`; in the second case `u`
itself is not a vertex of `c'`). -/
def lem_butterfly_cycles.step_lift_out : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs),
    (∀ e ∈ F.arcs, e.1 = u → e = (u, v)) →
    ∀ c, IsCycle (contract F u v h) c → u ∈ c →
      ∃ c', IsCycle F c' ∧ c.length ≤ c'.length ∧ c'.toFinset ⊆ c.toFinset ∪ {v}

/-- Proof of `lem:butterfly-cycles` (line 10028): "The case where `uv` is the only arc entering `v` is
symmetric, as we see by reversing all arcs."

Formalization: the conclusion of `lem_butterfly_cycles.step_lift_out` when `uv` is the only arc of `F`
entering `v`. -/
def lem_butterfly_cycles.step_lift_in : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs),
    (∀ e ∈ F.arcs, e.2 = v → e = (u, v)) →
    ∀ c, IsCycle (contract F u v h) c → u ∈ c →
      ∃ c', IsCycle F c' ∧ c.length ≤ c'.length ∧ c'.toFinset ⊆ c.toFinset ∪ {v}

/-- Proof of `lem:butterfly-cycles` (lines 10021-10028, the conclusion of the case analysis): undoing one
butterfly contraction. If `uv` is butterfly contractible in `F` and the contracted digraph contains `k`
pairwise disjoint cycles of length at least `ℓ`, then so does `F` ("In both cases, we lift the cycle
through `x` to the original digraph without shortening it or meeting the other cycles"). -/
def lem_butterfly_cycles.step_undo : Prop :=
  ∀ (V : Type) [DecidableEq V] (k ℓ : ℕ) (F : Digraph V) (u v : V) (h : (u, v) ∈ F.arcs),
    IsContractibleArc F u v → HasLongCyclePacking (contract F u v h) k ℓ → HasLongCyclePacking F k ℓ

/-- Proof of `lem:butterfly-cycles` (line 10029): "By undoing the contractions one at a time, we obtain
`k` pairwise disjoint cycles of length at least `ℓ` in `D`, as desired."

Formalization: if `G` arises from `F` by a finite sequence of butterfly contractions
(`ButterflyContracts F G`) and `G` contains `k` pairwise disjoint cycles of length at least `ℓ`, then so
does `F`. -/
def lem_butterfly_cycles.step_iterate : Prop :=
  ∀ (V : Type) [DecidableEq V] (k ℓ : ℕ) (F G : Digraph V), ButterflyContracts F G →
    HasLongCyclePacking G k ℓ → HasLongCyclePacking F k ℓ

/-- `cor:younger` (lines 10034-10038, "Younger's conjecture with a polynomial bound"): "Let `k ≥ 1` be an
integer. Every digraph `D` that does not contain `k` pairwise disjoint cycles satisfies
`τ(D) ≤ (k-1) p(k)`. Consequently, `τ(D) ≤ ν(D) p(ν(D)+1)` for every digraph `D`, where `n ↦ n p(n+1)` is a
polynomial of degree `20 031 569`."

Formalization: the three assertions. (1) For `k ≥ 1` and `D` without `k` pairwise disjoint cycles
(`¬ HasCyclePacking D k`), `τ(D) ≤ (k-1)p(k)` (in `ℤ`); (2) `τ(D) ≤ ν(D) p(ν(D)+1)` for every `D`; (3) the
function `n ↦ n p(n+1)` is a polynomial of degree `20 031 569` on all `n ∈ ℕ` (`IsPolynomialOfDegree`;
the argument `n = ν(D)` ranges over `ℕ`). The value `p(1)` occurs only multiplied by `0`. -/
def cor_younger : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D k →
    (tau D : ℤ) ≤ ((k : ℤ) - 1) * (pk k : ℤ)) ∧
  (∀ (V : Type) [DecidableEq V] (D : Digraph V), tau D ≤ nu D * pk (nu D + 1)) ∧
  IsPolynomialOfDegree (fun n => n * pk (n + 1)) 0 20031569

/-- `cor:younger`, first assertion (line 10036), as a claim of its own (it is used by the second
assertion, line 10050): for `k ≥ 1`, every digraph `D` without `k` pairwise disjoint cycles satisfies
`τ(D) ≤ (k-1)p(k)` (in `ℤ`). -/
def cor_younger.i : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D k →
    (tau D : ℤ) ≤ ((k : ℤ) - 1) * (pk k : ℤ)

/-- Proof of `cor:younger` (line 10041): "The first assertion is immediate if `D` is acyclic, which is
always the case when `k = 1`."

Formalization: (1) for `k ≥ 1`, an acyclic `D` satisfies `τ(D) ≤ (k-1)p(k)` (as `τ(D) = 0` and
`(k-1)p(k) ≥ 0`); (2) a digraph that does not contain `1` cycle (`¬ HasCyclePacking D 1`) is acyclic. -/
def cor_younger.step_acyclic : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), IsAcyclic D →
    (tau D : ℤ) ≤ ((k : ℤ) - 1) * (pk k : ℤ)) ∧
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D 1 → IsAcyclic D

/-- Proof of `cor:younger` (line 10042): "Hence, we may assume that `D` contains a cycle, and so `k ≥ 2`."
Formalization: if `k ≥ 1`, `D` has no `k` pairwise disjoint cycles and `D` is not acyclic, then `k ≥ 2`. -/
def cor_younger.step_k_ge_2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D k →
    ¬ IsAcyclic D → 2 ≤ k

/-- Proof of `cor:younger` (line 10044): "By `lem:butterfly-cycles` with `ℓ = 2`, the digraph `D` does not
contain `G_k` as a butterfly minor, since `G_k` contains `k` pairwise disjoint cycles." -/
def cor_younger.step_no_grid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D k →
    ¬ IsButterflyMinor (cylGrid k) D

/-- Proof of `cor:younger` (line 10045): "Therefore, by `thm:grid-main`, we have `dtw(D) < p(k)`, and so
`dtw(D) + 1 ≤ p(k)`, since both sides are integers." Formalization: for `k ≥ 2`, if `G_k` is not a
butterfly minor of `D`, then `dtw(D) + 1 ≤ p(k)` (in `ℤ`). -/
def cor_younger.step_dtw_lt : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ IsButterflyMinor (cylGrid k) D →
    dtw D + 1 ≤ (pk k : ℤ)

/-- Proof of `cor:younger` (line 10046): "since `ν(D) ≤ k-1`". Formalization: for `k ≥ 2`, if `D` does not
contain `k` pairwise disjoint cycles, then `ν(D) ≤ k - 1` (in `ℤ`). -/
def cor_younger.step_nu_le : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D k →
    (nu D : ℤ) ≤ (k : ℤ) - 1

/-- Proof of `cor:younger` (lines 10046-10049): "By `prop:cycle-packing` and since `ν(D) ≤ k-1`, we obtain
`τ(D) ≤ (dtw(D)+1)ν(D) ≤ (k-1)p(k)`." Formalization: for `k ≥ 2`, if `D` has no `k` pairwise disjoint
cycles and `dtw(D) + 1 ≤ p(k)`, then `τ(D) ≤ (k-1)p(k)` (in `ℤ`). The inequality `ν(D) ≤ k - 1` is the step
`cor_younger.step_nu_le`. -/
def cor_younger.step_bound : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ HasCyclePacking D k →
    dtw D + 1 ≤ (pk k : ℤ) → (tau D : ℤ) ≤ ((k : ℤ) - 1) * (pk k : ℤ)

/-- Proof of `cor:younger` (line 10050): "Taking `k = ν(D)+1` in the first assertion, we obtain
`τ(D) ≤ ν(D) p(ν(D)+1)` for every digraph `D`." (The second assertion of `cor:younger`.) -/
def cor_younger.step_nu_form : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), tau D ≤ nu D * pk (nu D + 1)

/-- Proof of `cor:younger` (lines 10051-10052): "Finally, the polynomial `n ↦ p(n+1)` has the same degree as
`p`, and multiplying it by `n` raises its degree by one. Hence, by `lem:pk-degree`, `n ↦ n p(n+1)` is a
polynomial of degree `20 031 569`, as desired." (The third assertion of `cor:younger`.) -/
def cor_younger.step_degree : Prop :=
  IsPolynomialOfDegree (fun n => n * pk (n + 1)) 0 20031569

/-- Proof of `cor:younger` (line 10044, "since `G_k` contains `k` pairwise disjoint cycles"): for every
integer `k ≥ 2`, the cylindrical grid `G_k` contains `k` pairwise disjoint cycles, each of length at least
`2` (every cycle has length at least `2`; the cycles `C_1, …, C_k` of `def:cyl-grid` have length `2k`). -/
def cor_younger.step_grid_cycles : Prop :=
  ∀ k : ℕ, 2 ≤ k → HasLongCyclePacking (cylGrid k) k 2

/-! ### Other strongly connected patterns (`sec:main-patterns`) -/

/-- Line 10060: "Note that a set `X` of vertices of a digraph `D` meets every `H`-model exactly when
`D - X` does not contain `H` as a butterfly minor."

Formalization: for `X ⊆ V(D)`, `X` meets every `H`-model of `D` (`MeetsEveryModel`) if and only if `H` is
not a butterfly minor of `D - X`. -/
def sec_main_patterns.hits_iff : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U) (V : Type) [DecidableEq V] (D : Digraph V)
    (X : Finset V), X ⊆ D.verts → (MeetsEveryModel H D X ↔ ¬ IsButterflyMinor H (D.deleteVerts X))

/-- Lines 10062-10064: "[AKKW16, Theorem 4.1] characterized the strongly connected digraphs with this
property: they are precisely the butterfly minors of cylindrical grids. Their deduction of this property
from the Directed Grid Theorem was made quantitative by [HKMM26b, Theorem 1.6] ... We repeat this
deduction with `thm:grid-main` instead, and we obtain a polynomial bound on `f` (see
`cor:strong-pattern`)."

Formalization of the last sentence (the first two are statements about the literature, not formalized):
for every strongly connected digraph `H` that is a butterfly minor of `G_s`, `s ≥ 2`, `H` has the
Erdős–Pósa property (line 10061, `HasErdosPosaProperty`), the function `f(k) = k p(sk)` of
`cor:strong-pattern` is a function as in that definition (`HasErdosPosaPropertyWith`), and it is a
polynomial in `k` of degree `20 031 569` on the integers `k ≥ 1` (`IsPolynomialOfDegree`). (The first
conjunct follows from the second; it is stated so that the definition of line 10061 itself is used.)
The definition asks for a set "that meets every `H`-model", while `cor:strong-pattern` gives a set `X`
such that `D - X` contains no `H`-model; the two agree by `sec_main_patterns.hits_iff`. -/
def sec_main_patterns.ep_polynomial : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U) (s : ℕ), IsStronglyConnected H → 2 ≤ s →
    IsButterflyMinor H (cylGrid s) →
      HasErdosPosaProperty H ∧ HasErdosPosaPropertyWith H (fun k => k * pk (s * k)) ∧
        IsPolynomialOfDegree (fun k => k * pk (s * k)) 1 20031569

/-- `prop:akkw` (lines 10068-10071; "[AKKW16, Lemma 4.2], as stated in [HKMM26b, Lemma 1.5]"): "Let `H` be
a strongly connected digraph, and let `k ≥ 1` and `w ≥ 0` be integers. Every digraph `D` with
`dtw(D) ≤ w` contains `k` pairwise disjoint `H`-models, or a set `X` of at most `k(w+1)` vertices such
that `D - X` contains no `H`-model."

Formalization: `w ∈ ℕ`, `dtw(D) ≤ w` in `ℤ` (`dtw` as in `def:dtw`, as the paper says at line 10078);
"a set of vertices" of `D`, so `X ⊆ V(D)`. The cited sources are `Paper.Cited.AKKW16_lem_4_2` (the
qualitative statement, recorded for comparison only: it is not a hypothesis of any proof) and
`Paper.Cited.AKKW16_lem_4_2_bound` (the bound `k(w+1)` of the proof of [AKKW16, Lemma 4.2], and the
statement of HKMM26b Lemma 1.5 read with the standard butterfly minors that it cites from AKKW16; HKMM26b's
own definition of butterfly contraction is nonstandard, see that docstring), both stated with the
decompositions of [Johnson2001]; the proof of `prop:akkw` uses only the second one. The passage to `dtw`
of `def:dtw` is `sec_main_patterns.decomp_compat`.

Line 10075: "Here, we use butterfly minors as in `def:butterfly`, which agrees with [AKKW16, Definition
3.1]." Accordingly, `H`-models (`HasDisjointModels`, `HasNoModel`) are defined with `IsButterflyMinor`,
the formalization of `def:butterfly`, here and in both cited statements. The agreement with
[AKKW16, Definition 3.1] is a statement about the literature; it was checked against the source (the
comparison is in the docstring of `Paper.Cited.AKKW16_lem_4_2`). -/
def prop_akkw : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U), IsStronglyConnected H → ∀ k w : ℕ, 1 ≤ k →
    ∀ (V : Type) [DecidableEq V] (D : Digraph V), dtw D ≤ (w : ℤ) →
      HasDisjointModels H D k ∨
        ∃ X : Finset V, X ⊆ D.verts ∧ X.card ≤ k * (w + 1) ∧ HasNoModel H (D.deleteVerts X)

/-- Lines 10076-10078: "In [AKKW16, Definition 3.5], directed treewidth is defined with the arboreal
decompositions of [Johnson2001], and in [HKMM26b, Definition 2.10] with a variant of them that allows
empty bags and has a weaker guarding condition. Every arboreal decomposition as in `def:dtw` is also a
decomposition in both senses, of the same width. Hence, the directed treewidth used in [AKKW16, HKMM26b]
is at most `dtw`, and `prop:akkw` holds with `dtw` as in `def:dtw`."

Formalization. Following the paper, the decompositions of [AKKW16, Definition 3.5] are read as those of
[Johnson2001] (AKKW16, p. 6: "We briefly recall the definition of directed tree width from [4]", [4] =
Johnson2001), formalized with Johnson2001's own arborescences ("a unique directed walk from `r₀`") as
`IsJRSTDecomp`; the decompositions of [HKMM26b, Definition 2.10] are `IsHKMMDecomp`. The width is
`decompWidth` in all three cases (each source defines it as the least `w` with `|Γ(t)| ≤ w + 1` at every
node `t`, which is `decompWidth`). The four parts:
(1) every arboreal decomposition of `def:dtw` is an arboreal decomposition in the sense of [Johnson2001]
(with the same `Y, Θ, Ω`, hence the same width); (2) hence every digraph with a vertex has such a
decomposition of width at most `dtw(D)`; (3) every arboreal decomposition of `def:dtw` is a directed
tree-decomposition in the sense of HKMM26b (same triple, same width); (4) hence every digraph with a
vertex has an HKMM26b decomposition of width at most `dtw(D)`. Parts (2) and (4) are "the directed
treewidth used in [AKKW16, HKMM26b] is at most `dtw`" (for the digraph without vertices, `dtw = -1` and
there is nothing to compare). The last clause ("`prop:akkw` holds with `dtw`") is `prop_akkw` itself,
derived from `Paper.Cited.AKKW16_lem_4_2_bound` (stated with `IsJRSTDecomp`) by parts (1)-(2).

AKKW16's literal Definition 3.5 differs from Johnson2001's in two places: its arborescence has "a unique
directed path from `r0` to `r`" (not walk), and its bags form "a partition of `V(G)`" (without
"nonempty"). Both allow more decompositions, so every decomposition of Johnson2001 is one of AKKW16 and
(1) also holds for AKKW16's literal definition. -/
def sec_main_patterns.decomp_compat : Prop :=
  (∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V), IsArborealDecomp D Y Θ Ω → IsJRSTDecomp D Y Θ Ω) ∧
  (∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty →
    ∃ Y Θ Ω, IsJRSTDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ dtw D) ∧
  (∀ (V : Type) [DecidableEq V] (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V), IsArborealDecomp D Y Θ Ω → IsHKMMDecomp D Y Θ Ω) ∧
  ∀ (V : Type) [DecidableEq V] (D : Digraph V), D.verts.Nonempty →
    ∃ Y Θ Ω, IsHKMMDecomp D Y Θ Ω ∧ decompWidth Y Θ Ω ≤ dtw D

/-- `cor:strong-pattern` (lines 10081-10089): "Let `H` be a strongly connected digraph that is a butterfly
minor of `G_s`, where `s ≥ 2`. For every integer `k ≥ 1` and every digraph `D`, either `D` contains `k`
pairwise disjoint `H`-models, or there is a set `X ⊆ V(D)` with `|X| ≤ k p(sk)` such that `D - X` contains
no `H`-model. For fixed `s`, this bound is a polynomial in `k` of degree `20 031 569`."

Formalization: the two assertions; the second says that, for every `s ≥ 2`, the function `k ↦ k p(sk)`
is a polynomial of degree `20 031 569` on the integers `k ≥ 1` (`IsPolynomialOfDegree`). -/
def cor_strong_pattern : Prop :=
  (∀ (U : Type) [DecidableEq U] (H : Digraph U) (s : ℕ), IsStronglyConnected H → 2 ≤ s →
    IsButterflyMinor H (cylGrid s) → ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      HasDisjointModels H D k ∨
        ∃ X : Finset V, X ⊆ D.verts ∧ X.card ≤ k * pk (s * k) ∧ HasNoModel H (D.deleteVerts X)) ∧
  ∀ s : ℕ, 2 ≤ s → IsPolynomialOfDegree (fun k => k * pk (s * k)) 1 20031569

/-- Proof of `cor:strong-pattern` (line 10092): "If `dtw(D) ≥ p(sk)`, then, as `sk ≥ 2`, the digraph `D`
contains `G_{sk}` as a butterfly minor by `thm:grid-main`." -/
def cor_strong_pattern.step_grid : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), (pk (s * k) : ℤ) ≤ dtw D →
    IsButterflyMinor (cylGrid (s * k)) D

/-- Proof of `cor:strong-pattern` (line 10169): "Otherwise, we have `dtw(D) ≤ p(sk) - 1`, since `dtw(D)` is
an integer and, by `lem:pk-degree`, so is `p(sk)`." (In `ℤ`.) -/
def cor_strong_pattern.step_small_dtw : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), ¬ (pk (s * k) : ℤ) ≤ dtw D →
    dtw D ≤ (pk (s * k) : ℤ) - 1

/-- Proof of `cor:strong-pattern` (line 10170): "By `prop:akkw` with `w = p(sk) - 1`, the digraph `D`
contains `k` pairwise disjoint `H`-models, or there is a set `X` of at most `k p(sk)` vertices such that
`D - X` contains no `H`-model." (The application needs `w = p(sk) - 1 ≥ 0`, which holds as `p(sk)` is a
positive integer by `lem:pk-degree`.) -/
def cor_strong_pattern.step_akkw : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U) (s : ℕ), IsStronglyConnected H → 2 ≤ s →
    ∀ k : ℕ, 1 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V), dtw D ≤ (pk (s * k) : ℤ) - 1 →
      HasDisjointModels H D k ∨
        ∃ X : Finset V, X ⊆ D.verts ∧ X.card ≤ k * pk (s * k) ∧ HasNoModel H (D.deleteVerts X)

/-- Proof of `cor:strong-pattern` (line 10171): "Finally, by `lem:pk-degree`, the polynomial `p` has degree
`20 031 568`, so, for fixed `s`, the bound `k p(sk)` is a polynomial in `k` of degree `20 031 569`."
(The second assertion of `cor:strong-pattern`.) -/
def cor_strong_pattern.step_degree : Prop :=
  ∀ s : ℕ, 2 ≤ s → IsPolynomialOfDegree (fun k => k * pk (s * k)) 1 20031569

/-- Proof of `cor:strong-pattern` (lines 10093-10095): "Then each vertex `v_{i,j}` with `j > 2s` has
in-degree and out-degree one".

Formalization: in the digraph `blockSubgraph s k` (the cylindrical grid `G_{sk}` after the deletions),
every vertex `v_{i,j} = (i,j)` with `j > 2s` has in-degree `1` and out-degree `1`. -/
def cor_strong_pattern.step_blocks_degrees : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 1 ≤ k → ∀ v ∈ (blockSubgraph s k).verts, 2 * s < v.2 →
    (blockSubgraph s k).inDeg v = 1 ∧ (blockSubgraph s k).outDeg v = 1

/-- Proof of `cor:strong-pattern` (lines 10093-10096): "We partition the cycles of `G_{sk}` into `k`
blocks of `s` consecutive cycles, and we delete every arc of the paths `P_1, …, P_{2sk}` of `def:cyl-grid`
that joins two blocks. We also delete all arcs of the paths `P_{2s+1}, …, P_{2sk}`. Then each vertex
`v_{i,j}` with `j > 2s` has in-degree and out-degree one, and we butterfly contract the arc of `C_i` that
leaves it. In this way, each block becomes a copy of `G_s` (see `fig:strong-pattern-blocks`)."

Formalization: for `s ≥ 2` and `k ≥ 1`, (1) the arcs contracted, `blockContractionArcs s k`, are exactly
the arcs of the cycles `C_i` of `G_{sk}` (the arcs whose ends have the same first coordinate `i`) that
leave a vertex `v_{i,j}` with `j > 2s`; (2) butterfly contracting them one after the other in this order,
starting from `blockSubgraph s k` (the digraph after the deletions), is possible, each arc being butterfly
contractible in the digraph at hand when it is contracted (`ContractsAlong`); and (3) the result is
isomorphic to the disjoint union of `k` copies of `G_s` (`disjCopies k (cylGrid s)`), by the explicit map
`blockIsoMap s`, which sends the cycles of the block `b` to the cycles of the `b`-th copy and the part of
each path `P_j` (`j ≤ 2s`) inside the block to the path `P_j` of that copy.

Reading: the paper does not state an order of the contractions; the order of `blockContractionArcs` is
the one in which every contracted arc keeps its name in `G_{sk}` (see there). Every order of these
contractions is possible and gives the same digraph up to the names of the vertices (reason in the
docstring of `blockContractionArcs`); the order chosen keeps the names. The vertices `v_{i,1}`,
`v_{i,2s+1}, …, v_{i,2sk}` of each cycle become one vertex, named `v_{i,2s+1}` (`contract` keeps the tail
of the contracted arc). -/
def cor_strong_pattern.step_blocks : Prop :=
  ∀ s k : ℕ, 2 ≤ s → 1 ≤ k →
    (blockContractionArcs s k).toFinset =
        (cylGrid (s * k)).arcs.filter (fun e => e.1.1 = e.2.1 ∧ 2 * s < e.1.2) ∧
      ∃ G, ContractsAlong (blockSubgraph s k) (blockContractionArcs s k) G ∧
        IsIsoBy (blockIsoMap s) G (disjCopies k (cylGrid s))

/-- Proof of `cor:strong-pattern` (line 10097): "Since `H` is a butterfly minor of `G_s`, these blocks
contain `k` pairwise disjoint `H`-models."

Formalization: if `H` is a butterfly minor of `G_s`, then the disjoint union of `k` copies of `G_s`
contains `k` pairwise disjoint `H`-models (the copies). -/
def cor_strong_pattern.step_models : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U) (s k : ℕ), 2 ≤ s → 1 ≤ k →
    IsButterflyMinor H (cylGrid s) → HasDisjointModels H (disjCopies k (cylGrid s)) k

/-- Proof of `cor:strong-pattern` (line 10098), tacit lemma: "Their preimages under the butterfly
contractions are pairwise disjoint, since the preimages of distinct vertices are disjoint."

Formalization: if `M` is a butterfly minor of `D` and `M_1, …, M_k` are pairwise disjoint subgraphs of
`M`, then `D` has pairwise disjoint subgraphs `D_1, …, D_k` such that `M_i` is a butterfly minor of `D_i`
for every `i` (the preimages). `def:butterfly` and `par:butterfly-compose` do not state this; the paper
uses it without proof. -/
def cor_strong_pattern.step_preimages : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (D : Digraph V) (M : Digraph W) (k : ℕ)
    (Ms : Fin k → Digraph W), IsButterflyMinor M D → (∀ i, (Ms i).IsSubgraph M) →
    (∀ i j, i ≠ j → VDisjoint (Ms i) (Ms j)) →
    ∃ Ds : Fin k → Digraph V, (∀ i, (Ds i).IsSubgraph D) ∧ (∀ i j, i ≠ j → VDisjoint (Ds i) (Ds j)) ∧
      ∀ i, IsButterflyMinor (Ms i) (Ds i)

/-- Proof of `cor:strong-pattern` (lines 10098-10099): "Hence, by the transitivity of butterfly minors
(see `par:butterfly-compose`), these preimages are `k` pairwise disjoint `H`-models in `D`."

Formalization: if `M` is a butterfly minor of `D` and `M` contains `k` pairwise disjoint `H`-models, then
so does `D`. -/
def cor_strong_pattern.step_lift : Prop :=
  ∀ (U : Type) [DecidableEq U] (H : Digraph U) (V W : Type) [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (M : Digraph W) (k : ℕ), IsButterflyMinor M D →
      HasDisjointModels H M k → HasDisjointModels H D k

/-- `fig:strong-pattern-blocks` (caption, lines 10160-10165): "Two disjoint copies of `G_2` obtained from
`G_4` by deletions and butterfly contractions, as in the proof of `cor:strong-pattern` with `s = k = 2`.
... (a) The blocks `{C_1, C_2}` and `{C_3, C_4}` of `G_4` (shaded). The arcs of `P_1, …, P_4` that join
the two blocks and all arcs of `P_5, …, P_8` are deleted (gray, dashed), and, for every `i ∈ [4]`, the
arcs of `C_i` that leave `v_{i,5}, …, v_{i,8}` are butterfly contracted (orange, thick). (b) The result,
in which, for every `i ∈ [4]`, the vertices `v_{i,5}, …, v_{i,8}` are identified with `v_{i,1}`, and each
block is a copy of `G_2` whose paths are the parts of `P_1, …, P_4` inside the block. In each block, `P_1`
and `P_3` run outward, and `P_2` and `P_4` run inward, as in `G_2`."

Formalization: the case `s = k = 2` of `cor_strong_pattern.step_blocks_degrees` and
`cor_strong_pattern.step_blocks`, with the data of the figure made explicit:
(1) the arcs kept in `blockSubgraph 2 2` are those of `G_4` except the arcs of `P_1, …, P_4` that join
`C_2` and `C_3` (the two blocks) and all arcs of `P_5, …, P_8` (path arcs join `v_{i,j}` and `v_{i±1,j}`,
cycle arcs have both ends on the same cycle);
(2) in `blockSubgraph 2 2` the vertices `v_{i,5}, …, v_{i,8}` have in-degree and out-degree `1`;
(3) the contracted arcs are the arcs of `C_i` that leave `v_{i,5}, …, v_{i,8}` (`i ∈ [4]`): `v_{i,j} v_{i,j+1}`
for `j ∈ {5, 6, 7}` and `v_{i,8} v_{i,1}`;
(4) contracting them (`ContractsAlong`, each arc contractible when it is contracted) gives a digraph `G`
whose vertices are `v_{i,j}` for `i ∈ [4]` and `2 ≤ j ≤ 5`: the vertices `v_{i,1}, v_{i,6}, v_{i,7}, v_{i,8}`
have disappeared into `v_{i,5}`, which is the vertex `v_{i,1}` of the caption ("the vertices `v_{i,5}, …,
v_{i,8}` are identified with `v_{i,1}`"; `contract` keeps the tail of the contracted arc as the name of the
new vertex, see `blockContractionArcs`);
(5) `blockIsoMap 2` is an isomorphism from `G` onto two disjoint copies of `G_2`; it sends `v_{i,j}`
(`2 ≤ j ≤ 4`) to `v_{i',j}` and `v_{i,5}` to `v_{i',1}` in the copy `⌈i/2⌉`, where `i' = i - 2(⌈i/2⌉-1)`.
So the paths of each copy are the parts of `P_1, …, P_4` inside the block, with the same index and the same
direction (`P_1`, `P_3` outward, `P_2`, `P_4` inward, as in `G_2`). -/
def fig_strong_pattern_blocks : Prop :=
  (blockSubgraph 2 2).arcs =
      (cylGrid 4).arcs.filter (fun e => e.1.1 = e.2.1 ∨ (e.1.2 ≤ 4 ∧ min e.1.1 e.2.1 ≠ 2)) ∧
  (∀ v ∈ (blockSubgraph 2 2).verts, 4 < v.2 →
    (blockSubgraph 2 2).inDeg v = 1 ∧ (blockSubgraph 2 2).outDeg v = 1) ∧
  (blockContractionArcs 2 2).toFinset =
      (Finset.Icc 1 4 ×ˢ Finset.Icc 5 7).image (fun t => ((t.1, t.2), (t.1, t.2 + 1))) ∪
        (Finset.Icc 1 4).image (fun i => ((i, 8), (i, 1))) ∧
  ∃ G, ContractsAlong (blockSubgraph 2 2) (blockContractionArcs 2 2) G ∧
    G.verts = Finset.Icc 1 4 ×ˢ Finset.Icc 2 5 ∧
    IsIsoBy (blockIsoMap 2) G (disjCopies 2 (cylGrid 2))

end Paper.Statements
