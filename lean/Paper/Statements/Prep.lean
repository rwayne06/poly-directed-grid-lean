import Paper.Defs.Prep
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic

/-!
# Statements of Section 8 (`sec:prep`): polynomial preparation (main.tex lines 5438-5900)

Conventions (see `Paper.Defs.Prep`): nodes are `Fin n`; segments are indexed by `0, …, n_g - 1`, chosen
segments by `0, …, r - 1` (natural numbers, or `Fin r` where the paper uses the graph `Ξ` on `[r]`); the
parameters of `tab:prep-params` are natural numbers (`prepGamma0`, …, `prepNp`), except `δ₀`, `ρ₀`, `δ₁`,
which are real. Statements of Sections 8.1-8.4 quantify over the inputs `I : PrepInput V` (the path `P`,
the set `A`, and `n, g, w, ℓ`), the set `J` of pairs, and the choices `d : PrepData V` of Section 8.1, and
assume the standing assumptions `IsPrepStanding D I J` (lines 5548-5552) and, where the construction is
used, `IsPrepData D I d`. Anchoring refers to `I.A`. As in the paper, every statement of Sections 8.1-8.4
keeps all the standing assumptions, also those it does not need (many steps do not use that `D` has no good
path of well-linked sets of width `w` and length `ℓ`).

Fractions are avoided where the paper's inequalities are between integers: "`Q` meets at least `F/r`
paths" is `F ≤ r · k`, "at least `ρ₀F²` pairs" is `F² ≤ 4N_I · k`, "at least `δ₀m` paths" is `m ≤ 2n · k`.
Real numbers are used where the paper compares real quantities.
-/

namespace Paper.Statements

open Paper.Defs MeasureTheory ProbabilityTheory

/-! ### Node systems (lines 5447-5473) -/

/-- Line 5453 (after `def:node-system`): "For instance, each `D_i` may be a path whose arrivals lie at or
before the root and whose departures lie at or after it, or a cycle with any root and with both sets equal
to its vertex set."

Formalization: data `N` on `n ≥ 1` nodes with pairwise vertex-disjoint carriers form a node system as
soon as every carrier is either (a) the subgraph formed by a path `Q` of `D` that contains the root, with
every arrival equal to or preceding the root on `Q` and every departure equal to or following the root,
or (b) a cycle of `D` (`IsCycleSubgraph`) containing the root, with `Arr_i = Dep_i = V(D_i)`. (Reading:
the pairwise disjointness of `def:node-system` is still required.) -/
def sec_prep.node_system_examples : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (n : ℕ) (N : NodeSystem V n), 1 ≤ n →
    (∀ i j, i ≠ j → VDisjoint (N.carrier i) (N.carrier j)) →
    (∀ i, (∃ Q, IsPath D Q ∧ N.carrier i = listGraph Q ∧ N.root i ∈ Q ∧
            (∀ v ∈ N.arr i, v ∈ Q ∧ (v = N.root i ∨ Precedes Q v (N.root i))) ∧
            (∀ v ∈ N.dep i, v ∈ Q ∧ (v = N.root i ∨ Precedes Q (N.root i) v))) ∨
          (IsCycleSubgraph D (N.carrier i) ∧ N.root i ∈ (N.carrier i).verts ∧
            N.arr i = (N.carrier i).verts ∧ N.dep i = (N.carrier i).verts)) →
    IsNodeSystem D N

/-- `thm:pair-preparation` (lines 5465-5470): "Let `n ≥ 2` and `g,w,ℓ ≥ 1` be integers, and let
`𝒥 ⊆ {(i,j) ∈ [n]² | i ≠ j}` be such that each index occurs in at most three pairs of `𝒥`. Let
`N_p(n,g,w,ℓ)` be the number defined in `tab:prep-params`. If `D` has a path `P` and a linked set
`A ⊆ V(P)` with `|A| ≥ N_p(n,g,w,ℓ)`, then `D` contains a good path of well-linked sets of width `w` and
length `ℓ`, or a node system on `n` nodes with pair linkages `𝓒_{ij}` of order `g` for `𝒥`. Anchoring
refers to `A`."

Formalization: `J ⊆ Fin n × Fin n` with `IsPrepPairSet n J`; `P` a path of `D`; `A ⊆ V(P)` a linked set
of `D` with `prepNp n g w ℓ ≤ |A|`. Conclusion: `HasGoodWLPath D w ℓ`, or there are a node system `N` on
`n` nodes in `D` and pair linkages `C` of order `g` for `J` (`IsPairLinkages`, anchored w.r.t. `A`). -/
def thm_pair_preparation : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (n g w ℓ : ℕ) (J : Finset (Fin n × Fin n)),
    2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ → IsPrepPairSet n J →
    ∀ (P : List V) (A : Finset V), IsPath D P → A ⊆ P.toFinset → IsLinkedSet D A →
      prepNp n g w ℓ ≤ A.card →
      HasGoodWLPath D w ℓ ∨
        ∃ N : NodeSystem V n, IsNodeSystem D N ∧ ∃ C, IsPairLinkages D A N J g C

/-- Proof of `thm:pair-preparation`, line 5865: "Then the standing assumptions of `sec:prep-ears` hold,
and we construct the segments, light blocks, and ears of that subsection, together with the graph `Ξ`."
Formalization: under the standing assumptions, choices `d` as in Section 8.1 exist (`IsPrepData`); the
other objects are determined by `I` and `d`. -/
def thm_pair_preparation.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∃ d : PrepData V, IsPrepData D I d

/-- Lines 5472-5473: "We remark that, in our proof, the carriers are either all paths, with every arrival
preceding every departure, or all cycles, with `Arr_i = Dep_i = V_i` (see `fig:ov-prep-outcomes` and the
proofs of `lem:prep-open-system,lem:prep-closed`)."

Formalization: the conclusion of `thm:pair-preparation` holds with the additional property that either
every carrier is the subgraph formed by a path `Q` of `D` on which every arrival precedes every departure,
or every carrier is a cycle of `D` with `Arr_i = Dep_i = V(D_i)`. The two cases, for the proofs of the two
lemmas, are `lem_prep_open_system.carriers` and `lem_prep_closed.carriers`. (The second sentence of the
remark, "Later sections use only the properties of the carriers required in `def:node-system`", is a
statement about the later sections and is not a claim of this file; it is checked by inspection of their
statements, which assume only `IsNodeSystem` of an abstract `NodeSystem`.) -/
def sec_prep.carriers_remark : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (n g w ℓ : ℕ) (J : Finset (Fin n × Fin n)),
    2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ → IsPrepPairSet n J →
    ∀ (P : List V) (A : Finset V), IsPath D P → A ⊆ P.toFinset → IsLinkedSet D A →
      prepNp n g w ℓ ≤ A.card →
      HasGoodWLPath D w ℓ ∨
        ∃ N : NodeSystem V n, IsNodeSystem D N ∧ (∃ C, IsPairLinkages D A N J g C) ∧
          ((∀ i, ∃ Q, IsPath D Q ∧ N.carrier i = listGraph Q ∧
              ∀ x ∈ N.arr i, ∀ y ∈ N.dep i, Precedes Q x y) ∨
           (∀ i, IsCycleSubgraph D (N.carrier i) ∧ N.arr i = (N.carrier i).verts ∧
              N.dep i = (N.carrier i).verts))

/-! ### Parameters (`eq:prep-density-identity`, `tab:prep-params`, `lem:prep-size`) -/

/-- `eq:prep-density-identity` (lines 5499-5502): "At this width, by (eq:dense-params) and (eq:gamma), we
have the identity `n_*(4w,δ) = w²γ(4w,δ)²`." Formalization: for `w, ℓ ≥ 1` and every real `δ` with
`IsDensDelta δ`, `densNStar (4w) (ℓ+4) δ = w² · densGamma (4w) (ℓ+4) δ²` (reals, at `L = ℓ + 4`). -/
def eq_prep_density_identity : Prop :=
  ∀ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w → 1 ≤ ℓ → IsDensDelta δ →
    densNStar (4 * w) (ℓ + 4) δ = (w : ℝ) ^ 2 * densGamma (4 * w) (ℓ + 4) δ ^ 2

/-- `eq:prep-thresholds` (lines 5531-5534, part of `lem:prep-size`):
"`m ≥ max(2g, n_*(4w,δ₀))`, `F = n_*(4w,δ₁) ≥ 8gN_I ≥ m`". Formalization: for `n ≥ 2` and `g, w, ℓ ≥ 1`,
with `n_*(4w,δ) = densNStar (4w) (ℓ+4) δ` (real): `max(2g, n_*(4w,δ₀)) ≤ m`, `F = n_*(4w,δ₁)`,
`8gN_I ≤ F` and `m ≤ 8gN_I`. -/
def eq_prep_thresholds : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    max (2 * (g : ℝ)) (densNStar (4 * w) (ℓ + 4) (prepDelta0 n)) ≤ prepM n g w ℓ ∧
    (prepF n g w ℓ : ℝ) = densNStar (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) ∧
    8 * g * prepNI n g w ℓ ≤ prepF n g w ℓ ∧ prepM n g w ℓ ≤ 8 * g * prepNI n g w ℓ

/-- `eq:prep-size` (lines 5536-5538, part of `lem:prep-size`): "`N_p(n,g,w,ℓ) ≤ 2^{263}w⁶L^{32}r^{25}`",
with `L = ℓ + 4` and `r` the number of row (R3). Formalization: for `n ≥ 2`, `g, w, ℓ ≥ 1`, in `ℕ`. -/
def eq_prep_size : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    prepNp n g w ℓ ≤ 2 ^ 263 * w ^ 6 * (ℓ + 4) ^ 32 * prepR n g w ℓ ^ 25

/-- `lem:prep-size` (lines 5528-5540): "Let `n ≥ 2` and `g,w,ℓ ≥ 1` be integers, and let `L = ℓ+4`. Then
all rows of `tab:prep-params` are defined, all numbers defined there except `δ₀`, `ρ₀`, and `δ₁` are
positive integers, `N_p(n,g,w,ℓ) ≥ 4`, (eq:prep-thresholds) and (eq:prep-size). In particular, `N_p` is
bounded by a polynomial in `n,g,w,ℓ`."

Formalization, first part (for all `n ≥ 2`, `g, w, ℓ ≥ 1`): "all rows are defined" is that `γ(4w,δ₀)` and
`γ(4w,δ₁)` are defined, that is, `IsDensDelta δ₀` and `IsDensDelta δ₁` (`1/δ` a positive integer: here
`1/δ₀ = 2n`, `1/δ₁ = 2r`); "positive integers": the real numbers `γ(4w,δ₀)` and `γ(4w,δ₁)` equal the
natural numbers `γ₀`, `γ₁`, and `γ₀, m, N_I, q₀, r, γ₁, F, K₁, n_g, Σ, N_p` (natural numbers by
definition) are positive; then `N_p ≥ 4`, (eq:prep-thresholds) and (eq:prep-size) as in
`eq_prep_thresholds` and `eq_prep_size`. Second part: there is a polynomial `p` in four variables with
natural coefficients such that `N_p(n,g,w,ℓ) ≤ p(n,g,w,ℓ)` for all `n ≥ 2`, `g, w, ℓ ≥ 1` (reading of
"bounded by a polynomial"; no degree is claimed). -/
def lem_prep_size : Prop :=
  (∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    IsDensDelta (prepDelta0 n) ∧ 1 / prepDelta0 n = ((2 * n : ℕ) : ℝ) ∧
    IsDensDelta (prepDelta1 n g w ℓ) ∧ 1 / prepDelta1 n g w ℓ = ((2 * prepR n g w ℓ : ℕ) : ℝ) ∧
    densGamma (4 * w) (ℓ + 4) (prepDelta0 n) = prepGamma0 n w ℓ ∧
    densGamma (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) = prepGamma1 n g w ℓ ∧
    0 < prepGamma0 n w ℓ ∧ 0 < prepM n g w ℓ ∧ 0 < prepNI n g w ℓ ∧ 0 < prepQ0 n g ∧
    0 < prepR n g w ℓ ∧ 0 < prepGamma1 n g w ℓ ∧ 0 < prepF n g w ℓ ∧ 0 < prepK1 n g w ℓ ∧
    0 < prepNg n g w ℓ ∧ 0 < prepSigma n g w ℓ ∧ 0 < prepNp n g w ℓ ∧
    4 ≤ prepNp n g w ℓ ∧
    (max (2 * (g : ℝ)) (densNStar (4 * w) (ℓ + 4) (prepDelta0 n)) ≤ prepM n g w ℓ ∧
      (prepF n g w ℓ : ℝ) = densNStar (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) ∧
      8 * g * prepNI n g w ℓ ≤ prepF n g w ℓ ∧ prepM n g w ℓ ≤ 8 * g * prepNI n g w ℓ) ∧
    prepNp n g w ℓ ≤ 2 ^ 263 * w ^ 6 * (ℓ + 4) ^ 32 * prepR n g w ℓ ^ 25) ∧
  ∃ p : MvPolynomial (Fin 4) ℕ, ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    prepNp n g w ℓ ≤ MvPolynomial.eval ![n, g, w, ℓ] p

/-- Proof of `lem:prep-size`, lines 5874-5876: "Since `1/δ₀ = 2n` is a positive integer, `γ₀` is defined
and is a positive integer by the facts stated after (eq:gamma), and hence so are the numbers `m`, `N_I`,
`q₀`, and `r` of rows (R1)-(R3). Then `1/δ₁ = 2r` is a positive integer, so, by the same facts, `γ₁` is
defined and is a positive integer, and hence so are the numbers `F`, `K₁`, `n_g`, `Σ`, and
`N_p(n,g,w,ℓ)` of rows (R5) and (R6). Thus, all rows of `tab:prep-params` are defined, and all numbers
defined there except `δ₀`, `ρ₀`, and `δ₁` are positive integers." Formalization as in the first part of
`lem_prep_size` (without `N_p ≥ 4`, the thresholds and the bound). -/
def lem_prep_size.step_1 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    IsDensDelta (prepDelta0 n) ∧ 1 / prepDelta0 n = ((2 * n : ℕ) : ℝ) ∧
    densGamma (4 * w) (ℓ + 4) (prepDelta0 n) = prepGamma0 n w ℓ ∧
    0 < prepGamma0 n w ℓ ∧ 0 < prepM n g w ℓ ∧ 0 < prepNI n g w ℓ ∧ 0 < prepQ0 n g ∧
    0 < prepR n g w ℓ ∧
    IsDensDelta (prepDelta1 n g w ℓ) ∧ 1 / prepDelta1 n g w ℓ = ((2 * prepR n g w ℓ : ℕ) : ℝ) ∧
    densGamma (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) = prepGamma1 n g w ℓ ∧
    0 < prepGamma1 n g w ℓ ∧ 0 < prepF n g w ℓ ∧ 0 < prepK1 n g w ℓ ∧
    0 < prepNg n g w ℓ ∧ 0 < prepSigma n g w ℓ ∧ 0 < prepNp n g w ℓ

/-- Proof of `lem:prep-size`, line 5877: "Moreover, `N_p ≥ 4`, since `K₁ ≥ 2`." Formalization: `2 ≤ K₁` and
`4 ≤ N_p`. -/
def lem_prep_size.step_2 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    2 ≤ prepK1 n g w ℓ ∧ 4 ≤ prepNp n g w ℓ

/-- Proof of `lem:prep-size`, line 5880: "By rows (R2) and (R3) and by the closed forms in
(eq:dense-params) and (eq:gamma) at width `4w`, we have `r ≥ γ₀ ≥ a(4w,δ₀) ≥ 2^{13}wL`." Formalization
(reals, `a(4w,δ₀) = densA (4w) (ℓ+4) δ₀`, `L = ℓ + 4`): `γ₀ ≤ r`, `a(4w,δ₀) ≤ γ₀`, `2^{13}wL ≤ a(4w,δ₀)`. -/
def lem_prep_size.step_3 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    prepGamma0 n w ℓ ≤ prepR n g w ℓ ∧
    densA (4 * w) (ℓ + 4) (prepDelta0 n) ≤ prepGamma0 n w ℓ ∧
    2 ^ 13 * (w : ℝ) * (ℓ + 4 : ℕ) ≤ densA (4 * w) (ℓ + 4) (prepDelta0 n)

/-- Proof of `lem:prep-size`, lines 5881-5884: "Therefore, since `4/δ₁ = 8r` by row (R4), we have
`a(4w,δ₁) = 8r`, `γ₁ = 2^{32}L⁴r³`." Formalization: `densA (4w) (ℓ+4) δ₁ = 8r` (real) and
`γ₁ = 2^{32}(ℓ+4)⁴r³` (natural numbers). -/
def lem_prep_size.step_4 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    densA (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) = 8 * (prepR n g w ℓ : ℝ) ∧
    prepGamma1 n g w ℓ = 2 ^ 32 * (ℓ + 4) ^ 4 * prepR n g w ℓ ^ 3

/-- Proof of `lem:prep-size`, line 5885: "and hence, by row (R5), `F = w²γ₁² ≥ γ₁ ≥ r`." -/
def lem_prep_size.step_5 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    prepGamma1 n g w ℓ ≤ prepF n g w ℓ ∧ prepR n g w ℓ ≤ prepGamma1 n g w ℓ

/-- Proof of `lem:prep-size`, line 5886: "By (eq:prep-density-identity) and rows (R1) and (R5), we have
`m ≥ max(2g,n_*(4w,δ₀))` and `F = n_*(4w,δ₁)`." (Reals, `n_*` at `L = ℓ + 4`.) -/
def lem_prep_size.step_6 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    max (2 * (g : ℝ)) (densNStar (4 * w) (ℓ + 4) (prepDelta0 n)) ≤ prepM n g w ℓ ∧
    (prepF n g w ℓ : ℝ) = densNStar (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ)

/-- Proof of `lem:prep-size`, lines 5887-5888: "Moreover, by rows (R2) and (R3), we have
`r = 8q₀N_I ≥ 8gN_I ≥ N_I ≥ m`. Together with `F ≥ r`, this proves (eq:prep-thresholds)." Formalization:
the chain `8gN_I ≤ r`, `N_I ≤ 8gN_I`, `m ≤ N_I` (`r = 8q₀N_I` is the definition). -/
def lem_prep_size.step_7 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    8 * g * prepNI n g w ℓ ≤ prepR n g w ℓ ∧ prepNI n g w ℓ ≤ 8 * g * prepNI n g w ℓ ∧
    prepM n g w ℓ ≤ prepNI n g w ℓ

/-- Proof of `lem:prep-size`, lines 5891-5896: "Using `K₁+2 ≤ 2K₁` and the values `K₁ = 2γ₁F` and
`F = w²γ₁²` of rows (R6) and (R5), we obtain
`N_p = n_gΣ ≤ 32rFK₁² = 2⁷rw⁶γ₁⁸ = 2^{263}w⁶L^{32}r^{25}`." (Natural numbers, `L = ℓ + 4`.) -/
def lem_prep_size.step_8 : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    prepK1 n g w ℓ + 2 ≤ 2 * prepK1 n g w ℓ ∧
    prepNp n g w ℓ ≤ 32 * prepR n g w ℓ * prepF n g w ℓ * prepK1 n g w ℓ ^ 2 ∧
    32 * prepR n g w ℓ * prepF n g w ℓ * prepK1 n g w ℓ ^ 2 =
      2 ^ 7 * prepR n g w ℓ * w ^ 6 * prepGamma1 n g w ℓ ^ 8 ∧
    2 ^ 7 * prepR n g w ℓ * w ^ 6 * prepGamma1 n g w ℓ ^ 8 =
      2 ^ 263 * w ^ 6 * (ℓ + 4) ^ 32 * prepR n g w ℓ ^ 25

/-- Proof of `lem:prep-size`, lines 5897-5898: "Finally, the formulas for `γ₀`, `m`, `N_I`, and `r`
involve only sums, products, fixed powers, and maxima of polynomial expressions in the inputs `n`, `g`,
`w`, and `ℓ`, so `r` is bounded by a polynomial in these inputs. Hence, by the bound above, `N_p` is
bounded by a polynomial in `n,g,w,ℓ`, as required." Formalization of the first sentence: there is a
polynomial `p` in four variables with natural coefficients with `r ≤ p(n,g,w,ℓ)` for all `n ≥ 2`,
`g, w, ℓ ≥ 1`. (The second sentence is the second part of `lem_prep_size`.) -/
def lem_prep_size.step_9 : Prop :=
  ∃ p : MvPolynomial (Fin 4) ℕ, ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    prepR n g w ℓ ≤ MvPolynomial.eval ![n, g, w, ℓ] p

/-! ### Segments, light blocks, and ears (Section 8.1, `sec:prep-ears`, lines 5545-5607) -/

/-- Lines 5554-5556 (well-definedness of the segments and blocks): "We begin by dividing the first
`N = n_gΣ` vertices of `A` along `P` into `n_g` consecutive groups of `Σ = 2F(K₁+2)` vertices. The subpath
of `P` from the first to the last vertex of group `i` is the segment `W_i`. We subdivide each group `i`
into `K₁+2` consecutive subgroups of `2F` vertices, and the subpaths of `P` that they span are, in order,
the blocks `X_{i,0},…,X_{i,K₁+1}` of `W_i`."

Formalization (under the standing assumptions): `A` has at least `n_gΣ` vertices along `P` (so the groups
exist); every segment is a path of `D` and a subpath (infix) of `P`, the segments appear along `P` in the
order of their indices; every block `X_{i,j}`, `0 ≤ j ≤ K₁+1`, is a path of `D` and a subpath of `W_i`;
and the blocks appear along `W_i` in the order of `j`. -/
def sec_prep_ears.segments_blocks : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J →
    I.ng * I.Sigma ≤ (aAlong I.P I.A).length ∧
    (∀ i < I.ng, IsPath D (I.seg i) ∧ I.seg i <:+: I.P) ∧
    (∀ i i', i < i' → i' < I.ng → ∀ x ∈ I.seg i, ∀ y ∈ I.seg i', Precedes I.P x y) ∧
    (∀ i < I.ng, ∀ j ≤ I.K1 + 1, IsPath D (I.block i j) ∧ I.block i j <:+: I.seg i) ∧
    (∀ i < I.ng, ∀ j < I.K1 + 1, ∀ x ∈ I.block i j, ∀ y ∈ I.block i (j + 1),
      Precedes (I.seg i) x y)

/-- Line 5557: "Thus, the segments are pairwise disjoint, and so are the blocks of each segment." -/
def sec_prep_ears.segments_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J →
    (∀ i < I.ng, ∀ i' < I.ng, i ≠ i' → Disjoint (I.seg i).toFinset (I.seg i').toFinset) ∧
    (∀ i < I.ng, ∀ j ≤ I.K1 + 1, ∀ j' ≤ I.K1 + 1, j ≠ j' →
      Disjoint (I.block i j).toFinset (I.block i j').toFinset)

/-- Line 5558: "Moreover, all segments and blocks start and end in `A`, and every block contains exactly
`2F` vertices of `A`." -/
def sec_prep_ears.segments_ends_in_A : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J →
    ∀ i < I.ng, ((∃ a ∈ I.A, StartsAt (I.seg i) a) ∧ ∃ a ∈ I.A, EndsAt (I.seg i) a) ∧
      ∀ j ≤ I.K1 + 1, (∃ a ∈ I.A, StartsAt (I.block i j) a) ∧ (∃ a ∈ I.A, EndsAt (I.block i j) a) ∧
        (I.A ∩ (I.block i j).toFinset).card = 2 * I.F

/-- Lines 5560-5561: "Next, we fix `i ∈ [n_g]` and choose a light block in `W_i`. Since `A` is a linked set,
there is a linkage of order `2F` from `A ∩ V(X_{i,K₁+1})` to `A ∩ V(X_{i,0})`, as these are disjoint sets of
size `2F`." -/
def sec_prep_ears.initial_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J →
    ∀ i < I.ng, ∃ R, IsXYLinkage D (I.A ∩ (I.block i (I.K1 + 1)).toFinset)
      (I.A ∩ (I.block i 0).toFinset) R ∧ R.card = 2 * I.F

/-- Lines 5568-5569: "These segments and blocks are pairwise disjoint, so `𝓠*_i` is a linkage. Moreover,
`𝓠*_i` is anchored by property (H2) after `def:anchored`, as its paths start and end in `A`." -/
def sec_prep_ears.Qstar : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J →
    ∀ i < I.ng, IsLinkage D (I.Qstar i) ∧ IsAnchored D I.A (I.Qstar i)

/-- Line 5570: "By `lem:reroute-exists`, we reroute the linkage of order `2F` found above to a
`𝓠*_i`-minimal linkage `𝓛_i` of order `2F` with the same sets of starts and ends". Formalization: under
the standing assumptions, every segment has a back-linkage (`IsBackLinkage`). -/
def sec_prep_ears.back_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ i < I.ng, ∃ L, IsBackLinkage D I i L

/-- Lines 5572-5573: "We now apply `lem:dense-anchored` with `𝓠* = 𝓠*_i`, `𝓡 = 𝓛_i`, `δ = δ₁`, and
`c = 2F`. The hypotheses of this lemma hold, since `𝓠*_i` is anchored, `𝓛_i` is `𝓠*_i`-minimal with all
starts and ends in `A`, `1/δ₁ = 2r` is an integer, and `2F ≥ n_*(4w,δ₁)` by (eq:prep-thresholds)."
Formalization: for a back-linkage `L` of `W_i`, the hypotheses of `lem_dense_anchored` with these values
hold (that `A` is a linked set with `A ⊆ V(D)` is part of the standing assumptions). -/
def sec_prep_ears.dense_hypotheses : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ i < I.ng, ∀ L, IsBackLinkage D I i L →
      IsAnchored D I.A (I.Qstar i) ∧ IsLinkage D L ∧ IsLinkMinimal (I.Qstar i) L ∧
      L.card = 2 * I.F ∧ starts L ⊆ I.A ∧ ends L ⊆ I.A ∧
      IsDensDelta I.delta1 ∧ 1 / I.delta1 = ((2 * I.r : ℕ) : ℝ) ∧
      densNStar (4 * I.w) (I.ℓ + 4) I.delta1 ≤ ((2 * I.F : ℕ) : ℝ)

/-- Line 5574: "Since `D` contains no good path of well-linked sets of width `w` and length `ℓ`, this lemma
implies that fewer than `γ₁·2F = K₁` paths of `𝓠*_i` meet at least `δ₁·2F = F/r` paths of `𝓛_i`, where the
equalities hold by (R4) and (R6)." Formalization: for a back-linkage `L` of `W_i`, fewer than `K₁` paths
`Q ∈ 𝓠*_i` satisfy `F ≤ r · (number of paths of L that Q meets)`. The two equalities are
`sec_prep_ears.few_heavy_params`. -/
def sec_prep_ears.few_heavy : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ i < I.ng, ∀ L, IsBackLinkage D I i L →
      ((I.Qstar i).filter (fun Q => I.F ≤ I.r * meetCount Q L)).card < I.K1

/-- Line 5574: "`γ₁·2F = K₁` ... `δ₁·2F = F/r`, where the equalities hold by (R4) and (R6)." Formalization
(reals): `γ(4w,δ₁) · 2F = K₁` with `γ(4w,δ₁) = densGamma (4w) (ℓ+4) δ₁`, and `δ₁ · 2F = F/r`. -/
def sec_prep_ears.few_heavy_params : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    densGamma (4 * w) (ℓ + 4) (prepDelta1 n g w ℓ) * (2 * prepF n g w ℓ : ℕ) = prepK1 n g w ℓ ∧
    prepDelta1 n g w ℓ * (2 * prepF n g w ℓ : ℕ) = (prepF n g w ℓ : ℝ) / prepR n g w ℓ

/-- Line 5575: "Hence, one of the `K₁` blocks `X_{i,1},…,X_{i,K₁}` meets fewer than `F/r` paths of `𝓛_i`,
and we choose such a block as the light block `X_i`." Formalization: for a back-linkage `L` of `W_i`,
some `j` with `1 ≤ j ≤ K₁` has `r · (number of paths of L that X_{i,j} meets) < F`. -/
def sec_prep_ears.light_block : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ i < I.ng, ∀ L, IsBackLinkage D I i L →
      ∃ j, 1 ≤ j ∧ j ≤ I.K1 ∧ I.r * meetCount (I.block i j) L < I.F

/-- Line 5576: "Similarly, the set `Bad_i` of the indices `i' ∈ [n_g] ∖ {i}` such that `W_{i'}` meets at
least `F/r` paths of `𝓛_i` has fewer than `K₁` elements". -/
def sec_prep_ears.bad_small : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ i < I.ng, ∀ L, IsBackLinkage D I i L →
      (I.badSet i L).card < I.K1

/-- Line 5580 (`par:prep-select`): "Every subgraph of `Θ` has at most `(K₁-1)` times as many edges as
vertices, since one end of every edge is bad for the other, and fewer than `K₁` indices are bad for any
given index." Formalization: for back-linkages `L` of all segments, every subgraph `H` of `Θ` satisfies
`|E(H)| ≤ (K₁ - 1)|V(H)|` (`K₁ ≥ 2` under the standing assumptions, so `K₁ - 1` is not truncated). -/
def par_prep_select.theta_sparse : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ L : ℕ → Finset (List V), I.IsBackLinkages D L →
      ∀ H : (I.Theta L).Subgraph, H.edgeSet.ncard ≤ (I.K1 - 1) * H.verts.ncard

/-- Line 5581, first part: "Hence, every non-empty subgraph of `Θ` has a vertex of degree at most `2K₁-2` in
that subgraph". -/
def par_prep_select.theta_degenerate : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ L : ℕ → Finset (List V), I.IsBackLinkages D L →
      ∀ H : (I.Theta L).Subgraph, H.verts.Nonempty →
        ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ 2 * I.K1 - 2

/-- Line 5581, second part: "and, by `obs:greedy`, `Θ` has an independent set of size at least
`n_g/(2K₁-1) > 4r`, since `n_g = 8rK₁`." Formalization: there is a set `S` of pairwise non-adjacent vertices
of `Θ` with `n_g/(2K₁-1) ≤ |S|` (real division), and `4r < n_g/(2K₁-1)`. -/
def par_prep_select.theta_independent : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ L : ℕ → Finset (List V), I.IsBackLinkages D L →
      ∃ S : Finset (Fin I.ng), (∀ a ∈ S, ∀ b ∈ S, ¬ (I.Theta L).Adj a b) ∧
        (I.ng : ℝ) / (2 * (I.K1 : ℝ) - 1) ≤ S.card ∧
        4 * (I.r : ℝ) < (I.ng : ℝ) / (2 * (I.K1 : ℝ) - 1)

/-- Line 5582: "We choose `r` indices of this independent set, none of which is bad for another, and we
renumber the chosen segments, their blocks, and their back-linkages by `[r]`." Formalization: for
back-linkages `L` of all segments there is a renumbering `σ` as in `IsSegmentChoice`. -/
def par_prep_select.choose : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ L : ℕ → Finset (List V), I.IsBackLinkages D L →
      ∃ σ : ℕ → ℕ, I.IsSegmentChoice L σ

/-- Lines 5586-5587: "For `i ∈ [r]`, let `W_i^-` and `W_i^+` be the subpaths of `W_i` strictly before and
strictly after its light block `X_i`. They contain `X_{i,0}` and `X_{i,K₁+1}`, respectively, and the vertex
sets of `W_i^-`, `X_i`, and `W_i^+` partition `V(W_i)`, in this order along `W_i`."

Formalization: for back-linkages, light blocks and a choice of segments, for every chosen `t < r`, with
`W_t = I.seg (σ t)`, `X_t = I.block (σ t) (lb (σ t))` and `W_t^∓ = I.Wminus/Wplus (σ t) (lb (σ t))`: `W_t` is
the concatenation `W_t^- ++ X_t ++ W_t^+` of the three lists (which, as `W_t` has no repeated vertex, says
that their vertex sets partition `V(W_t)` in this order), `X_{t,0}` is a subpath of `W_t^-`, and
`X_{t,K₁+1}` is a subpath of `W_t^+`. -/
def par_prep_select.W_pm : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ (L : ℕ → Finset (List V)) (lb σ : ℕ → ℕ),
      I.IsBackLinkages D L → I.IsLightChoice L lb → I.IsSegmentChoice L σ →
      ∀ t < I.r,
        I.seg (σ t) = I.Wminus (σ t) (lb (σ t)) ++ I.block (σ t) (lb (σ t)) ++ I.Wplus (σ t) (lb (σ t)) ∧
        I.block (σ t) 0 <:+: I.Wminus (σ t) (lb (σ t)) ∧
        I.block (σ t) (I.K1 + 1) <:+: I.Wplus (σ t) (lb (σ t))

/-- Lines 5590-5592: "For each `i ∈ [r]`, we discard from `𝓛_i` the paths that meet `X_i` or another chosen
segment. The light block `X_i` meets fewer than `F/r` paths of `𝓛_i`, and so does every other chosen
segment, since none of the chosen indices is bad for another. These are `r` paths, so we discard fewer
than `F` paths, and more than `F` of the `2F` paths of `𝓛_i` remain." Formalization: for back-linkages,
light blocks and a choice of segments, for every chosen `t < r`, fewer than `F` paths of the back-linkage of
`W_t` meet `X_t` or a chosen segment `W_s`, `s ≠ t`, and more than `F` paths remain (`remaining`). -/
def sec_prep_ears.discard : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ (L : ℕ → Finset (List V)) (lb σ : ℕ → ℕ),
      I.IsBackLinkages D L → I.IsLightChoice L lb → I.IsSegmentChoice L σ →
      ∀ t < I.r,
        ((L (σ t)).filter (fun Q => ¬ (Disjoint Q.toFinset (I.block (σ t) (lb (σ t))).toFinset ∧
          ∀ s < I.r, s ≠ t → Disjoint Q.toFinset (I.seg (σ s)).toFinset))).card < I.F ∧
        I.F < (I.remaining L lb σ t).card

/-- Line 5593: "Each remaining path starts on `X_{i,K₁+1}`, which lies in `W_i^+`, and ends on `X_{i,0}`,
which lies in `W_i^-`." -/
def sec_prep_ears.remaining_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ (L : ℕ → Finset (List V)) (lb σ : ℕ → ℕ),
      I.IsBackLinkages D L → I.IsLightChoice L lb → I.IsSegmentChoice L σ →
      ∀ t < I.r, ∀ Q ∈ I.remaining L lb σ t,
        (∃ x ∈ I.block (σ t) (I.K1 + 1), StartsAt Q x) ∧ (∃ y ∈ I.block (σ t) 0, EndsAt Q y) ∧
        (∃ x ∈ I.Wplus (σ t) (lb (σ t)), StartsAt Q x) ∧ (∃ y ∈ I.Wminus (σ t) (lb (σ t)), EndsAt Q y)

/-- Line 5594: "The trims of the remaining paths from `V(W_i^+)` to `V(W_i^-)` (see `def:trim`) are the
ears of `W_i`, and we fix a set `Ear_i` of `F` of them." Formalization: for back-linkages, light blocks and
a choice of segments, sets of `F` ears exist for all chosen segments (`IsEarChoice`). -/
def sec_prep_ears.ears_def : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n)),
    IsPrepStanding D I J → ∀ (L : ℕ → Finset (List V)) (lb σ : ℕ → ℕ),
      I.IsBackLinkages D L → I.IsLightChoice L lb → I.IsSegmentChoice L σ →
      ∃ E : ℕ → Finset (List V), I.IsEarChoice L lb σ E

/-- Line 5595: "The ears of `W_i` are pairwise disjoint, as subpaths of disjoint paths of `𝓛_i`."
Formalization: for every chosen `t < r`, `Ear_t` is a linkage of `D` (a set of pairwise disjoint paths of
`D`; that the ears are paths of `D` is part of their being subpaths of paths of `𝓛_t`). -/
def sec_prep_ears.ears_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ t < I.r, IsLinkage D (d.ears t)

/-- Line 5596: "As noted after `def:trim`, each ear meets `V(W_i^+)` only in its start and `V(W_i^-)` only in
its end." -/
def sec_prep_ears.ears_trim : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ t < I.r, ∀ e ∈ d.ears t,
      (∀ v ∈ e, v ∈ d.wplus I t → StartsAt e v) ∧ (∀ v ∈ e, v ∈ d.wminus I t → EndsAt e v)

/-- Line 5597: "Moreover, each ear misses `X_i` and every other chosen segment, as the remaining paths do."
-/
def sec_prep_ears.ears_miss : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ t < I.r, ∀ e ∈ d.ears t, Disjoint e.toFinset (d.lightBlock I t).toFinset ∧
      ∀ s < I.r, s ≠ t → Disjoint e.toFinset (d.cseg I s).toFinset

/-- `eq:prep-ear` (lines 5598-5601): "Since the vertex sets of `W_i^-`, `X_i`, and `W_i^+` partition `V(W_i)`,
each ear `e ∈ Ear_i` satisfies `V(e) ∩ 𝕎 = {st(e), en(e)}`, `st(e) ∈ V(W_i^+)`, `en(e) ∈ V(W_i^-)`."
Formalization: for every chosen `t < r` and `e ∈ Ear_t`, with `x = st(e)` and `y = en(e)`:
`V(e) ∩ 𝕎 = {x, y}`, `x ∈ V(W_t^+)` and `y ∈ V(W_t^-)` (`𝕎 = d.WWall I`). -/
def eq_prep_ear : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ t < I.r, ∀ e ∈ d.ears t, ∃ x y, StartsAt e x ∧ EndsAt e y ∧
      e.toFinset ∩ d.WWall I = {x, y} ∧ x ∈ d.wplus I t ∧ y ∈ d.wminus I t

/-! ### Connected or independent (Section 8.2, `sec:prep-conn`, lines 5610-5634) -/

/-- `prop:mader` (lines 5616-5619), the paper's form: "Let `q ≥ 1` be an integer. Every graph of average
degree at least `4q` has a `q`-connected subgraph."

Formalization: for a finite simple graph `G` with at least one vertex (the average degree
`d(G) = 2|E(G)|/|V(G)|` is defined only then) and `2|E(G)| ≥ 4q|V(G)|`, some subgraph `H` of `G` is
`q`-connected (`IsQConnected`). The source statements are `Paper.Cited.Diestel17_thm_1_4_3` and
`Paper.Cited.Mader72_kor_1`. -/
def prop_mader : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (q : ℕ),
    1 ≤ q → 0 < Fintype.card W → 4 * q * Fintype.card W ≤ 2 * G.edgeFinset.card →
    ∃ H : G.Subgraph, IsQConnected H q

/-- `lem:prep-conn` (lines 5623-5625): "The graph `Ξ` has a `q₀`-connected subgraph or an independent set
of size `2N_I`." Formalization: under the standing assumptions and for the construction `d`, the graph
`Ξ = d.Xi I` on `Fin r` has a `q₀`-connected subgraph, or a set of exactly `2N_I` pairwise non-adjacent
vertices. -/
def lem_prep_conn : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    (∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0) ∨
      ∃ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧ S.card = 2 * I.NI

/-- Proof of `lem:prep-conn`, lines 5628-5629: "We may assume that `Ξ` has no `q₀`-connected subgraph, since
otherwise we are done. Then, by `prop:mader`, every non-empty subgraph of `Ξ` has average degree less than
`4q₀`, and hence it has a vertex of degree at most `4q₀-1` in that subgraph." Formalization: if `Ξ` has no
`q₀`-connected subgraph, then every non-empty subgraph `H` of `Ξ` has `2|E(H)| < 4q₀|V(H)|` and a vertex
with at most `4q₀ - 1` neighbours in `H`. -/
def lem_prep_conn.step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    (¬ ∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0) →
    ∀ H : (d.Xi I).Subgraph, H.verts.Nonempty →
      2 * H.edgeSet.ncard < 4 * I.q0 * H.verts.ncard ∧
      ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ 4 * I.q0 - 1

/-- Proof of `lem:prep-conn`, lines 5630-5632: "We apply `obs:greedy` to `Ξ` with `d = 4q₀-1`. Since `Ξ` has
`r` vertices, we obtain an independent set of at least `r/(4q₀) = 2N_I` vertices". Formalization: if every
non-empty subgraph of `Ξ` has a vertex of degree at most `4q₀ - 1` in it, then `Ξ` has a set of pairwise
non-adjacent vertices of size at least `r/(4q₀)` (real division). The equality is
`lem_prep_conn.step_2_param`. -/
def lem_prep_conn.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    (∀ H : (d.Xi I).Subgraph, H.verts.Nonempty →
      ∃ v ∈ H.verts, (H.neighborSet v).ncard ≤ 4 * I.q0 - 1) →
    ∃ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) ∧
      (I.r : ℝ) / (4 * (I.q0 : ℝ)) ≤ S.card

/-- Proof of `lem:prep-conn`, line 5631: "`r/(4q₀) = 2N_I`, where the equality holds by row (R3)." -/
def lem_prep_conn.step_2_param : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    (prepR n g w ℓ : ℝ) / (4 * (prepQ0 n g : ℝ)) = 2 * (prepNI n g w ℓ : ℝ)

/-! ### The open outcome (Section 8.3, `sec:prep-open`, lines 5636-5689) -/

/-- `lem:prep-open-system` (lines 5642-5644): "If `Ξ` has a `q₀`-connected subgraph, then `D` contains a node
system on `n` nodes whose carriers are paths, with pair linkages `𝓒_{hh'}` of order `g` for `𝒥`."
Formalization: every carrier is the subgraph `listGraph Q` formed by a path `Q` of `D`; pair linkages as in
`IsPairLinkages` (anchored w.r.t. `A`). -/
def lem_prep_open_system : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    (∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0) →
    ∃ N : NodeSystem V I.n, IsNodeSystem D N ∧
      (∀ h, ∃ Q, IsPath D Q ∧ N.carrier h = listGraph Q) ∧ ∃ C, IsPairLinkages D I.A N J I.g C

/-- Lines 5472-5473 (the remark after `thm:pair-preparation`, `sec_prep.carriers_remark`), for the proof of
`lem:prep-open-system`: "in our proof, the carriers are either all paths, with every arrival preceding every
departure, or all cycles ... (see ... the proofs of `lem:prep-open-system,lem:prep-closed`)". The proof of
`lem:prep-open-system` gives carriers `D_h = W_{u_h}` that are paths on which "every arrival precedes every
departure" (line 5650). Formalization: the conclusion of `lem_prep_open_system`, in which, for every node
`h`, the carrier is the subgraph formed by a path `Q` of `D` on which every arrival precedes every
departure. -/
def lem_prep_open_system.carriers : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    (∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0) →
    ∃ N : NodeSystem V I.n, IsNodeSystem D N ∧
      (∀ h, ∃ Q, IsPath D Q ∧ N.carrier h = listGraph Q ∧
        ∀ x ∈ N.arr h, ∀ y ∈ N.dep h, Precedes Q x y) ∧
      ∃ C, IsPairLinkages D I.A N J I.g C

/-- Proof of `lem:prep-open-system`, lines 5647-5648: "Let `Ξ'` be a `q₀`-connected subgraph of `Ξ`. Since
`|V(Ξ')| > q₀ = n+g`, we can choose an `n`-element set `U = {u₁,…,u_n} ⊆ V(Ξ')`." Formalization: an
injective map `u` from the nodes to `V(Ξ')` exists. -/
def lem_prep_open_system.step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ Ξ' : (d.Xi I).Subgraph, IsQConnected Ξ' I.q0 →
      ∃ u : Fin I.n → Fin I.r, Function.Injective u ∧ ∀ h, u h ∈ Ξ'.verts

/-- Proof of `lem:prep-open-system`, lines 5649-5652: "For `h ∈ [n]`, let `D_h = W_{u_h}`,
`z_h = en(W_{u_h}^-)`, `Arr_h = en(Ear_{u_h})`, and `Dep_h = st(Ear_{u_h})`. By (eq:prep-ear), the arrivals
lie on `W_{u_h}^-` and the departures on `W_{u_h}^+`, so every arrival precedes every departure on `D_h`.
Hence, within `D_h`, every arrival can reach the last vertex `z_h` of `W_{u_h}^-`, and `z_h` can reach every
departure. Since the segments are pairwise disjoint, the paths `D_1,…,D_n` form a node system with
`𝕏 = 𝕎(U)`."

Formalization: in the open setting (`IsOpenSetting`), there is a node system `N` with carriers the
subgraphs formed by the chosen segments `W_{u_h}`, which are paths of `D` ("the paths `D_1,…,D_n`"), roots
the last vertices of `W_{u_h}^-`, `Arr_h` the set of the ends and `Dep_h` the set of the starts of the ears
of `u_h`; `𝕏 = 𝕎(U)` for `U` the image of `u`; and every arrival precedes every departure on `W_{u_h}`. -/
def lem_prep_open_system.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∃ N : NodeSystem V I.n,
      (∀ h, IsPath D (d.cseg I (u h)) ∧ N.carrier h = listGraph (d.cseg I (u h)) ∧
        EndsAt (d.wminus I (u h)) (N.root h) ∧
        N.arr h = ends (d.ears (u h)) ∧ N.dep h = starts (d.ears (u h))) ∧
      IsNodeSystem D N ∧ N.XX = d.WW I (Finset.univ.image u) ∧
      ∀ h, ∀ x ∈ N.arr h, ∀ y ∈ N.dep h, Precedes (d.cseg I (u h)) x y

/-- Proof of `lem:prep-open-system`, lines 5655-5659: "We fix distinct `i,j ∈ U`, and we construct a linkage
of order `g` from the set `S = st(Ear_i)` of the starts of the ears of `i` to the set `T = en(Ear_j)` of the
ends of the ears of `j`. Let `D_U = D-(𝕎(U) ∖ (S ∪ T))`. By `prop:menger`, it suffices to find an
`S`-`T`-path in `D_U-Y` for every set `Y` of fewer than `g` vertices, since then `D_U` has an `S`-`T`-linkage
of order `g`. The trims of the paths of this linkage from `S` to `T` (see `def:trim`) then form an
`S`-`T`-linkage of order `g` whose paths meet `S ∪ T` only at their ends. By the definition of `D_U`, the only
vertices of `D_U` in `𝕏 = 𝕎(U)` are those of `S ∪ T`, so these trims meet `𝕏` only at their ends."

Formalization: in the open setting (`IsOpenSetting`, `U` the image of `u`), for distinct `i, j ∈ U`, with
`S = st(Ear_i)`, `T = en(Ear_j)` and `D_U = D - (𝕎(U) ∖ (S ∪ T))`: if for every vertex set `Y` with
`|Y| < g` the digraph `D_U - Y` contains an `S`-`T`-path, then (1) `D_U` has an `S`-`T`-linkage `R` of order
`g`; (2) the trims of its paths from `S` to `T` (`linkTrim R S T`, `def:trim`) form an `S`-`T`-linkage of
`D_U` of order `g` whose paths meet `S ∪ T` only at their first or last vertex; and (3) these trims meet
`𝕎(U)` only at their first or last vertex. (That the trims also form an `S`-`T`-linkage of `D`, as used in
`lem_prep_open_system.step_7`, holds since `D_U` is a subgraph of `D`.) -/
def lem_prep_open_system.step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ i j : Fin I.r, i ∈ Finset.univ.image u → j ∈ Finset.univ.image u → i ≠ j →
      (∀ Y : Finset V, Y.card < I.g →
        ∃ Q, IsPath ((D.deleteVerts (d.WW I (Finset.univ.image u) \
            (starts (d.ears i) ∪ ends (d.ears j)))).deleteVerts Y) Q ∧
          IsXYPath (starts (d.ears i)) (ends (d.ears j)) Q) →
      ∃ R, IsXYLinkage (D.deleteVerts (d.WW I (Finset.univ.image u) \
            (starts (d.ears i) ∪ ends (d.ears j)))) (starts (d.ears i)) (ends (d.ears j)) R ∧
        R.card = I.g ∧
        IsXYLinkage (D.deleteVerts (d.WW I (Finset.univ.image u) \
            (starts (d.ears i) ∪ ends (d.ears j)))) (starts (d.ears i)) (ends (d.ears j))
          (linkTrim R (starts (d.ears i)) (ends (d.ears j))) ∧
        (linkTrim R (starts (d.ears i)) (ends (d.ears j))).card = I.g ∧
        (∀ Q ∈ linkTrim R (starts (d.ears i)) (ends (d.ears j)), ∀ v ∈ Q,
          v ∈ starts (d.ears i) ∪ ends (d.ears j) → StartsAt Q v ∨ EndsAt Q v) ∧
        ∀ Q ∈ linkTrim R (starts (d.ears i)) (ends (d.ears j)), ∀ v ∈ Q,
          v ∈ d.WW I (Finset.univ.image u) → StartsAt Q v ∨ EndsAt Q v

/-- Proof of `lem:prep-open-system`, lines 5661-5664: "Let `Y` be a set of fewer than `g` vertices. We delete
from `Ξ'` the vertices of `U ∖ {i,j}` and every relay whose segment meets `Y`. Since the segments are
pairwise disjoint, we delete at most `n-2+|Y| < q₀` vertices. As `Ξ'` is `q₀`-connected, the remaining graph
is connected, so it contains a path `i = x₀,…,x_p = j` whose inner vertices are relays with segments disjoint
from `Y`."

Formalization: in the open setting, for distinct `i, j ∈ U` and `|Y| < g`, there is a list `x = x₀, …, x_p`
without repetitions, from `i` to `j`, whose consecutive entries are adjacent in `Ξ'`, and whose inner entries
are vertices of `Ξ'` outside `U` (relays) whose segments are disjoint from `Y`. The count "we delete at
most `n-2+|Y|` vertices" is part of this step (it is how the step applies the `q₀`-connectivity); the
inequality `n-2+|Y| < q₀` between the parameters is `lem_prep_open_system.step_4_param`. -/
def lem_prep_open_system.step_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ i j : Fin I.r, i ∈ Finset.univ.image u → j ∈ Finset.univ.image u → i ≠ j →
    ∀ Y : Finset V, Y.card < I.g →
      ∃ x : List (Fin I.r), x.head? = some i ∧ x.getLast? = some j ∧ x.Nodup ∧
        x.IsChain (fun a b => Ξ'.Adj a b) ∧
        ∀ y ∈ (x.drop 1).dropLast, y ∈ Ξ'.verts ∧ y ∉ Finset.univ.image u ∧
          Disjoint (d.cseg I y).toFinset Y

/-- Proof of `lem:prep-open-system`, line 5663: "we delete at most `n-2+|Y| < q₀` vertices", where
`|Y| < g` (line 5661) and `q₀ = n+g` (row (R3)). Formalization: for `n ≥ 2`, `g ≥ 1` and every natural
number `y < g` (the size of `Y`), `n - 2 + y < q₀` (in `ℕ`; `n - 2` is exact since `n ≥ 2`). -/
def lem_prep_open_system.step_4_param : Prop :=
  ∀ n g : ℕ, 2 ≤ n → 1 ≤ g → ∀ y : ℕ, y < g → n - 2 + y < prepQ0 n g

/-- Proof of `lem:prep-open-system`, line 5666: "For every `x ∈ [r]`, the ears of `Ear_x` are pairwise
disjoint, so at most `|Y|` of them meet `Y`." Formalization: in the open setting, for every chosen segment
`x` and every vertex set `Y` with `|Y| < g` (the set `Y` fixed at line 5661), at most `|Y|` ears of `Ear_x`
have a vertex in `Y`. -/
def lem_prep_open_system.step_5_meet_Y : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ x : Fin I.r, ∀ Y : Finset V, Y.card < I.g →
      ((d.ears x).filter (fun e => ¬ Disjoint e.toFinset Y)).card ≤ Y.card

/-- Proof of `lem:prep-open-system`, lines 5667-5669: "Consider any edge `x_sx_{s+1}` of this path. ... On
the other hand, fewer than `2Fg` pairs in `Ear_{x_s} × Ear_{x_{s+1}}` contain an ear that meets `Y`".
Formalization: in the open setting, for an edge `x y` of `Ξ'` and a vertex set `Y` with `|Y| < g`, fewer
than `2Fg` pairs `(e, e') ∈ Ear_x × Ear_y` have `e` or `e'` meeting `Y` (all pairs of the product are
counted, not only the meeting ones). -/
def lem_prep_open_system.step_5_bad_pairs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ x y : Fin I.r, Ξ'.Adj x y → ∀ Y : Finset V, Y.card < I.g →
      ((d.ears x ×ˢ d.ears y).filter
        (fun p => ¬ Disjoint p.1.toFinset Y ∨ ¬ Disjoint p.2.toFinset Y)).card < 2 * I.F * I.g

/-- Proof of `lem:prep-open-system`, lines 5666-5671: "For every `x ∈ [r]`, the ears of `Ear_x` are pairwise
disjoint, so at most `|Y|` of them meet `Y`. Consider any edge `x_sx_{s+1}` of this path. Since `x_s` and
`x_{s+1}` are adjacent in `Ξ`, at least `ρ₀F²` pairs in `Ear_{x_s} × Ear_{x_{s+1}}` meet. On the other hand,
fewer than `2Fg` pairs in `Ear_{x_s} × Ear_{x_{s+1}}` contain an ear that meets `Y`, and `2Fg ≤ ρ₀F²` by
(eq:prep-thresholds), since `ρ₀ = 1/(4N_I)`. Hence, we can choose ears `e_s ∈ Ear_{x_s}` and
`e'_{s+1} ∈ Ear_{x_{s+1}}` that avoid `Y` and meet at a vertex `v_s`. By (eq:prep-ear), and since `W_{x_s}`
and `W_{x_{s+1}}` are disjoint, the vertex `v_s` lies outside `𝕎`."

Formalization: in the open setting, for an edge `x y` of `Ξ'` (an edge of the path of step 4) and `|Y| < g`,
there are ears `e ∈ Ear_x`, `e' ∈ Ear_y` disjoint from `Y` with a common vertex `v ∉ 𝕎`. The inequality
`2Fg ≤ ρ₀F²` is `lem_prep_open_system.step_5_param`; the two counts of lines 5666-5669 are
`lem_prep_open_system.step_5_meet_Y` and `lem_prep_open_system.step_5_bad_pairs`. -/
def lem_prep_open_system.step_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ x y : Fin I.r, Ξ'.Adj x y → ∀ Y : Finset V, Y.card < I.g →
      ∃ e ∈ d.ears x, ∃ e' ∈ d.ears y, Disjoint e.toFinset Y ∧ Disjoint e'.toFinset Y ∧
        ∃ v ∈ e, v ∈ e' ∧ v ∉ d.WWall I

/-- Proof of `lem:prep-open-system`, line 5669: "`2Fg ≤ ρ₀F²` by (eq:prep-thresholds), since
`ρ₀ = 1/(4N_I)`." (Reals.) -/
def lem_prep_open_system.step_5_param : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    2 * (prepF n g w ℓ : ℝ) * g ≤ prepRho0 n g w ℓ * (prepF n g w ℓ : ℝ) ^ 2

/-- Proof of `lem:prep-open-system`, lines 5673-5679: "We now build a walk from `S` to `T`. It starts at
`st(e₀) ∈ S` and follows `e₀` to `v₀`. At each inner relay `x_s`, it follows `e'_s` from `v_{s-1}` to its end
on `W_{x_s}^-`, then `W_{x_s}` forward to the start of `e_s` on `W_{x_s}^+`, and then `e_s` to `v_s`. Finally,
it follows `e'_p` from `v_{p-1}` to its end, which lies in `T`. This walk avoids `Y`, since the chosen ears and
the segments of the inner relays avoid `Y`. Moreover, it meets `𝕎(U)` only in its first and last vertices,
since the segments that it traverses belong to relays and every ear meets `𝕎` only at its own ends. Hence,
this walk lies in `D_U-Y`, and so `D_U-Y` contains the required `S`-`T`-path by `obs:walk-path`."

Formalization: in the open setting, for distinct `i, j ∈ U`, `|Y| < g`, and a list `x` as in step 4 (from `i`
to `j`, inner entries relays of `Ξ'` outside `U` with segments disjoint from `Y`), if for every two
consecutive entries `a, b` of `x` there are ears `e ∈ Ear_a`, `e' ∈ Ear_b` disjoint from `Y` with a common
vertex outside `𝕎` (the ears of step 5), then `D_U - Y` contains an `S`-`T`-path (`S = st(Ear_i)`,
`T = en(Ear_j)`). -/
def lem_prep_open_system.step_6 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ i j : Fin I.r, i ∈ Finset.univ.image u → j ∈ Finset.univ.image u → i ≠ j →
    ∀ Y : Finset V, Y.card < I.g →
    ∀ x : List (Fin I.r), x.head? = some i → x.getLast? = some j → x.Nodup →
      x.IsChain (fun a b => Ξ'.Adj a b) →
      (∀ y ∈ (x.drop 1).dropLast, y ∈ Ξ'.verts ∧ y ∉ Finset.univ.image u ∧
        Disjoint (d.cseg I y).toFinset Y) →
      (∀ a b, [a, b] <:+: x → ∃ e ∈ d.ears a, ∃ e' ∈ d.ears b, Disjoint e.toFinset Y ∧
        Disjoint e'.toFinset Y ∧ ∃ v ∈ e, v ∈ e' ∧ v ∉ d.WWall I) →
      ∃ Q, IsPath ((D.deleteVerts (d.WW I (Finset.univ.image u) \
          (starts (d.ears i) ∪ ends (d.ears j)))).deleteVerts Y) Q ∧
        IsXYPath (starts (d.ears i)) (ends (d.ears j)) Q

/-- Proof of `lem:prep-open-system`, lines 5680-5681: "We repeat this construction with `(i,j) = (u_h,u_{h'})`
for every `(h,h') ∈ 𝒥`. For each such pair, we have `S = Dep_h` and `T = Arr_{h'}`, so we obtain a
`Dep_h`-`Arr_{h'}`-linkage `𝓒_{hh'}` of order `g` whose paths meet `𝕏` only at their ends." Formalization:
in the open setting, for every `(h,h') ∈ J` there is an `st(Ear_{u_h})`-`en(Ear_{u_{h'}})`-linkage of `D` of
order `g` whose paths meet `𝕎(U)` (`U` the image of `u`) only at their first or last vertex. -/
def lem_prep_open_system.step_7 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ hh ∈ J, ∃ C, IsXYLinkage D (starts (d.ears (u hh.1))) (ends (d.ears (u hh.2))) C ∧
      C.card = I.g ∧ ∀ Q ∈ C, ∀ v ∈ Q, v ∈ d.WW I (Finset.univ.image u) → StartsAt Q v ∨ EndsAt Q v

/-- Proof of `lem:prep-open-system`, lines 5684-5685: "Distinct ears of a segment are subpaths of distinct
paths of its back-linkage, and the paths of the back-linkage start and end in `A`." Formalization: in the
open setting, for every chosen segment `t`: there is a map `q` that assigns to every ear `e ∈ Ear_t` a path
`q e` of the back-linkage `𝓛_t` (`d.backLink (d.chosen t)`) of which `e` is a subpath (`e = (q e)[x,y]` for
vertices `x` preceding `y` on `q e`), and `q` is injective on `Ear_t` (distinct ears lie on distinct paths);
and every path of `𝓛_t` starts in `A` and ends in `A`. -/
def lem_prep_open_system.step_8_ears_subpaths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ t : Fin I.r,
      (∃ q : List V → List V,
        (∀ e ∈ d.ears t, q e ∈ d.backLink (d.chosen t) ∧
          ∃ x y, Precedes (q e) x y ∧ e = subpath (q e) x y) ∧
        Set.InjOn q (d.ears t : Set (List V))) ∧
      ∀ Q ∈ d.backLink (d.chosen t), (∃ a ∈ I.A, StartsAt Q a) ∧ ∃ a ∈ I.A, EndsAt Q a

/-- Proof of `lem:prep-open-system`, lines 5683-5686: "It remains to show that each linkage `𝓒_{hh'}` is
anchored. Its starts are the starts of distinct ears of `Ear_{u_h}`, and its ends are the ends of distinct
ears of `Ear_{u_{h'}}`. Distinct ears of a segment are subpaths of distinct paths of its back-linkage, and
the paths of the back-linkage start and end in `A`. Hence, `𝓒_{hh'}` is anchored by property (H3) after
`def:anchored`, applied with `𝓠₁ = 𝓛_{u_h}` and `𝓠₂ = 𝓛_{u_{h'}}`." Formalization: in the open setting, for
`(h,h') ∈ J`, every `st(Ear_{u_h})`-`en(Ear_{u_{h'}})`-linkage of `D` is anchored. The sentence of lines
5684-5685 is `lem_prep_open_system.step_8_ears_subpaths`. -/
def lem_prep_open_system.step_8 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r),
    IsOpenSetting D I J d Ξ' u →
    ∀ hh ∈ J, ∀ C, IsXYLinkage D (starts (d.ears (u hh.1))) (ends (d.ears (u hh.2))) C →
      IsAnchored D I.A C

/-! ### The closed outcome (Section 8.4, `sec:prep-closed`, lines 5691-5857) -/

/-- `lem:prep-cycles` (lines 5699-5702): "Let `I ⊆ [r]` be an independent set of `Ξ` with `|I| = 2N_I`.
Then there are a set `I' ⊆ I` with `|I'| ≥ N_I` and ears `e_b ∈ Ear_b`, `b ∈ I'`, such that, for every
`b ∈ I'`, the union `C_b` of `P[en(e_b),st(e_b)]` and `e_b` is a cycle of `D` that contains `X_b`, and the
cycles `C_b`, `b ∈ I'`, are pairwise disjoint." Formalization: `S` (the paper's `I`) is a set of `2N_I`
pairwise non-adjacent vertices of `Ξ`; the conclusion is `PrepData.IsEarCycleFamily` for `S' ⊆ S` (the
paper's `I'`) with `|S'| ≥ N_I`. -/
def lem_prep_cycles : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
      ∃ S' ⊆ S, I.NI ≤ S'.card ∧ ∃ e : Fin I.r → List V, d.IsEarCycleFamily D I S' e

/-- Proof of `lem:prep-cycles`, lines 5705-5706: "For every `i ∈ I`, we choose an ear `e_i ∈ Ear_i`
independently and uniformly at random. Since `I` is independent in the graph `Ξ` (see `par:prep-ear-graph`),
any two of the chosen ears meet with probability less than `ρ₀`." Formalization: in the uniform finite
probability space `d.earChoices I S` of the choices, for distinct `b, c ∈ S` the proportion of the choices
`ω` with `ω b` and `ω c` meeting is less than `ρ₀`. -/
def lem_prep_cycles.step_1a : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
      ∀ b ∈ S, ∀ c ∈ S, b ≠ c →
        (((d.earChoices I S).filter (fun ω => ∃ v ∈ ω b, v ∈ ω c)).card : ℝ) /
          (d.earChoices I S).card < I.rho0

/-- Proof of `lem:prep-cycles`, lines 5707-5710: "Hence, the expected number of pairs of indices whose chosen
ears meet is less than `C(2N_I,2)ρ₀`". Formalization: the average over the choices `ω` of the number of pairs
`b < c` in `S` whose chosen ears meet (`earMeetPairs`) is less than `C(2N_I,2) · ρ₀`. The computation
`C(2N_I,2)ρ₀ = (2N_I-1)/4 < N_I/2` is `lem_prep_cycles.step_1_param`. -/
def lem_prep_cycles.step_1b : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
      (∑ ω ∈ d.earChoices I S, ((earMeetPairs S ω).card : ℝ)) / (d.earChoices I S).card <
        ((2 * I.NI).choose 2 : ℝ) * I.rho0

/-- Proof of `lem:prep-cycles`, line 5709: "`C(2N_I,2)ρ₀ = (2N_I-1)/4 < N_I/2`." (Reals.) -/
def lem_prep_cycles.step_1_param : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    ((2 * prepNI n g w ℓ).choose 2 : ℝ) * prepRho0 n g w ℓ = (2 * (prepNI n g w ℓ : ℝ) - 1) / 4 ∧
    (2 * (prepNI n g w ℓ : ℝ) - 1) / 4 < (prepNI n g w ℓ : ℝ) / 2

/-- Proof of `lem:prep-cycles`, lines 5711-5713: "We fix a choice with fewer than `N_I/2` such pairs, and we
delete one index from each of them. At least `N_I` indices remain, and we let `I'` be the set of these
indices. Their chosen ears are pairwise disjoint." Formalization: there is a choice `ω` with fewer than
`N_I/2` meeting pairs and a set `S' ⊆ S` with `|S'| ≥ N_I` whose chosen ears are pairwise disjoint. -/
def lem_prep_cycles.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
      ∃ ω ∈ d.earChoices I S, ((earMeetPairs S ω).card : ℝ) < (I.NI : ℝ) / 2 ∧
        ∃ S' ⊆ S, I.NI ≤ S'.card ∧
          ∀ b ∈ S', ∀ c ∈ S', b ≠ c → Disjoint (ω b).toFinset (ω c).toFinset

/-- Proof of `lem:prep-cycles`, lines 5715-5716: "For every `b ∈ I'`, the subpath `P[en(e_b),st(e_b)]` runs
through `X_b` and meets `e_b` only at its ends, by (eq:prep-ear). Thus, their union `C_b` is a cycle that
contains `X_b`." Formalization: after step 2 (a set `S' ⊆ S` and ears `e b ∈ Ear_b`, `b ∈ S'`, pairwise
disjoint), for every `b ∈ S'` with `x = st(e_b)`, `y = en(e_b)`: `X_b` is a subpath of `P[y, x]`,
`V(P[y,x]) ∩ V(e_b) = {x, y}`, `C_b = earCycleGraph P e_b` is a cycle of `D`, and `X_b` (as a subgraph) is a
subgraph of `C_b`. -/
def lem_prep_cycles.step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
    ∀ S' ⊆ S, I.NI ≤ S'.card → ∀ e : Fin I.r → List V, (∀ b ∈ S', e b ∈ d.ears b) →
      (∀ b ∈ S', ∀ c ∈ S', b ≠ c → Disjoint (e b).toFinset (e c).toFinset) →
      ∀ b ∈ S',
        (∃ x y, StartsAt (e b) x ∧ EndsAt (e b) y ∧ d.lightBlock I b <:+: subpath I.P y x ∧
          (subpath I.P y x).toFinset ∩ (e b).toFinset = {x, y}) ∧
        IsCycleSubgraph D (earCycleGraph I.P (e b)) ∧
        (listGraph (d.lightBlock I b)).IsSubgraph (earCycleGraph I.P (e b))

/-- Proof of `lem:prep-cycles`, line 5717: "Finally, the cycles `C_b`, `b ∈ I'`, are pairwise disjoint,
since the segments are disjoint, the chosen ears are disjoint, and each ear avoids every other segment."
Formalization: after step 2, for distinct `b, c ∈ S'` the cycles `C_b`, `C_c` are vertex-disjoint. -/
def lem_prep_cycles.step_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
    ∀ S' ⊆ S, I.NI ≤ S'.card → ∀ e : Fin I.r → List V, (∀ b ∈ S', e b ∈ d.ears b) →
      (∀ b ∈ S', ∀ c ∈ S', b ≠ c → Disjoint (e b).toFinset (e c).toFinset) →
      ∀ b ∈ S', ∀ c ∈ S', b ≠ c → VDisjoint (earCycleGraph I.P (e b)) (earCycleGraph I.P (e c))

/-- `lem:prep-closed` (lines 5728-5731): "Let `I ⊆ [r]` be an independent set of `Ξ` with `|I| = 2N_I`. Then
`D` contains a node system on `n` nodes whose carriers are cycles, with pair linkages `𝓒_{ij}` of order `g`
for `𝒥`." Formalization: every carrier is a cycle of `D` (`IsCycleSubgraph`); pair linkages as in
`IsPairLinkages` (anchored w.r.t. `A`). -/
def lem_prep_closed : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
      ∃ N : NodeSystem V I.n, IsNodeSystem D N ∧ (∀ i, IsCycleSubgraph D (N.carrier i)) ∧
        ∃ C, IsPairLinkages D I.A N J I.g C

/-- Lines 5472-5473 (the remark after `thm:pair-preparation`, `sec_prep.carriers_remark`), for the proof of
`lem:prep-closed`: "in our proof, the carriers are either all paths ..., or all cycles, with
`Arr_i = Dep_i = V_i` (see ... the proofs of `lem:prep-open-system,lem:prep-closed`)". The proof of
`lem:prep-closed` lets "`D_i = C_{π(i)}`, with an arbitrary root `z_i`, and ... `Arr_i = Dep_i = V_i = V(D_i)`"
(line 5842). Formalization: the conclusion of `lem_prep_closed`, in which every carrier is a cycle of `D`
with `Arr_i = Dep_i = V(D_i)`. -/
def lem_prep_closed.carriers : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V), IsPrepStanding D I J → IsPrepData D I d →
    ∀ S : Finset (Fin I.r), (∀ a ∈ S, ∀ b ∈ S, ¬ (d.Xi I).Adj a b) → S.card = 2 * I.NI →
      ∃ N : NodeSystem V I.n, IsNodeSystem D N ∧
        (∀ i, IsCycleSubgraph D (N.carrier i) ∧ N.arr i = (N.carrier i).verts ∧
          N.dep i = (N.carrier i).verts) ∧
        ∃ C, IsPairLinkages D I.A N J I.g C

/-- Proof of `lem:prep-closed`, lines 5738-5739: "For every `b ∈ I'`, let `s_b = st(e_b)`, and let `s_b^-` be
its predecessor on `P`. We cut `C_b` at the arc of `P` entering `s_b` and obtain the path
`X'_b = C_b[s_b,s_b^-]`, which has vertex set `V(C_b)`." Formalization: in the closed setting, for `b ∈ S'`,
`X'_b = cutCycle P e_b` is a path of `D` with vertex set `V(C_b)`, it starts at `s_b = st(e_b)`, and it ends at
the predecessor `y` of `s_b` on `P` (`[y, s_b]` is a subpath of `P`). -/
def lem_prep_closed.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ b ∈ S', IsPath D (cutCycle I.P (e b)) ∧
      (cutCycle I.P (e b)).toFinset = (earCycleGraph I.P (e b)).verts ∧
      ∃ x y, StartsAt (e b) x ∧ StartsAt (cutCycle I.P (e b)) x ∧ EndsAt (cutCycle I.P (e b)) y ∧
        [y, x] <:+: I.P

/-- Proof of `lem:prep-closed`, line 5740: "Since the cycles are pairwise disjoint, `𝓩 = {X'_b | b ∈ I'}` is a
linkage." Formalization: `zLink P S' e` is a linkage of `D`, and the paths `X'_b`, `X'_c` of distinct
`b, c ∈ S'` are disjoint. -/
def lem_prep_closed.step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    IsLinkage D (zLink I.P S' e) ∧
      ∀ b ∈ S', ∀ c ∈ S', b ≠ c → Disjoint (cutCycle I.P (e b)).toFinset (cutCycle I.P (e c)).toFinset

/-- Proof of `lem:prep-closed`, line 5742: "Moreover, `s_b` lies on `W_b^+` by (eq:prep-ear), and `W_b^+` lies
after `X_b` on `W_b`, so both `s_b` and `s_b^-` lie on `W_b`." Formalization: in the closed setting, for
`b ∈ S'`, `x = s_b = st(e_b)` and its predecessor `y = s_b^-` on `P` (line 5738: `[y, x]` is a subpath of
`P`): `x` is a vertex of `W_b^+`, and `x` and `y` are vertices of `W_b`. -/
def lem_prep_closed.step_4_on_segment : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ b ∈ S', ∀ x y, StartsAt (e b) x → [y, x] <:+: I.P →
      x ∈ d.wplus I b ∧ x ∈ d.cseg I b ∧ y ∈ d.cseg I b

/-- Proof of `lem:prep-closed`, lines 5741-5743: "The segments `W_b`, `b ∈ I'`, are pairwise disjoint paths that
start and end in `A`. Moreover, `s_b` lies on `W_b^+` by (eq:prep-ear), and `W_b^+` lies after `X_b` on
`W_b`, so both `s_b` and `s_b^-` lie on `W_b`. Hence, `𝓩` is anchored by property (H3) after
`def:anchored`, applied with `𝓠₁ = 𝓠₂ = {W_b | b ∈ I'}`, and we may take the paths `P[st(W_b),s_b]` as its
heads and the paths `P[s_b^-,en(W_b)]` as its tails." Formalization: in the closed setting, `zLink P S' e` is
anchored, and there are a family of heads and a family of tails of it (`IsHeadFamily`, `IsTailFamily`) in
which, for every `b ∈ S'`, the head at `s_b = st(e_b)` is `P[st(W_b), s_b]` and the tail at `s_b^- = en(X'_b)`
is `P[s_b^-, en(W_b)]`. As `W_b` is a subpath of `P` that contains `s_b` and `s_b^-`, these subpaths of `P`
are written as the subpaths `W_b[st(W_b), s_b] = densPrefixTo W_b s_b` and
`W_b[s_b^-, en(W_b)] = densSuffixFrom W_b s_b^-` of `W_b` (the forms in which `item_H3` gives them). The
sentence of line 5742 (`s_b` and `s_b^-` lie on `W_b`) is `lem_prep_closed.step_4_on_segment`. -/
def lem_prep_closed.step_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    IsAnchored D I.A (zLink I.P S' e) ∧
    (∃ head : V → List V, IsHeadFamily D I.A (zLink I.P S' e) head ∧
      ∀ b ∈ S', ∀ x, StartsAt (e b) x → head x = densPrefixTo (d.cseg I b) x) ∧
    ∃ tail : V → List V, IsTailFamily D I.A (zLink I.P S' e) tail ∧
      ∀ b ∈ S', ∀ y, EndsAt (cutCycle I.P (e b)) y → tail y = densSuffixFrom (d.cseg I b) y

/-- Proof of `lem:prep-closed`, lines 5744-5745: "Each light block `X_b ⊆ C_b` contains `2F` vertices of `A`,
and `2F ≥ m` by (eq:prep-thresholds). Hence, we can choose a portal set `A_b ⊆ A ∩ V(X_b)` of size `m` on
every cycle." Formalization: portal sets as in `PrepData.IsPortalChoice` exist. -/
def lem_prep_closed.step_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e → ∃ Ab : Fin I.r → Finset V, d.IsPortalChoice I S' Ab

/-- Proof of `lem:prep-closed`, lines 5821-5822: "For every `b ≠ c` in `I'`, since `A` is linked, there is an
`A_b`-`A_c`-linkage of order `m`, and `lem:reroute-exists` turns it into a `𝓩`-minimal `A_b`-`A_c`-linkage
`𝓡_{bc}` of order `m`." -/
def lem_prep_closed.step_6 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e → ∀ Ab : Fin I.r → Finset V, d.IsPortalChoice I S' Ab →
      ∀ b ∈ S', ∀ c ∈ S', b ≠ c →
        ∃ R, IsXYLinkage D (Ab b) (Ab c) R ∧ R.card = I.m ∧ IsLinkMinimal (zLink I.P S' e) R

/-- Proof of `lem:prep-closed`, line 5824: "Note that `𝓩` and `𝓡_{bc}` satisfy the hypotheses of
`lem:dense-anchored`, since `𝓩` is anchored, `𝓡_{bc}` is `𝓩`-minimal and starts and ends in `A`, `1/δ₀ = 2n`
is an integer, and `m ≥ n_*(4w,δ₀)` by (eq:prep-thresholds)." Formalization: in the closed setting, for
portal sets and portal linkages and distinct `b, c ∈ S'`, the hypotheses of `lem_dense_anchored` with
`𝓠* = 𝓩` (`zLink P S' e`), `𝓡 = 𝓡_{bc}`, `δ = δ₀` and `c = m` hold: `𝓩` is anchored, `𝓡_{bc}` is a linkage of
`D`, it is `𝓩`-minimal, it has order `m`, its starts and ends lie in `A`, `δ₀` is admissible
(`IsDensDelta`), `1/δ₀ = 2n`, and `n_*(4w,δ₀) ≤ m` (reals, at `L = ℓ + 4`). That `A` is a linked set with
`A ⊆ V(D)` is part of the standing assumptions. -/
def lem_prep_closed.dense_hypotheses : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ b ∈ S', ∀ c ∈ S', b ≠ c →
        IsAnchored D I.A (zLink I.P S' e) ∧ IsLinkage D (Rl b c) ∧
        IsLinkMinimal (zLink I.P S' e) (Rl b c) ∧ (Rl b c).card = I.m ∧
        starts (Rl b c) ⊆ I.A ∧ ends (Rl b c) ⊆ I.A ∧
        IsDensDelta I.delta0 ∧ 1 / I.delta0 = ((2 * I.n : ℕ) : ℝ) ∧
        densNStar (4 * I.w) (I.ℓ + 4) I.delta0 ≤ (I.m : ℝ)

/-- `eq:prep-heavy-cycles` (proof of `lem:prep-closed`, lines 5823-5828): "Let `𝓗_{bc}` be the set of the
indices `d` for which `X'_d` meets at least `δ₀m` paths of `𝓡_{bc}`. Note that `𝓩` and `𝓡_{bc}` satisfy the
hypotheses of `lem:dense-anchored`, since `𝓩` is anchored, `𝓡_{bc}` is `𝓩`-minimal and starts and ends in
`A`, `1/δ₀ = 2n` is an integer, and `m ≥ n_*(4w,δ₀)` by (eq:prep-thresholds). Since `D` contains no good
path, we have, by `lem:dense-anchored`, `|𝓗_{bc}| < γ₀m`." Formalization: in the closed setting, for portal
sets and portal linkages, `|𝓗_{bc}| < γ₀m` for distinct `b, c ∈ S'` (`PrepInput.heavySet`). The sentence
"Note that `𝓩` and `𝓡_{bc}` satisfy the hypotheses of `lem:dense-anchored` ..." (line 5824) is the separate
step `lem_prep_closed.dense_hypotheses`. -/
def eq_prep_heavy_cycles : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ b ∈ S', ∀ c ∈ S', b ≠ c → (I.heavySet S' e Rl b c).card < I.gamma0 * I.m

/-- Proof of `lem:prep-closed`, lines 5831-5836: "For every `i ∈ [n]`, we choose `π(i) ∈ I'` independently and
uniformly at random. We want to avoid the events `π(i) = π(j)` for `i < j`, which we call collisions, and,
for `(i,j) ∈ 𝒥` and `k ∉ {i,j}`, the heavy events `π(i) ≠ π(j)` and `π(k) ∈ 𝓗_{π(i)π(j)}`. By
(eq:prep-heavy-cycles), conditioned on the values of `π(i)` and `π(j)`, a heavy event has probability at
most `γ₀m/|I'| ≤ 1/(128n)`, and the same bound holds for collisions."

Formalization: `μ = prepSelectionMeasure n S'` (product of uniform measures on `S'`); (1) for `(i,j) ∈ J`,
`k ∉ {i,j}` and all `b, c ∈ S'`, the conditional probability (Mathlib's `cond`) of the heavy event given
`π(i) = b ∧ π(j) = c` is at most `γ₀m/|S'|`; (2) `γ₀m/|S'| ≤ 1/(128n)`; (3) reading of "the same bound holds
for collisions": every collision has probability at most `1/(128n)` (conditioned on both values a
collision has probability `0` or `1`, so the bound is meant for its probability). -/
def lem_prep_closed.step_8 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      (∀ ij ∈ J, ∀ k : Fin I.n, k ≠ ij.1 → k ≠ ij.2 → ∀ b c : S',
        (cond (prepSelectionMeasure I.n S') {π | π ij.1 = b ∧ π ij.2 = c}).real
            (prepEventSet S' (I.heavySet S' e Rl) (ij.1, ij.2, some k)) ≤
          (I.gamma0 * I.m : ℝ) / S'.card) ∧
      (I.gamma0 * I.m : ℝ) / S'.card ≤ 1 / (128 * (I.n : ℝ)) ∧
      ∀ i j : Fin I.n, i < j →
        (prepSelectionMeasure I.n S').real (prepEventSet S' (I.heavySet S' e Rl) (i, j, none)) ≤
          1 / (128 * (I.n : ℝ))

/-- Proof of `lem:prep-closed`, lines 5837-5839: "Each variable occurs in at most `n-1+3(n-2)+3n/2 < 6n`
events, namely, in collisions, in heavy events for pairs containing its index, and in heavy events in which
its index is the third index. Indeed, each index occurs in at most three pairs of `𝒥`, and hence
`2|𝒥| ≤ 3n`. Every event is determined by at most three variables, so it shares a variable with at most `18n`
other events."

Formalization (in the closed setting, with portal sets and portal linkages, and the events of
`prepEventLabels` with the sets `𝓗 = I.heavySet S' e Rl`): (1) every node `i` lies in the variable set
(`prepEventVars`) of at most `n-1+3(n-2)+3n/2` events (real), and this number is less than `6n`; (2)
`2|J| ≤ 3n`; (3) every event has at most three variables, and at most `18n` other events share a variable with
it; (4) every event is determined by its variables: two selections that agree on them are both in the event
or both outside it. -/
def lem_prep_closed.step_9 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      (∀ i : Fin I.n, (((prepEventLabels I.n J).filter (fun E => i ∈ prepEventVars E)).card : ℝ) ≤
        ((I.n : ℝ) - 1) + 3 * ((I.n : ℝ) - 2) + 3 * (I.n : ℝ) / 2) ∧
      ((I.n : ℝ) - 1) + 3 * ((I.n : ℝ) - 2) + 3 * (I.n : ℝ) / 2 < 6 * (I.n : ℝ) ∧
      2 * J.card ≤ 3 * I.n ∧
      (∀ E ∈ prepEventLabels I.n J, (prepEventVars E).card ≤ 3 ∧
        ((prepEventLabels I.n J).filter
          (fun E' => E' ≠ E ∧ ¬ Disjoint (prepEventVars E) (prepEventVars E'))).card ≤ 18 * I.n) ∧
      ∀ E ∈ prepEventLabels I.n J, ∀ π π' : Fin I.n → S', (∀ x ∈ prepEventVars E, π x = π' x) →
        (π ∈ prepEventSet S' (I.heavySet S' e Rl) E ↔ π' ∈ prepEventSet S' (I.heavySet S' e Rl) E)

/-- Proof of `lem:prep-closed`, line 5840: "Moreover, every event is mutually independent of the family of all
other events with which it shares no variable." Formalization: in the closed setting, with portal sets and
portal linkages, under `μ = prepSelectionMeasure n S'`, for every event `E` the σ-algebra generated by `E` is
independent (Mathlib's `ProbabilityTheory.Indep`) of the σ-algebra generated by the events `E' ≠ E` whose
variable sets are disjoint from that of `E` (mutual independence: `E` is independent of every event of the
algebra generated by that family). -/
def lem_prep_closed.step_9_indep : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ E ∈ prepEventLabels I.n J,
        Indep (MeasurableSpace.generateFrom {prepEventSet S' (I.heavySet S' e Rl) E})
          (MeasurableSpace.generateFrom {s | ∃ E' ∈ prepEventLabels I.n J, E' ≠ E ∧
            Disjoint (prepEventVars E) (prepEventVars E') ∧ s = prepEventSet S' (I.heavySet S' e Rl) E'})
          (prepSelectionMeasure I.n S')

/-- Proof of `lem:prep-closed`, line 5841: "`e(18n+1)/(128n) ≤ 19e/128 < 1`" (for `n ≥ 2`; `e` is Euler's
number, `Real.exp 1`). -/
def lem_prep_closed.step_10_param : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    Real.exp 1 * (18 * (n : ℝ) + 1) / (128 * (n : ℝ)) ≤ 19 * Real.exp 1 / 128 ∧
    19 * Real.exp 1 / 128 < 1

/-- Proof of `lem:prep-closed`, line 5841: "Since `e(18n+1)/(128n) ≤ 19e/128 < 1`, `prop:lll`, applied with
`18n` and `1/(128n)` in the roles of `d` and `p`, gives us a choice of `π` for which no collision and no heavy
event occurs." Formalization: in the closed setting, for portal sets and portal linkages, some selection
`π : Fin n → S'` lies in none of the events. -/
def lem_prep_closed.step_10 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∃ π : Fin I.n → S', ∀ E ∈ prepEventLabels I.n J, π ∉ prepEventSet S' (I.heavySet S' e Rl) E

/-- Proof of `lem:prep-closed`, lines 5842-5844: "For every node `i`, we let `D_i = C_{π(i)}`, with an arbitrary
root `z_i`, and we let `Arr_i = Dep_i = V_i = V(D_i)`. Since no collision occurs, these cycles are pairwise
disjoint, so they form a node system. Moreover, since neither a collision nor a heavy event occurs, we have
`π(k) ∉ 𝓗_{π(i)π(j)}` for every `(i,j) ∈ 𝒥` and every `k ∉ {i,j}`." Formalization: for a selection `π` in
none of the events, there is a node system with carriers `C_{π(i)}` and `Arr_i = Dep_i = V(C_{π(i)})`, and
`π(k) ∉ 𝓗_{π(i)π(j)}` for `(i,j) ∈ J`, `k ∉ {i,j}`. -/
def lem_prep_closed.step_11 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ π : Fin I.n → S', (∀ E ∈ prepEventLabels I.n J, π ∉ prepEventSet S' (I.heavySet S' e Rl) E) →
        (∃ N : NodeSystem V I.n,
          (∀ i, N.carrier i = earCycleGraph I.P (e (π i).1) ∧
            N.arr i = (earCycleGraph I.P (e (π i).1)).verts ∧
            N.dep i = (earCycleGraph I.P (e (π i).1)).verts) ∧ IsNodeSystem D N) ∧
        ∀ ij ∈ J, ∀ k : Fin I.n, k ≠ ij.1 → k ≠ ij.2 →
          (π k).1 ∉ I.heavySet S' e Rl (π ij.1).1 (π ij.2).1

/-- Proof of `lem:prep-closed`, lines 5847-5848: "Given `(i,j) ∈ 𝒥`, we delete from `𝓡_{π(i)π(j)}` every path
that meets a selected cycle other than `D_i` and `D_j`. By the choice of `π`, at most `(n-2)δ₀m < m/2` paths
are deleted, so more than `m/2 ≥ g` paths remain, of which we keep `g`." Formalization: for a selection `π`
in none of the events and `(i,j) ∈ J`, with `R = 𝓡_{π(i)π(j)}` and `Del = PrepInput.closedDeleted` (the paths
of `R` meeting some `C_{π(k)}`, `k ∉ {i,j}`): `|Del| ≤ (n-2)δ₀m` (real), more than `m/2` paths of `R` are not
deleted, and at least `g` of them. The inequalities `(n-2)δ₀m < m/2` and `m/2 ≥ g` are
`lem_prep_closed.step_12_param`. -/
def lem_prep_closed.step_12 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ π : Fin I.n → S', (∀ E ∈ prepEventLabels I.n J, π ∉ prepEventSet S' (I.heavySet S' e Rl) E) →
        ∀ ij ∈ J,
          ((I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2).card : ℝ) ≤
              ((I.n : ℝ) - 2) * I.delta0 * I.m ∧
          (I.m : ℝ) / 2 < ((Rl (π ij.1).1 (π ij.2).1 \
              I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2).card : ℝ) ∧
          I.g ≤ (Rl (π ij.1).1 (π ij.2).1 \
              I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2).card

/-- Proof of `lem:prep-closed`, line 5848: "`(n-2)δ₀m < m/2`" and "`m/2 ≥ g`" (reals, `δ₀ = 1/(2n)`). -/
def lem_prep_closed.step_12_param : Prop :=
  ∀ n g w ℓ : ℕ, 2 ≤ n → 1 ≤ g → 1 ≤ w → 1 ≤ ℓ →
    ((n : ℝ) - 2) * prepDelta0 n * prepM n g w ℓ < (prepM n g w ℓ : ℝ) / 2 ∧
    (g : ℝ) ≤ (prepM n g w ℓ : ℝ) / 2

/-- Proof of `lem:prep-closed`, lines 5849-5851: "We trim each retained path `Q` from `V_i` to `V_j` (see
`def:trim`) and write the trim as `Q[x_Q,y_Q]`. These trims form `𝓒_{ij}`, and they meet `𝕏` only at their ends.
Indeed, by the note after `def:trim`, each trim meets the two cycles that it joins only at its ends, and it
avoids the other selected cycles, as the retained paths do." Formalization: for a selection `π` in none of the
events, `(i,j) ∈ J`, and a set `Ret` of `g` retained (not deleted) paths of `𝓡_{π(i)π(j)}`, the trims
`linkTrim Ret V_i V_j` (with `V_i = V(C_{π(i)})`) form a `V_i`-`V_j`-linkage of `D` of order `g` whose paths
meet `𝕏 = ⋃_k V(C_{π(k)})` only at their first or last vertex. -/
def lem_prep_closed.step_13 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ π : Fin I.n → S', (∀ E ∈ prepEventLabels I.n J, π ∉ prepEventSet S' (I.heavySet S' e Rl) E) →
        ∀ ij ∈ J, ∀ Ret : Finset (List V),
          Ret ⊆ Rl (π ij.1).1 (π ij.2).1 \
            I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2 →
          Ret.card = I.g →
          IsXYLinkage D (earCycleGraph I.P (e (π ij.1).1)).verts (earCycleGraph I.P (e (π ij.2).1)).verts
              (linkTrim Ret (earCycleGraph I.P (e (π ij.1).1)).verts
                (earCycleGraph I.P (e (π ij.2).1)).verts) ∧
            (linkTrim Ret (earCycleGraph I.P (e (π ij.1).1)).verts
                (earCycleGraph I.P (e (π ij.2).1)).verts).card = I.g ∧
            ∀ Q ∈ linkTrim Ret (earCycleGraph I.P (e (π ij.1).1)).verts
                (earCycleGraph I.P (e (π ij.2).1)).verts,
              ∀ v ∈ Q, v ∈ Finset.univ.biUnion (fun k => (earCycleGraph I.P (e (π k).1)).verts) →
                StartsAt Q v ∨ EndsAt Q v

/-- Proof of `lem:prep-closed`, lines 5853-5855: "Finally, each trim `Q[x_Q,y_Q]` lies on its own retained path
`Q`, and the retained paths start and end in `A`. Thus, `𝓒_{ij}` is anchored by property (H3) after
`def:anchored`, applied with the set of the retained paths as both `𝓠₁` and `𝓠₂`, and we may take the paths
`Q[st(Q),x_Q]` as its heads and the paths `Q[y_Q,en(Q)]` as its tails." Formalization: in the setting of
`lem_prep_closed.step_13`, the linkage of the trims is anchored. -/
def lem_prep_closed.step_14 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ (Ab : Fin I.r → Finset V) (Rl : Fin I.r → Fin I.r → Finset (List V)),
      d.IsPortalChoice I S' Ab → IsPortalLinkages D I S' e Ab Rl →
      ∀ π : Fin I.n → S', (∀ E ∈ prepEventLabels I.n J, π ∉ prepEventSet S' (I.heavySet S' e Rl) E) →
        ∀ ij ∈ J, ∀ Ret : Finset (List V),
          Ret ⊆ Rl (π ij.1).1 (π ij.2).1 \
            I.closedDeleted e (fun k => (π k).1) (Rl (π ij.1).1 (π ij.2).1) ij.1 ij.2 →
          Ret.card = I.g →
          IsAnchored D I.A (linkTrim Ret (earCycleGraph I.P (e (π ij.1).1)).verts
            (earCycleGraph I.P (e (π ij.2).1)).verts)

/-- `fig:prep-cut-cycle` (caption, lines 5810-5817): "The cycle `C_b` consists of the ear `e_b` and the subpath
`P[en(e_b),s_b]` of the segment `W_b`, where `s_b = st(e_b)`. ... Deleting the arc of `P` entering `s_b` gives
the path `X'_b = C_b[s_b,s_b^-]`, which runs from `s_b` along `e_b` and then along `P[en(e_b),s_b^-]` through
the light block `X_b`. The head `P[st(W_b),s_b]` starts in `A`, and the tail `P[s_b^-,en(W_b)]` ends in `A`.
Both lie on `W_b` and overlap `X'_b`, which `def:anchored` allows. The portal set `A_b` (ringed) consists of
`m` of the `2F` vertices of `A` on `X_b`."

Formalization: in the closed setting, for `b ∈ S'` with `x = s_b = st(e_b)`, `y' = en(e_b)` and
`y = en(X'_b) = s_b^-`: `P[y', x]` is a subpath of `W_b`; `X_b` is a subpath of `X'_b`; the head
`W_b[st(W_b), x] = P[st(W_b), x]` is a subpath of `W_b` starting in `A` and has the vertex `x` in common with
`X'_b`; the tail `W_b[y, en(W_b)]` is a subpath of `W_b` ending in `A` and has `y` in common with `X'_b`; and
`X_b` contains exactly `2F` vertices of `A`. (Colours and the schematic layout are not claims.) -/
def fig_prep_cut_cycle : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (I : PrepInput V) (J : Finset (Fin I.n × Fin I.n))
    (d : PrepData V) (S S' : Finset (Fin I.r)) (e : Fin I.r → List V),
    IsClosedSetting D I J d S S' e →
    ∀ b ∈ S', ∀ x y' y, StartsAt (e b) x → EndsAt (e b) y' → EndsAt (cutCycle I.P (e b)) y →
      subpath I.P y' x <:+: d.cseg I b ∧
      d.lightBlock I b <:+: cutCycle I.P (e b) ∧
      (densPrefixTo (d.cseg I b) x <:+: d.cseg I b ∧
        (∃ a ∈ I.A, StartsAt (densPrefixTo (d.cseg I b) x) a) ∧
        x ∈ densPrefixTo (d.cseg I b) x ∧ x ∈ cutCycle I.P (e b)) ∧
      (densSuffixFrom (d.cseg I b) y <:+: d.cseg I b ∧
        (∃ a ∈ I.A, EndsAt (densSuffixFrom (d.cseg I b) y) a) ∧
        y ∈ densSuffixFrom (d.cseg I b) y ∧ y ∈ cutCycle I.P (e b)) ∧
      (I.A ∩ (d.lightBlock I b).toFinset).card = 2 * I.F

end Paper.Statements
