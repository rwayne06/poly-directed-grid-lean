import Paper.Defs.Stage3b
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Statements of Section 13, second part (`sec:s3-pairing` to the end of the proof of `thm:stage3`,
main.tex lines 8819-9889)

Every claim of the range is a `def … : Prop`. Claims made "in the setting of `def:s3-oneshift-refs`"
quantify over all data of that setting (`S3Refs`, with `S3Refs.IsSetting`), so over all choices of the
orders, of the linkages `𝓛_i` and of the labelling. The extra instance `[Inhabited V]` only provides the
value of `a_i(λ)` and `b_i(λ)` for empty segments, which do not occur in a setting (`S3Refs.a`).

Conventions (see `Paper.Defs.Stage3b`): bijections between label sets are `↥X ≃ ↥Y`, `ψ ∘ φ` is
`φ.trans ψ`, `φ⁻¹` is `φ.symm`; `𝔖_r` is `Equiv.Perm (Fin r)` with `[r]` represented by `Fin r`
(index `c` of the paper is `c - 1`), and its product is composition from right to left, as in the paper.
-/

namespace Paper.Statements

open Paper.Defs

/-! ## `sec:s3-pairing`: reference labels, fibers, patterns, words -/

/-- `def:s3-oneshift-refs` (line 8841): "we choose a linkage `𝓛_i` that realizes the identity matching
`a^i_c ↦ b^i_c` (it exists, since one-shift routing includes the identity matching)."

Formalization: if ordered sets `a = [a_1, …, a_N]` and `b = [b_1, …, b_N]` of a digraph `F` have one-shift
routing in `F` (`HasOneShiftRouting`, `def:s3-ordered`(ii)), then `F` has a linkage with `N` paths that
contains, for every pair `(a_c, b_c)` (the pairs of `a` and `b` zipped), a path from `a_c` to `b_c`. -/
def def_s3_oneshift_refs.identity_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (a b : List V), HasOneShiftRouting F a b →
    ∃ L : Finset (List V), IsLinkage F L ∧ L.card = a.length ∧
      ∀ e ∈ (a.zip b).toFinset, ∃ Q ∈ L, StartsAt Q e.1 ∧ EndsAt Q e.2

/-- `def:s3-oneshift-refs` (line 8847) and line 8852, well-definedness (tacit): "The local order `<_i` is
the order of the labels induced by their entrance vertices" and "Let `pos_i(λ)` be the position of `λ` in
`<_i`" presuppose that `<_i` is a linear order of the labels `[N]`.

Formalization: in the setting, for every cluster index `i ∈ [m]`, `pos_i` is a bijection from `[N]` onto
`[N]`, and `λ <_i λ'` holds exactly when `pos_i(λ) < pos_i(λ')` (`λ, λ' ∈ [N]`). -/
def def_s3_oneshift_refs.local_order : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ i ∈ Finset.Icc 1 s.m,
      Set.BijOn (s.pos i) (Finset.Icc 1 s.N : Set ℕ) (Finset.Icc 1 s.N : Set ℕ) ∧
      ∀ x ∈ Finset.Icc 1 s.N, ∀ y ∈ Finset.Icc 1 s.N, (s.lt i x y ↔ s.pos i x < s.pos i y)

/-- Line 8851: "Note that the segments `R^1_i, …, R^N_i` are the paths of `𝓛_i`, so `λ ↦ a_i(λ)` and
`λ ↦ b_i(λ)` are bijections from `[N]` onto `A(S_i)` and onto `B(S_i)`, respectively."

Formalization: for every `i ∈ [m]`, the set of the segments `R^λ_i` (`λ ∈ [N]`) is `𝓛_i`, and `a_i`, `b_i`
are bijections from `[N]` onto `A(S_i)` and `B(S_i)`. -/
def sec_s3_pairing.refs_bijective : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ i ∈ Finset.Icc 1 s.m,
      (Finset.Icc 1 s.N).image (fun x => s.seg x i) = s.L i ∧
      Set.BijOn (s.a i) (Finset.Icc 1 s.N : Set ℕ) (s.P.A i : Set V) ∧
      Set.BijOn (s.b i) (Finset.Icc 1 s.N : Set ℕ) (s.P.B i : Set V)

/-- Lines 8852-8853: "Then `a_i(λ) = a^i_{pos_i(λ)}`, and since `𝓛_i` realizes the identity matching, we
also have `b_i(λ) = b^i_{pos_i(λ)}`."

Formalization: `a^i_c` is the entry of index `c - 1` of the list `ordA i` (lists are indexed from `0`); for
`i ∈ [m]` and `λ ∈ [N]`. -/
def sec_s3_pairing.pos_formula : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ i ∈ Finset.Icc 1 s.m, ∀ x ∈ Finset.Icc 1 s.N,
      (s.ordA i)[s.pos i x - 1]? = some (s.a i x) ∧ (s.ordB i)[s.pos i x - 1]? = some (s.b i x)

/-- Line 8854: "For `i < m`, the reference `R^λ` passes from `S_i` to `S_{i+1}` along a path of `𝓟_i` from
`b_i(λ)` to `a_{i+1}(λ)`."

Formalization: for `λ ∈ [N]` and `1 ≤ i < m`, some path `Q ∈ 𝓟_i` from `b_i(λ)` to `a_{i+1}(λ)` is a
contiguous piece (`List.IsInfix`) of `R^λ`. -/
def sec_s3_pairing.refs_pass : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ x ∈ Finset.Icc 1 s.N, ∀ i, 1 ≤ i → i < s.m →
      ∃ Q ∈ s.P.P i, StartsAt Q (s.b i x) ∧ EndsAt Q (s.a (i + 1) x) ∧ Q <:+: s.ref x

/-- Line 8855: "By `def:s3-temporal`, the references are `N` pairwise disjoint paths in `D(𝓢,𝓟)`."
(`D(𝓢,𝓟)` is the part `D_{1,m}`.) -/
def sec_s3_pairing.refs_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    (∀ x ∈ Finset.Icc 1 s.N, IsPath (s.P.part 1 s.m) (s.ref x)) ∧
    ∀ x ∈ Finset.Icc 1 s.N, ∀ y ∈ Finset.Icc 1 s.N, x ≠ y →
      Disjoint (s.ref x).toFinset (s.ref y).toFinset

/-- Line 8856: "Moreover, for `g ≤ h`, the subpath `R^λ[a_g(λ), b_h(λ)]` lies in the part `D_{g,h}`, by
`lem:s3-parts`(iii)."

Formalization: for `1 ≤ g ≤ h ≤ m` and `λ ∈ [N]`, `a_g(λ)` precedes `b_h(λ)` on `R^λ` (so that the subpath
`R^λ[a_g(λ), b_h(λ)]` is defined; the two vertices are distinct since interfaces are disjoint), and this
subpath (`subpath`) is a path of `D_{g,h}`. -/
def sec_s3_pairing.refs_in_part : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ x ∈ Finset.Icc 1 s.N, ∀ g h, 1 ≤ g → g ≤ h → h ≤ s.m →
      Precedes (s.ref x) (s.a g x) (s.b h x) ∧
      IsPath (s.P.part g h) (subpath (s.ref x) (s.a g x) (s.b h x))

/-- (OS) (`item:s3-OS`, lines 8867-8871): "Let `i ∈ [m]`, let `X, Y ⊆ [N]`, let `x₀ ∈ X`, and let
`ψ : X → Y` be a bijection that fixes every `x ∈ X ∖ {x₀}`. Suppose that `pos_i(x₀) ≤ pos_i(ψ(x₀))`, and
that `pos_i(x) < pos_i(x₀)` or `pos_i(x) > pos_i(ψ(x₀))` for every `x ∈ X ∖ {x₀}`. Then
`ψ ∈ Φ_{i,i}(X,Y)`." -/
def item_s3_OS : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ i ∈ Finset.Icc 1 s.m, ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N →
    ∀ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) →
      s.pos i x₀ ≤ s.pos i (ψ x₀) →
      (∀ x : ↥X, x ≠ x₀ → s.pos i x < s.pos i x₀ ∨ s.pos i (ψ x₀) < s.pos i x) →
      ψ ∈ s.fiber i i X Y

/-- Justification of (OS) (lines 8872-8873): "Indeed, the pairs `(a_i(x), b_i(ψ(x)))` with `x ∈ X` form an
increasing partial matching from `A(S_i)` to `B(S_i)` consisting of identity pairs and at most one forward
shift. By `def:s3-ordered`(ii), this matching is realized in `S_i`, and hence `ψ ∈ Φ_{i,i}(X,Y)`."

Formalization: the first sentence, under the hypotheses of (OS), for the orders `ordA i`, `ordB i` of the
setting (`def:s3-ordered`: `IsPartialMatching`, `IsIncreasingMatching`, `IsIdentityPair`,
`IsForwardShift`; "at most one forward shift": any two forward shifts of the matching are equal). The
second sentence is the definition of one-shift routing and of realized bijections. -/
def item_s3_OS.step_matching : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ i ∈ Finset.Icc 1 s.m, ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N →
    ∀ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) →
      s.pos i x₀ ≤ s.pos i (ψ x₀) →
      (∀ x : ↥X, x ≠ x₀ → s.pos i x < s.pos i x₀ ∨ s.pos i (ψ x₀) < s.pos i x) →
      IsPartialMatching (s.ordA i) (s.ordB i)
          (Finset.univ.image (fun x : ↥X => (s.a i x, s.b i (ψ x)))) ∧
      IsIncreasingMatching (s.ordA i) (s.ordB i)
          (Finset.univ.image (fun x : ↥X => (s.a i x, s.b i (ψ x)))) ∧
      (∀ e ∈ Finset.univ.image (fun x : ↥X => (s.a i x, s.b i (ψ x))),
        IsIdentityPair (s.ordA i) (s.ordB i) e ∨ IsForwardShift (s.ordA i) (s.ordB i) e) ∧
      (∀ e ∈ Finset.univ.image (fun x : ↥X => (s.a i x, s.b i (ψ x))),
        ∀ e' ∈ Finset.univ.image (fun x : ↥X => (s.a i x, s.b i (ψ x))),
          IsForwardShift (s.ordA i) (s.ordB i) e → IsForwardShift (s.ordA i) (s.ordB i) e' → e = e')

/-- `lem:s3-join-pairings`(i) (`item:s3-join-id`, line 8880): "In the setting of `def:s3-oneshift-refs`,
let `X, Y, Z ⊆ [N]` be sets of the same size `r`. (i) For every interval `[g,h]`, the identity map of `X`
lies in `Φ_{g,h}(X,X)`." -/
def item_s3_join_id : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 s.N → ∀ g h, s.IsInterval g h →
      Equiv.refl ↥X ∈ s.fiber g h X X

/-- `lem:s3-join-pairings`(ii) (`item:s3-join-comp`, line 8881): "If `1 ≤ g ≤ h < h' ≤ m`,
`φ ∈ Φ_{g,h}(X,Y)`, and `ψ ∈ Φ_{h+1,h'}(Y,Z)`, then `ψ ∘ φ ∈ Φ_{g,h'}(X,Z)`" (`X, Y, Z ⊆ [N]` of the same
size). -/
def item_s3_join_comp : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ X Y Z : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → Z ⊆ Finset.Icc 1 s.N →
    X.card = Y.card → Y.card = Z.card →
    ∀ g h h', 1 ≤ g → g ≤ h → h < h' → h' ≤ s.m →
    ∀ (φ : ↥X ≃ ↥Y) (ψ : ↥Y ≃ ↥Z), φ ∈ s.fiber g h X Y → ψ ∈ s.fiber (h + 1) h' Y Z →
      φ.trans ψ ∈ s.fiber g h' X Z

/-- `lem:s3-join-pairings`(iii) (`item:s3-join-ext`, line 8882): "If `1 ≤ g' ≤ g ≤ h ≤ h' ≤ m`, then
`Φ_{g,h}(X,Y) ⊆ Φ_{g',h'}(X,Y)`" (`X, Y ⊆ [N]` of the same size). -/
def item_s3_join_ext : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card →
    ∀ g' g h h', 1 ≤ g' → g' ≤ g → g ≤ h → h ≤ h' → h' ≤ s.m →
      s.fiber g h X Y ⊆ s.fiber g' h' X Y

/-- `lem:s3-join-pairings`(iv) (`item:s3-join-restr`, line 8883): "If `φ ∈ Φ_{g,h}(X,Y)` and `X' ⊆ X`, then
the restriction `φ|_{X'} : X' → φ(X')` lies in `Φ_{g,h}(X', φ(X'))`."

Formalization: `[g,h]` is an interval (the fiber is defined for intervals); `φ(X')` is `equivImage φ X'`;
the restriction is the bijection `ψ : X' → φ(X')` that agrees with `φ` on `X'` (there is exactly one). -/
def item_s3_join_restr : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card →
    ∀ g h, s.IsInterval g h → ∀ φ ∈ s.fiber g h X Y, ∀ X' : Finset ℕ, X' ⊆ X →
    ∀ ψ : ↥X' ≃ ↥(equivImage φ X'), (∀ (x : ↥X') (y : ↥X), (x : ℕ) = y → (ψ x : ℕ) = φ y) →
      ψ ∈ s.fiber g h X' (equivImage φ X')

/-- `lem:s3-join-pairings`(v) (`item:s3-join-size`, line 8884): "For every interval `[g,h]`, we have
`1 ≤ |Φ_{g,h}(X,Y)| ≤ r!`" (`X, Y ⊆ [N]`, `|X| = |Y| = r`). -/
def item_s3_join_size : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card →
    ∀ g h, s.IsInterval g h →
      1 ≤ (s.fiber g h X Y).card ∧ (s.fiber g h X Y).card ≤ X.card.factorial

/-- Proof of `lem:s3-join-pairings`(v) (line 8893): "Finally, by `lem:consecutive`, the part `D_{g,h}`
contains a linkage of order `r` from `a_g(X)` to `b_h(Y)`, and this linkage realizes a bijection `X → Y`."

Formalization: for `X, Y ⊆ [N]` with `|X| = |Y| = r` and an interval `[g,h]`, there is an
`a_g(X)`-`b_h(Y)`-linkage `𝓡` of order `r` in `D_{g,h}` (`aSet`, `bSet`, `WLData.part`), and a bijection
`φ : X → Y` with paths `Q_x ∈ 𝓡` (`x ∈ X`), distinct for distinct `x`, such that `Q_x` goes from `a_g(x)`
to `b_h(φ(x))`; these paths of `𝓡` realize `φ` in the sense of `def:s3-pairing-table` (`IsRealized`). -/
def item_s3_join_size.step_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card →
    ∀ g h, s.IsInterval g h →
      ∃ R : Finset (List V), IsXYLinkage (s.P.part g h) (s.aSet g X) (s.bSet h Y) R ∧
        R.card = X.card ∧
        ∃ (φ : ↥X ≃ ↥Y) (Q : ↥X → List V),
          (∀ x, Q x ∈ R ∧ StartsAt (Q x) (s.a g x) ∧ EndsAt (Q x) (s.b h (φ x))) ∧
          ∀ x x', x ≠ x' → Q x ≠ Q x'

/-- Line 8907: "For instance, if `X = {1,2,3}` and `Y = {2,5,7}` carry the natural order and `f` maps
`1, 2, 3` to `7, 2, 5`, then `pat(f)` maps `1, 2, 3` to `3, 1, 2`."

Formalization: for the listings of `X` and `Y` in the natural order (`IsListingBy id`) and the bijection
`f` with these values, `pat` maps `0, 1, 2` to `2, 0, 1` (`[3]` represented by `Fin 3`). -/
def sec_s3_pairing.pattern_example : Prop :=
  ∀ f : ↥({1, 2, 3} : Finset ℕ) ≃ ↥({2, 5, 7} : Finset ℕ),
    (∀ x, (f x : ℕ) = if (x : ℕ) = 1 then 7 else if (x : ℕ) = 2 then 2 else 5) →
    ∀ (ex : Fin 3 ≃ ↥({1, 2, 3} : Finset ℕ)) (ey : Fin 3 ≃ ↥({2, 5, 7} : Finset ℕ)),
      IsListingBy id ex → IsListingBy id ey →
      (pat ex ey f 0 : ℕ) = 2 ∧ (pat ex ey f 1 : ℕ) = 0 ∧ (pat ex ey f 2 : ℕ) = 1

/-- (P1) (`item:s3-P1`, lines 8911-8912), first claim: "Let `X, Y, Z` be ordered sets of size `r`, and let
`f : X → Y` and `g : Y → Z` be bijections. Then `pat(g ∘ f) = pat(g)pat(f)`".

Formalization: ordered sets of size `r ≥ 1` (`def:s3-patterns` requires `r ≥ 1`) are types with listings
`Fin r ≃ X`; `g ∘ f` is `f.trans g`; the product of `𝔖_r` is composition from right to left. -/
def item_s3_P1.comp : Prop :=
  ∀ (α β γ : Type) (r : ℕ), 1 ≤ r → ∀ (ex : Fin r ≃ α) (ey : Fin r ≃ β) (ez : Fin r ≃ γ)
    (f : α ≃ β) (g : β ≃ γ), pat ex ez (f.trans g) = pat ey ez g * pat ex ey f

/-- (P1) (line 8912), second claim: "`pat(f⁻¹) = pat(f)⁻¹`". -/
def item_s3_P1.inv : Prop :=
  ∀ (α β : Type) (r : ℕ), 1 ≤ r → ∀ (ex : Fin r ≃ α) (ey : Fin r ≃ β) (f : α ≃ β),
    pat ey ex f.symm = (pat ex ey f)⁻¹

/-- (P1) (line 8912), third claim, first half: "the identity ... ha[s] the pattern `ι`" (the identity of an
ordered set, with the same order on both sides). -/
def item_s3_P1.id : Prop :=
  ∀ (α : Type) (r : ℕ), 1 ≤ r → ∀ ex : Fin r ≃ α, pat ex ex (Equiv.refl α) = 1

/-- (P1) (line 8912), third claim, second half: "every increasing bijection ha[s] the pattern `ι`"
(`IsIncrList`: `x_c < x_{c'}` implies `f(x_c) < f(x_{c'})`). -/
def item_s3_P1.incr : Prop :=
  ∀ (α β : Type) (r : ℕ), 1 ≤ r → ∀ (ex : Fin r ≃ α) (ey : Fin r ≃ β) (f : α ≃ β),
    IsIncrList ex ey f → pat ex ey f = 1

/-- (P1) (line 8913): "Moreover, every `σ ∈ 𝔖_r` is the pattern of exactly one bijection from `X` to `Y`,
namely `x_c ↦ y_{σ(c)}`."

Formalization: the bijection `x_c ↦ y_{σ(c)}` is `(ex.symm.trans σ).trans ey`; it has the pattern `σ`, and
every bijection with the pattern `σ` is equal to it. -/
def item_s3_P1.unique : Prop :=
  ∀ (α β : Type) (r : ℕ), 1 ≤ r → ∀ (ex : Fin r ≃ α) (ey : Fin r ≃ β) (σ : Equiv.Perm (Fin r)),
    pat ex ey ((ex.symm.trans σ).trans ey) = σ ∧
    ∀ f : α ≃ β, pat ex ey f = σ → f = (ex.symm.trans σ).trans ey

/-- Line 8924, first half: "Two words can be composed when the image of one is the domain of the other".

Formalization: in the setting of `def:s3-words` (`p ≥ 1`, `N ≥ p`, `[g,h]` an interval), if `f : X → Y` is
a word of length `l` and `f' : Y → Z` is a word of length `l'` in `[g,h]`, then `f' ∘ f` is a word of
length `l + l'` (the length is the number of letters of the composite factorization). -/
def sec_s3_pairing.word_compose : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h →
    ∀ (X Y Z : Finset ℕ) (f : ↥X ≃ ↥Y) (f' : ↥Y ≃ ↥Z) (l l' : ℕ),
      s.IsWord p g h X Y f l → s.IsWord p g h Y Z f' l' → s.IsWord p g h X Z (f.trans f') (l + l')

/-- Line 8924, second half: "and inversion preserves the length of a word": if `f : X → Y` is a word of
length `l` in `[g,h]`, then `f⁻¹ : Y → X` is a word of length `l` in `[g,h]`. -/
def sec_s3_pairing.word_inverse : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h →
    ∀ (X Y : Finset ℕ) (f : ↥X ≃ ↥Y) (l : ℕ), s.IsWord p g h X Y f l → s.IsWord p g h Y X f.symm l

/-- Line 8925: "Note that composition and inversion are operations on bijections: the inverse of a realized
bijection need not be realized by a directed linkage."

Formalization ("need not" = "is not always"): there are a setting of `def:s3-oneshift-refs`, an interval
`[g,h]`, sets `X, Y ⊆ [N]` and a bijection `φ : X → Y` realized in `[g,h]` whose inverse is not realized in
`[g,h]`. -/
def sec_s3_pairing.inverse_not_realized : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (_ : Inhabited V) (s : S3Refs V), s.IsSetting ∧
    ∃ g h, s.IsInterval g h ∧ ∃ (X Y : Finset ℕ) (φ : ↥X ≃ ↥Y),
      X ⊆ Finset.Icc 1 s.N ∧ Y ⊆ Finset.Icc 1 s.N ∧ s.IsRealized g h φ ∧ ¬ s.IsRealized g h φ.symm

/-- `lem:s3-normalization` (lines 8929-8932): "In the setting of `def:s3-oneshift-refs`, let `p ≥ 1` be an
integer with `N ≥ p`, let `F = [g,h]` be an interval, and let `j ∈ F`. For all `X, Y ⊆ [N]` of size `p`, the
bijection `X → Y` that is increasing for `<_j` is a word of length at most `2p` in `F`."

Formalization: "the bijection that is increasing for `<_j`": every bijection `f : X → Y` that is increasing
for the positions `pos_j` (`IsIncrBy`; there is exactly one). -/
def lem_s3_normalization : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y →
    ∀ f : ↥X ≃ ↥Y, IsIncrBy (s.pos j) f → s.IsWordLE p g h f (2 * p)

/-- `lem:s3-normalization` (line 8931; also lines 8983 and 9166), well-definedness (tacit): "the bijection
`X → Y` that is increasing for `<_j`" presupposes that there is exactly one such bijection.

Formalization: in the setting, for every cluster index `j ∈ [m]` and all `p`-sets `X, Y ⊆ [N]`, there is
exactly one bijection `f : X → Y` that is increasing for `<_j` (`IsIncrBy (pos j) f`). -/
def lem_s3_normalization.increasing_unique : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ j ∈ Finset.Icc 1 s.m, ∀ p, ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y →
      ∃! f : ↥X ≃ ↥Y, IsIncrBy (s.pos j) f

/-- Proof of `lem:s3-normalization` (lines 8972-8975): "We identify the labels with their positions in `<_j`,
and we regard the elements of a `p`-set as tokens placed at these positions. A forward move of one token
across an interval that contains no other token is a word of length one. Indeed, by (OS) for `i = j`, the
bijection that performs this move and fixes the other tokens is realized in `[j,j]`. By
`lem:s3-join-pairings`(iii), this bijection is then also realized in `F`."

Formalization: for `p`-sets `X, Y`, a bijection `ψ : X → Y` that moves the token `x₀` to `ψ(x₀)` with
`pos_j(x₀) ≤ pos_j(ψ(x₀))` ("forward"), fixes the other tokens, and such that no other token has its
position in `[pos_j(x₀), pos_j(ψ(x₀))]` ("an interval that contains no other token"), is a word of length
one in `F`. -/
def lem_s3_normalization.step_move : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y →
    ∀ (x₀ : ↥X) (ψ : ↥X ≃ ↥Y), (∀ x : ↥X, x ≠ x₀ → (ψ x : ℕ) = x) →
      s.pos j x₀ ≤ s.pos j (ψ x₀) →
      (∀ x : ↥X, x ≠ x₀ → s.pos j x < s.pos j x₀ ∨ s.pos j (ψ x₀) < s.pos j x) →
      s.IsWord p g h X Y ψ 1

/-- Proof of `lem:s3-normalization` (lines 8977-8980): "We now pack the tokens of `X` into the last `p`
positions, one by one from right to left (see `fig:s3-tokens`). The `c`-th smallest token moves to position
`N - p + c`, which is not before its own position, since the `p - c` larger tokens lie after it. When a
token moves, the tokens already placed lie beyond its target and the unprocessed ones lie before it, so
the crossed interval contains no other token. Hence, the word that packs `X` has length at most `p`."

Formalization: for every `p`-set `X` there is a bijection from `X` onto the labels of the last `p` positions
of `<_j` (`lastLabels`) that is a word of length at most `p` in `F` and is increasing for `<_j` (the
packing word; line 8983: "No move passes another token"). -/
def lem_s3_normalization.step_pack : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ X : Finset ℕ, IsPSet s.N p X →
      ∃ f : ↥X ≃ ↥(s.lastLabels j p), IsIncrBy (s.pos j) f ∧ s.IsWordLE p g h f p

/-- Proof of `lem:s3-normalization` (lines 8981-8983): "We pack the tokens of `Y` in the same way, and we
follow the word that packs `X` by the inverse of the word that packs `Y`. This inverse also has length at
most `p`, since inversion preserves the length of a word. No move passes another token, so the composite of
these two words is the bijection `X → Y` that is increasing for `<_j`, and it is a word of length at most
`2p` in `F`."

Formalization: given packing words `f_X`, `f_Y` of `X` and `Y` (increasing bijections onto the last `p`
positions that are words of length at most `p`), every bijection `f : X → Y` increasing for `<_j` equals
`f_Y⁻¹ ∘ f_X` and is a word of length at most `2p` in `F`. -/
def lem_s3_normalization.step_compose : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y →
    ∀ (fX : ↥X ≃ ↥(s.lastLabels j p)) (fY : ↥Y ≃ ↥(s.lastLabels j p)),
      IsIncrBy (s.pos j) fX → IsIncrBy (s.pos j) fY → s.IsWordLE p g h fX p → s.IsWordLE p g h fY p →
      ∀ f : ↥X ≃ ↥Y, IsIncrBy (s.pos j) f → f = fX.trans fY.symm ∧ s.IsWordLE p g h f (2 * p)

/-- `fig:s3-tokens` (lines 8934-8969), caption: "Token moves in the proof of `lem:s3-normalization`, for
`p = 3` and `N = 8`. Labels are identified with their positions `1, …, 8` in `<_j` ... The tokens of
`X = {1,3,4}` are packed into the last `p` positions from right to left, one move per row ... Each gray arc
is one token move, and its shaded interval contains no other token, so the move is realized in `[j,j]` by
(OS). The dashed lines show the inverse of the packing word of `Y = {2,5,7}`, one inverse token move per
line, done in the order `6 ↦ 2`, `7 ↦ 5`, `8 ↦ 7`. No move passes another token, so the composite is the
increasing bijection `1 ↦ 2`, `3 ↦ 5`, `4 ↦ 7`, here a word of length `3 + 3 = 2p`."

Formalization (the drawn data: rows `{1,3,4}`, `{1,3,8}`, `{1,7,8}`, `{6,7,8}`, moves `4 → 8`, `3 → 7`,
`1 → 6`): each move of `X` is a free forward move (`IsFreeMove`), ending at the last `3` positions
`{6,7,8}`; the packing of `Y` (moves `7 → 8`, `5 → 7`, `2 → 6`, whose inverses are the drawn moves
`6 ↦ 2`, `7 ↦ 5`, `8 ↦ 7`) consists of free forward moves; the composite of the packing of `X` and the
inverse moves maps `1, 3, 4` to `2, 5, 7` (so it is increasing on `X`); `3 + 3 = 2p`. That each free move is realized
by (OS) is `lem_s3_normalization.step_move`. -/
def fig_s3_tokens : Prop :=
  IsFreeMove {1, 3, 4} 4 8 {1, 3, 8} ∧ IsFreeMove {1, 3, 8} 3 7 {1, 7, 8} ∧
  IsFreeMove {1, 7, 8} 1 6 {6, 7, 8} ∧ ({6, 7, 8} : Finset ℕ) = Finset.Icc (8 - 3 + 1) 8 ∧
  IsFreeMove {2, 5, 7} 7 8 {2, 5, 8} ∧ IsFreeMove {2, 5, 8} 5 7 {2, 7, 8} ∧
  IsFreeMove {2, 7, 8} 2 6 {6, 7, 8} ∧
  (moveFn 8 7 ∘ moveFn 7 5 ∘ moveFn 6 2 ∘ moveFn 1 6 ∘ moveFn 3 7 ∘ moveFn 4 8) 1 = 2 ∧
  (moveFn 8 7 ∘ moveFn 7 5 ∘ moveFn 6 2 ∘ moveFn 1 6 ∘ moveFn 3 7 ∘ moveFn 4 8) 3 = 5 ∧
  (moveFn 8 7 ∘ moveFn 7 5 ∘ moveFn 6 2 ∘ moveFn 1 6 ∘ moveFn 3 7 ∘ moveFn 4 8) 4 = 7 ∧
  3 + 3 = 2 * 3

/-! ## `sec:s3-proper`: local orders without long pairs -/

/-- Line 8999 (restating `def:s3-long-pair`): "That is, `λ` and `λ'` are not consecutive in `<_j`, and
neither of them is among the first `p-2` or the last `p-2` labels of `<_j`."

Formalization: for distinct labels `λ, λ' ∈ [N]` that are consecutive in the local order of some cluster
of `F = [g,h]` (`p ≥ 2`, `j ∈ F`), the pair is a long pair of `(F,j)` in one of its two orders if and only
if `λ, λ'` are not consecutive in `<_j` and each has a position in `[p-1, N-p+2]` of `<_j` ("not among
the first `p-2`": `p ≤ pos_j + 1`; "not among the last `p-2`": `pos_j + p ≤ N + 2`). -/
def sec_s3_proper.long_pair_restatement : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ x ∈ Finset.Icc 1 s.N, ∀ y ∈ Finset.Icc 1 s.N, x ≠ y → (∃ i, g ≤ i ∧ i ≤ h ∧ s.Consec i x y) →
      ((s.IsLongPair p g h j x y ∨ s.IsLongPair p g h j y x) ↔
        (¬ s.Consec j x y ∧ p ≤ s.pos j x + 1 ∧ s.pos j x + p ≤ s.N + 2 ∧
          p ≤ s.pos j y + 1 ∧ s.pos j y + p ≤ s.N + 2))

/-- `lem:s3-window` (lines 9106-9110): "In the setting of `def:s3-oneshift-refs`, let `w ≥ p ≥ 2` be integers
with `N ≥ 4(4p-7)(w-1)`, let `F = [g,h]` be an interval of at least `4p-3` clusters, and let `j ∈ F`.
Suppose that `(F,j)` has no long pair. Then there are distinct labels `λ_1, …, λ_{2w-1}` such that, for all
`0 ≤ r ≤ p` and indices `1 ≤ i_1 < ⋯ < i_r ≤ w ≤ o_1 < ⋯ < o_r ≤ 2w-1`, the bijection
`λ_{i_e} ↦ λ_{o_e}`, `e ∈ [r]`, is realized in `F`."

Formalization: the hypotheses are `S3Refs.WindowHyp` (the number of clusters of `[g,h]` is `h + 1 - g`);
`lam t = λ_t` (`IsWindowLabels`); the indices are `ι e = i_e`, `o e = o_e` (`IsWindowIndices`; `i_r ≤ w ≤ o_1`
allows `i_r = o_1 = w`); the bijection `λ_{i_e} ↦ λ_{o_e}` is every (equivalently, the unique) bijection
`φ` from `{λ_{i_e}}` to `{λ_{o_e}}` with these values. For `r = 0` it is the empty bijection. -/
def lem_s3_window : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j →
    ∃ lam : ℕ → ℕ, s.IsWindowLabels w lam ∧
      ∀ r ≤ p, ∀ ι o : ℕ → ℕ, IsWindowIndices w r ι o →
      ∀ φ : ↥((Finset.Icc 1 r).image (fun e => lam (ι e))) ≃
          ↥((Finset.Icc 1 r).image (fun e => lam (o e))),
        (∀ (x : ↥((Finset.Icc 1 r).image (fun e => lam (ι e)))), ∀ e ∈ Finset.Icc 1 r,
          (x : ℕ) = lam (ι e) → (φ x : ℕ) = lam (o e)) →
        s.IsRealized g h φ

/-- Proof of `lem:s3-window` (lines 9113-9115): "We identify the labels with their positions in `<_j`, so
that the path of `<_j` has the edges `{c, c+1}` for `c ∈ [N-1]`, and we let
`Λ = {1, …, p-2} ∪ {N-p+3, …, N}`. We fix `j' ∈ F`. Since `(F,j)` has no long pair, every edge of the path
of `<_{j'}` between non-consecutive labels touches `Λ`".

Formalization: for `j' ∈ F` and labels `λ, λ' ∈ [N]` adjacent in `<_{j'}` (`pos_{j'}(λ') = pos_{j'}(λ)+1`,
an edge of the path of `<_{j'}`) that are not consecutive in `<_j`, one of them lies in `Λ`
(`lamLabels`: the labels at the first or last `p - 2` positions of `<_j`); "touches" = has an end in
`Λ`. -/
def lem_s3_window.step_touch : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ j', g ≤ j' → j' ≤ h →
    ∀ x ∈ Finset.Icc 1 s.N, ∀ y ∈ Finset.Icc 1 s.N, s.pos j' y = s.pos j' x + 1 →
      ¬ s.Consec j x y → x ∈ s.lamLabels j p ∨ y ∈ s.lamLabels j p

/-- Proof of `lem:s3-window` (lines 9115-9116): "... and so there are at most `2|Λ| ≤ 4p-8` such edges.
The other edges of this path join consecutive labels, and so they are edges of the path of `<_j`."

Formalization: the edges of the path of `<_{j'}` that are not edges of the path of `<_j` (equivalently,
that join labels not consecutive in `<_j`) are at most `2|Λ|`, and `2|Λ| ≤ 4p - 8`. -/
def lem_s3_window.step_few_chords : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ j', g ≤ j' → j' ≤ h →
      (orderPathEdges s.N (s.pos j') \ orderPathEdges s.N (s.pos j)).card ≤
          2 * (s.lamLabels j p).card ∧
      2 * (s.lamLabels j p).card ≤ 4 * p - 8

/-- Proof of `lem:s3-window` (line 9117): "Consequently, at most `4p-8` of the `N-1` edges of the path of
`<_j` are missing from the path of `<_{j'}`." -/
def lem_s3_window.step_missing_edges : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ j', g ≤ j' → j' ≤ h →
      (orderPathEdges s.N (s.pos j) \ orderPathEdges s.N (s.pos j')).card ≤ 4 * p - 8

/-- Proof of `lem:s3-window` (lines 9119-9120): "We now consider the segments `{c, c+1, …, c+2w-2}`, for
`c ∈ [N-2w+2]` ... Since `N ≥ 4(4p-7)(w-1)`, there are `N-2w+2 ≥ (8p-15)(2w-2) ≥ 1` segments."

Formalization: the inequalities, in `ℤ`, for all integers `w ≥ p ≥ 2` and `N ≥ 4(4p-7)(w-1)`. -/
def lem_s3_window.step_segment_count : Prop :=
  ∀ N p w : ℕ, 2 ≤ p → p ≤ w → 4 * (4 * p - 7) * (w - 1) ≤ N →
    (8 * (p : ℤ) - 15) * (2 * w - 2) ≤ (N : ℤ) - 2 * w + 2 ∧ 1 ≤ (8 * (p : ℤ) - 15) * (2 * w - 2)

/-- Proof of `lem:s3-window` (line 9121), first part: "every edge of the path of `<_j` that is missing from
its path belongs to at most `2w-2` segments".

Formalization (positions of `<_j`): for `w ≥ 1`, the edge `{c', c'+1}` lies in the segment
`{c, …, c+2w-2}` (`c ∈ [N-2w+2]`, i.e. `c ≥ 1` and `c + 2w ≤ N + 2`) only if `c ≤ c'` and
`c' + 1 ≤ c + 2w - 2`, and there are at most `2w - 2` such `c`. -/
def lem_s3_window.step_edge_in_segments : Prop :=
  ∀ N w c' : ℕ, 1 ≤ w →
    ((Finset.Icc 1 N).filter (fun c => c + 2 * w ≤ N + 2 ∧ c ≤ c' ∧ c' + 1 ≤ c + 2 * w - 2)).card ≤
      2 * w - 2

/-- Proof of `lem:s3-window` (line 9121), second part: "and so at most `(4p-8)(2w-2)` ... segments fail to
be subpaths of its path."

Formalization: for `j' ∈ F`, the number of `c ∈ [N-2w+2]` whose segment (edges `segEdges` of the path of
`<_j` between the positions `c` and `c+2w-2`) is not a subpath of the path of `<_{j'}` (not all of its edges
are edges of that path) is at most `(4p-8)(2w-2)`. -/
def lem_s3_window.step_failing_segments : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ j', g ≤ j' → j' ≤ h →
      ((Finset.Icc 1 s.N).filter (fun c => c + 2 * w ≤ s.N + 2 ∧
          ¬ segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos j'))).card ≤
        (4 * p - 8) * (2 * w - 2)

/-- Proof of `lem:s3-window` (line 9121), third part: "`(4p-8)(2w-2) < (N-2w+2)/2`", for all integers
`w ≥ p ≥ 2` and `N ≥ 4(4p-7)(w-1)` (rational arithmetic). -/
def lem_s3_window.step_failing_bound : Prop :=
  ∀ N p w : ℕ, 2 ≤ p → p ≤ w → 4 * (4 * p - 7) * (w - 1) ≤ N →
    (4 * (p : ℚ) - 8) * (2 * w - 2) < ((N : ℚ) - 2 * w + 2) / 2

/-- Proof of `lem:s3-window` (line 9122): "By averaging, we obtain a segment that is a subpath of the paths
of the local orders of more than `|F|/2` clusters, and hence of at least `2p-1` clusters, since
`|F| ≥ 4p-3`."

Formalization: some `c ∈ [N-2w+2]` such that the set of clusters `i ∈ [g,h]` for which the segment `c` of
`<_j` is a subpath of the path of `<_i` has more than `|F|/2 = (h+1-g)/2` elements and at least `2p-1`. -/
def lem_s3_window.step_averaging : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j →
    ∃ c, 1 ≤ c ∧ c + 2 * w ≤ s.N + 2 ∧
      h + 1 - g < 2 * ((Finset.Icc g h).filter
        (fun i => segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i))).card ∧
      2 * p - 1 ≤ ((Finset.Icc g h).filter
        (fun i => segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i))).card

/-- Proof of `lem:s3-window` (lines 9123-9124): "In each of these local orders, the vertices of the segment
are consecutive and appear in one of the two directions of the segment, and so one direction occurs in the
local orders of at least `p` of these clusters. We list the vertices of the segment in this direction as
`λ_1, …, λ_{2w-1}`, and we select clusters `j_1 < ⋯ < j_p` whose local orders list them in this order."

Formalization: if the segment `c` of `<_j` is a subpath of the paths of the local orders of at least `2p-1`
clusters of `[g,h]`, then its labels can be listed as `λ_1, …, λ_{2w-1}` in one of the two directions of
the segment (`pos_j(λ_t) = c + t - 1` for all `t`, or `pos_j(λ_t) = c + 2w - 1 - t` for all `t`), and there
are clusters `j_1 < ⋯ < j_p` in `[g,h]` whose local orders list `λ_1, …, λ_{2w-1}` consecutively in this
order (`IsWindowClusters`). -/
def lem_s3_window.step_direction : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ c, 1 ≤ c → c + 2 * w ≤ s.N + 2 →
      2 * p - 1 ≤ ((Finset.Icc g h).filter
        (fun i => segEdges s.N (s.pos j) c w ⊆ orderPathEdges s.N (s.pos i))).card →
      ∃ lam : ℕ → ℕ, s.IsWindowLabels w lam ∧
        ((∀ t ∈ Finset.Icc 1 (2 * w - 1), s.pos j (lam t) + 1 = c + t) ∨
          (∀ t ∈ Finset.Icc 1 (2 * w - 1), s.pos j (lam t) + t = c + 2 * w - 1)) ∧
        ∃ js : ℕ → ℕ, s.IsWindowClusters w p g h lam js

/-- Proof of `lem:s3-window` (lines 9126-9131): "Finally, let `0 ≤ r ≤ p` ... Otherwise, we regard
`λ_{i_1}, …, λ_{i_r}` as tokens, and we move them to their targets `λ_{o_1}, …, λ_{o_r}` from right to
left, one token per selected cluster. The `e'`-th move takes place in the cluster `j_{e'}`, so that the
moves follow the order of the clusters along `F`. When `λ_{i_e}` moves to `λ_{o_e}`, the unprocessed tokens
have indices below `i_e`, and the processed ones have indices above `o_e`. Since `i_e ≤ w ≤ o_e` and the
local order of the selected cluster used for this move lists `λ_1, …, λ_{2w-1}` in this order, the move is
realized in that cluster by (OS)."

Formalization: for `1 ≤ r ≤ p` and `k ∈ [r]`, the `k`-th move moves the token `e = r + 1 - k` from
`λ_{i_e}` to `λ_{o_e}` and fixes the other tokens; it is a bijection from the token set after `k - 1`
moves to the token set after `k` moves (`winTok`), and it is realized in `[j_k, j_k]`. -/
def lem_s3_window.step_moves : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ lam js : ℕ → ℕ, s.IsWindowLabels w lam →
    s.IsWindowClusters w p g h lam js →
    ∀ r, 1 ≤ r → r ≤ p → ∀ ι o : ℕ → ℕ, IsWindowIndices w r ι o →
    ∀ k ∈ Finset.Icc 1 r, ∀ ψ : ↥(winTok lam ι o r (k - 1)) ≃ ↥(winTok lam ι o r k),
      (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) = lam (ι (r + 1 - k)) →
        (ψ x : ℕ) = lam (o (r + 1 - k))) →
      (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) ≠ lam (ι (r + 1 - k)) → (ψ x : ℕ) = x) →
      s.IsRealized (js k) (js k) ψ

/-- Proof of `lem:s3-window` (lines 9127 and 9132-9133): "The case `r = 0` is immediate. ... In all other
clusters, the tokens follow the references. Hence, by `lem:s3-join-pairings`, the composition of the
bijections realized in the clusters of `F`, which is the bijection `λ_{i_e} ↦ λ_{o_e}`, `e ∈ [r]`, is
realized in `F`, as required."

Formalization: for `0 ≤ r ≤ p`, if every move of the previous step is realized in its selected cluster,
then the bijection `λ_{i_e} ↦ λ_{o_e}` is realized in `F` (for `r = 0` the hypothesis is empty). -/
def lem_s3_window.step_compose : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ w p g h j, s.WindowHyp w p g h j → ∀ lam js : ℕ → ℕ, s.IsWindowLabels w lam →
    s.IsWindowClusters w p g h lam js →
    ∀ r ≤ p, ∀ ι o : ℕ → ℕ, IsWindowIndices w r ι o →
    (∀ k ∈ Finset.Icc 1 r, ∀ ψ : ↥(winTok lam ι o r (k - 1)) ≃ ↥(winTok lam ι o r k),
      (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) = lam (ι (r + 1 - k)) →
        (ψ x : ℕ) = lam (o (r + 1 - k))) →
      (∀ x : ↥(winTok lam ι o r (k - 1)), (x : ℕ) ≠ lam (ι (r + 1 - k)) → (ψ x : ℕ) = x) →
      s.IsRealized (js k) (js k) ψ) →
    ∀ φ : ↥((Finset.Icc 1 r).image (fun e => lam (ι e))) ≃
        ↥((Finset.Icc 1 r).image (fun e => lam (o e))),
      (∀ (x : ↥((Finset.Icc 1 r).image (fun e => lam (ι e)))), ∀ e ∈ Finset.Icc 1 r,
        (x : ℕ) = lam (ι e) → (φ x : ℕ) = lam (o e)) →
      s.IsRealized g h φ

/-- `fig:s3-window` (lines 9016-9104), the mathematical sentences of the caption, for `N = 16`, `p = 4`,
`w = 4`, with labels identified with their positions in `<_j` (so `<_j` is the natural order):
"`Λ = {1,2,15,16}` consists of the first and the last `p-2` labels. ... `lem:s3-window` requires
`N ≥ 4(4p-7)(w-1) = 108`. ... (a) ... the labels `u = 6` and `v = 9` lie outside `Λ`, satisfy `v-u ≥ 2`,
and are consecutive in `<_{j'}`. For `s = 2`, the selected labels are `u`, `v`, one label between them
(`8`), `s-1 = 1` label below `u` (`4`), and `p-s-1 = 1` label above `v` (`12`), in the order `8,12,6,9,4`
of `<_{j'}`. ... Since `6` and `9` are consecutive in `<_{j'}`, this bijection is realized in `[j',j']` by
(OS) ... In `<_j`, its pairs `6 ↦ 9` and `8 ↦ 8` cross, and its pattern is `(2 3) = (s s+1)`. For `s = 1`
and `s = 3`, the patterns are `(1 2)` and `(3 4)`, respectively. (b) ... The path of `<_{j'}` lists
`3,4,…,12,2,1,16,13,14,15` ... It consists of twelve edges of the path of `<_j` and three edges between
non-consecutive labels, and each of the latter touches `Λ`. It misses three edges of the path of `<_j`,
while the proof allows up to `4p-8 = 8`. The `2w-1 = 7` labels `5, …, 11`, which are consecutive in `<_j`,
are also consecutive in `<_{j'}`."

Formalization: `Λ` as in the proof of `lem:s3-window`; the long-pair inequality for `u = 6`, `v = 9`;
(OS)'s hypothesis for the move `6 ↦ 9` in the drawn order `8,12,6,9,4` of `<_{j'}` (positions given by
`listPos`); the pattern of `h_2 : {4,6,8,12} → {4,8,9,12}` in `<_j` is `(2 3)` (`adjTransp 4 2`); for
`s = 1` (one label `m` between `u` and `v`, two labels above `v` in `[16]`) and for `s = 3` (two labels
below `u`), the pattern of every such `h_s` is `(1 2)`, resp. `(3 4)`; and in (b), with the order
`l = [3,…,12,2,1,16,13,14,15]`, the counts `12`, `3`, `3` of shared, extra and missing edges, the extra
edges touch `Λ`, `3 ≤ 4p-8 = 8`, and the segment `5, …, 11` (`segEdges 16 id 5 4`) is a subpath of the path
of `<_{j'}`. -/
def fig_s3_window : Prop :=
  (Finset.Icc 1 16).filter (fun c => c + 2 ≤ 4 ∨ 16 + 3 ≤ c + 4) = {1, 2, 15, 16} ∧
  4 * (4 * 4 - 7) * (4 - 1) = 108 ∧
  (6 ∉ ({1, 2, 15, 16} : Finset ℕ) ∧ 9 ∉ ({1, 2, 15, 16} : Finset ℕ) ∧ 6 + 2 ≤ 9 ∧
    4 ≤ 6 + 1 ∧ 9 + 4 ≤ 16 + 2) ∧
  (listPos [8, 12, 6, 9, 4] 9 = listPos [8, 12, 6, 9, 4] 6 + 1 ∧
    ∀ x ∈ ({4, 8, 12} : Finset ℕ),
      listPos [8, 12, 6, 9, 4] x < listPos [8, 12, 6, 9, 4] 6 ∨
        listPos [8, 12, 6, 9, 4] 9 < listPos [8, 12, 6, 9, 4] x) ∧
  (∀ hs : ↥({4, 6, 8, 12} : Finset ℕ) ≃ ↥({4, 8, 9, 12} : Finset ℕ),
    (∀ z : ↥({4, 6, 8, 12} : Finset ℕ), (hs z : ℕ) = if (z : ℕ) = 6 then 9 else (z : ℕ)) →
      IsPatBy id hs (adjTransp 4 2)) ∧
  (∀ m ∈ ({7, 8} : Finset ℕ), ∀ Hi : Finset ℕ, Hi ⊆ Finset.Icc 10 16 → Hi.card = 2 →
    ∀ hs : ↥(insert 6 (insert m Hi)) ≃ ↥(insert 9 (insert m Hi)),
      (∀ z : ↥(insert 6 (insert m Hi)), (hs z : ℕ) = if (z : ℕ) = 6 then 9 else (z : ℕ)) →
      IsPatBy id hs (adjTransp 4 1)) ∧
  (∀ m ∈ ({7, 8} : Finset ℕ), ∀ Lo : Finset ℕ, Lo ⊆ Finset.Icc 1 5 → Lo.card = 2 →
    ∀ hs : ↥(insert 6 (insert m Lo)) ≃ ↥(insert 9 (insert m Lo)),
      (∀ z : ↥(insert 6 (insert m Lo)), (hs z : ℕ) = if (z : ℕ) = 6 then 9 else (z : ℕ)) →
      IsPatBy id hs (adjTransp 4 3)) ∧
  ((orderPathEdges 16 (listPos [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 1, 16, 13, 14, 15]) ∩
      orderPathEdges 16 id).card = 12 ∧
    (orderPathEdges 16 (listPos [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 1, 16, 13, 14, 15]) \
      orderPathEdges 16 id).card = 3 ∧
    (∀ e ∈ orderPathEdges 16 (listPos [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 1, 16, 13, 14, 15]) \
      orderPathEdges 16 id, ∃ v ∈ ({1, 2, 15, 16} : Finset ℕ), v ∈ e) ∧
    (orderPathEdges 16 id \
      orderPathEdges 16 (listPos [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 1, 16, 13, 14, 15])).card = 3 ∧
    3 ≤ 4 * 4 - 8 ∧ 2 * 4 - 1 = 7 ∧
    segEdges 16 id 5 4 ⊆
      orderPathEdges 16 (listPos [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 2, 1, 16, 13, 14, 15]))

/-! ## `sec:s3-short-words`: short words from a long pair -/

/-- `lem:s3-short-words` (lines 9141-9144): "In the setting of `def:s3-oneshift-refs`, let `p ≥ 2` be an
integer, let `F` be an interval, and let `j ∈ F`. If `(F,j)` has a long pair, then, for every `p`-set
`Y ⊆ [N]`, every permutation of `Y` is a word of length at most `2p³` in `F`." (A permutation of `Y` is a
bijection `Y → Y`. The hypothesis `N ≥ p` of `def:s3-words` is derived in the proof,
`lem_s3_short_words.step_N`.) -/
def lem_s3_short_words : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h → s.HasLongPair p g h j →
    ∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y, s.IsWordLE p g h γ (2 * p ^ 3)

/-- Proof of `lem:s3-short-words` (lines 9147-9148): "we let `u < v` be the two labels of a long pair of
`(F,j)`, which are consecutive in `<_{j'}` for some `j' ∈ F`. Thus, we have `p-1 ≤ u ≤ v-2 ≤ N-p`, and in
particular `N ≥ 2p-1 ≥ p`, as `def:s3-words,lem:s3-normalization` require." -/
def lem_s3_short_words.step_N : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → ∀ g h j x y, s.IsLongPair p g h j x y → 2 * p - 1 ≤ s.N ∧ p ≤ 2 * p - 1

/-- Proof of `lem:s3-short-words` (lines 9150-9152): "Let `s ∈ [p-1]`. We select `p+1` labels, namely `u`,
`v`, one label between them, `s-1` labels below `u`, and `p-s-1` labels above `v`. These labels exist,
because `u ≥ p-1`, `v ≥ u+2`, and `v ≤ N-p+2`."

Formalization (the index `s` of the paper is `t` here; "below", "between", "above" refer to `<_j`): for a
long pair `(u, v)` and `t ∈ [p-1]`, there are a label `m` between `u` and `v`, a set `Lo` of `t - 1` labels
below `u`, and a set `Hi` of `p - t - 1` labels above `v`. -/
def lem_s3_short_words.step_select : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ u v, s.IsLongPair p g h j u v → ∀ t ∈ Finset.Icc 1 (p - 1),
      ∃ m ∈ Finset.Icc 1 s.N, s.pos j u < s.pos j m ∧ s.pos j m < s.pos j v ∧
      ∃ Lo ⊆ Finset.Icc 1 s.N, Lo.card = t - 1 ∧ (∀ z ∈ Lo, s.pos j z < s.pos j u) ∧
      ∃ Hi ⊆ Finset.Icc 1 s.N, Hi.card = p - t - 1 ∧ ∀ z ∈ Hi, s.pos j v < s.pos j z

/-- Proof of `lem:s3-short-words` (lines 9153-9156): "Let `h_s` be the bijection from the selected labels
other than `v` to those other than `u` that sends `u` to `v` and fixes the others. Since `u` and `v` are
consecutive in `<_{j'}`, no other label lies between them in `<_{j'}`. Hence, by (OS) for `i = j'`, the
bijection `h_s` is realized in `[j',j']` if `u <_{j'} v`, and its inverse is realized in `[j',j']` if
`v <_{j'} u`. By `lem:s3-join-pairings`(iii), the bijection `h_s` or its inverse is thus realized in `F`, and
so `h_s` is a word of length one in `F`."

Formalization: for a selection as in `step_select` (`t ∈ [p-1]`), the bijection `h_t` from
`{u, m} ∪ Lo ∪ Hi` to `{v, m} ∪ Lo ∪ Hi` that sends `u` to `v` and fixes the other labels is a word of length
one in `F`. -/
def lem_s3_short_words.step_hs_word : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ u v, s.IsLongPair p g h j u v → ∀ t ∈ Finset.Icc 1 (p - 1),
    ∀ m ∈ Finset.Icc 1 s.N, s.pos j u < s.pos j m → s.pos j m < s.pos j v →
    ∀ Lo ⊆ Finset.Icc 1 s.N, Lo.card = t - 1 → (∀ z ∈ Lo, s.pos j z < s.pos j u) →
    ∀ Hi ⊆ Finset.Icc 1 s.N, Hi.card = p - t - 1 → (∀ z ∈ Hi, s.pos j v < s.pos j z) →
    ∀ hs : ↥(insert u (insert m (Lo ∪ Hi))) ≃ ↥(insert v (insert m (Lo ∪ Hi))),
      (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) = u → (hs z : ℕ) = v) →
      (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) ≠ u → (hs z : ℕ) = z) →
      s.IsWord p g h _ _ hs 1

/-- Proof of `lem:s3-short-words` (lines 9157-9160): "Its pattern in `<_j` is `(s s+1)`, as in
`fig:s3-window`a. Indeed, in both the domain and the image of `h_s`, the selected labels below `u` are the
`s-1` smallest ones and those above `v` are the `p-s-1` largest ones, and `h_s` fixes these labels.
Moreover, `u` is the `s`-th smallest label of the domain, and `v` is the `(s+1)`-th smallest label of the
image. Finally, the selected label between them, which `h_s` fixes, is the `(s+1)`-th smallest label of the
domain and the `s`-th smallest label of the image."

Formalization: for the bijection `h_t` of `step_hs_word`, `pat_{<_j}(h_t) = (t t+1)` (`adjTransp p t`). -/
def lem_s3_short_words.step_hs_pattern : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ u v, s.IsLongPair p g h j u v → ∀ t ∈ Finset.Icc 1 (p - 1),
    ∀ m ∈ Finset.Icc 1 s.N, s.pos j u < s.pos j m → s.pos j m < s.pos j v →
    ∀ Lo ⊆ Finset.Icc 1 s.N, Lo.card = t - 1 → (∀ z ∈ Lo, s.pos j z < s.pos j u) →
    ∀ Hi ⊆ Finset.Icc 1 s.N, Hi.card = p - t - 1 → (∀ z ∈ Hi, s.pos j v < s.pos j z) →
    ∀ hs : ↥(insert u (insert m (Lo ∪ Hi))) ≃ ↥(insert v (insert m (Lo ∪ Hi))),
      (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) = u → (hs z : ℕ) = v) →
      (∀ z : ↥(insert u (insert m (Lo ∪ Hi))), (z : ℕ) ≠ u → (hs z : ℕ) = z) →
      IsPatBy (s.pos j) hs (adjTransp p t)

/-- Proof of `lem:s3-short-words` (lines 9162-9164): "Every `π ∈ 𝔖_p` is a product of at most `p(p-1)/2`
adjacent transpositions (see `sec:prelim-textbook`). Hence, `pat_{<_j}(γ) = τ_1 ⋯ τ_l` for some
`l ≤ p(p-1)/2` and some adjacent transpositions `τ_e = (s_e s_e+1)`."

Formalization (the textbook fact for `𝔖_p`, `p ≥ 2`, in the indexed form that the proof uses): every
`π ∈ 𝔖_p` is the product `τ_1 ⋯ τ_l` of the adjacent transpositions `τ_e = (s_e s_e+1)`
(`adjTransp p s_e`, `s_e ∈ [p-1]`) of a list `[s_1, …, s_l]` with `2l ≤ p(p-1)`. -/
def lem_s3_short_words.step_factor : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ π : Equiv.Perm (Fin p), ∃ ts : List ℕ, 2 * ts.length ≤ p * (p - 1) ∧
    (∀ t ∈ ts, 1 ≤ t ∧ t < p) ∧ π = (ts.map (adjTransp p)).prod

/-- Proof of `lem:s3-short-words` (lines 9165-9169): "We compose `h_{s_l}, …, h_{s_1}` in this order, so that
`h_{s_l}` is applied first and `h_{s_1}` last. Between consecutive factors and at the two ends, we insert
bijections that are increasing for `<_j`, so that we obtain a word `f` from `Y` to `Y`. By (P1), the inserted
bijections have the pattern `ι`, and so `pat_{<_j}(f) = τ_1 ⋯ τ_l = pat_{<_j}(γ)`. Since `f` and `γ` also
have the same domain and image, we have `f = γ`, again by (P1). Each of the `l` factors `h_{s_e}` is a word
of length one in `F`, as shown above, and each of the `l+1` inserted bijections is a word of length at most
`2p` in `F`, by `lem:s3-normalization`."

Formalization: suppose that `N ≥ p` and that, for every `t ∈ [p-1]`, `h_t : D_t → I_t` is a word of length
one in `F` between `p`-sets with `pat_{<_j}(h_t) = (t t+1)` (as provided by the previous steps). Let `γ` be
a permutation of a `p`-set `Y` with `pat_{<_j}(γ) = τ_1 ⋯ τ_l`, `τ_e = (s_e s_e+1)` for a list
`[s_1, …, s_l]` of elements of `[p-1]`. Then `γ` is a word of length at most `l + 2p(l+1)` in `F`. -/
def lem_s3_short_words.step_compose : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 2 ≤ p → p ≤ s.N → ∀ g h, s.IsInterval g h → ∀ j, g ≤ j → j ≤ h →
    ∀ (D I : ℕ → Finset ℕ) (hs : ∀ t, ↥(D t) ≃ ↥(I t)),
      (∀ t ∈ Finset.Icc 1 (p - 1), IsPSet s.N p (D t) ∧ IsPSet s.N p (I t) ∧
        s.IsWord p g h (D t) (I t) (hs t) 1 ∧ IsPatBy (s.pos j) (hs t) (adjTransp p t)) →
    ∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y, ∀ ts : List ℕ,
      (∀ t ∈ ts, 1 ≤ t ∧ t < p) → IsPatBy (s.pos j) γ ((ts.map (adjTransp p)).prod) →
      s.IsWordLE p g h γ (ts.length + 2 * p * (ts.length + 1))

/-- Proof of `lem:s3-short-words` (line 9170): "Therefore, since `p ≥ 2`, the permutation `γ` is a word of
length at most `l + 2p(l+1) ≤ (2p+1)p(p-1)/2 + 2p ≤ p³ + 2p ≤ 2p³` in `F`".

Formalization: the chain of inequalities for integers `p ≥ 2` and `0 ≤ l ≤ p(p-1)/2`, in `ℚ`. -/
def lem_s3_short_words.step_length : Prop :=
  ∀ p l : ℕ, 2 ≤ p → 2 * l ≤ p * (p - 1) →
    (l : ℚ) + 2 * p * (l + 1) ≤ (2 * p + 1) * p * (p - 1) / 2 + 2 * p ∧
    (2 * (p : ℚ) + 1) * p * (p - 1) / 2 + 2 * p ≤ (p : ℚ) ^ 3 + 2 * p ∧
    (p : ℚ) ^ 3 + 2 * p ≤ 2 * (p : ℚ) ^ 3

/-! ## `sec:s3-growth`: from small growth to ordered routing -/

/-- `lem:s3-growth` (lines 9181-9189): "In the setting of `def:s3-oneshift-refs`, let `p ≥ 1` be an integer
with `N ≥ p`, let `1 ≤ g ≤ h < h' ≤ m`, and let `L ≥ 1` be an integer such that every permutation of every
`p`-set is a word of length at most `L` in `[h+1, h']`. Let `a ≥ 1` be a real number, and suppose that some
`p`-set `X` satisfies `|Φ_{g,h}(X,Y)| ≥ a` for every `p`-set `Y`. Let `b` be the maximum size of a rank-`p`
fiber of `[g,h']`. If `b ≤ p!/2`, then `b ≥ a(1 + 1/(2L))`."

Formalization: `b = maxFiber g h' p` (the maximum of `|Φ_{g,h'}(X',Y')|` over pairs of `p`-sets), real
arithmetic for `p!/2` and `a(1 + 1/(2L))`.

`fig:s3-growth` (lines 9191-9263): the sentences of its caption restate the steps of the proof and are
formalized by them: "`f_1 𝓑_Y` and `𝓑_{Y_1}` lie in `Φ_{g,h'}(X,Y_1)` ... they differ in at most
`2(b-a) = 2Δ` elements" is `lem_s3_growth.step_letter` (with `step_bounds` for `a ≤ |𝓑_Y| ≤ b`); "every
further letter adds at most `2Δ` to this difference ... the two sets in the box of `Y_k` differ in at most
`2kΔ` elements" is `lem_s3_growth.step_word`; "On average over all permutations `γ` of `Y`, the sets `γ𝓑_Y`
and `𝓑_Y` differ in at least `|𝓑_Y| ≥ a` elements, since `|𝓑_Y| ≤ b ≤ p!/2`" is
`lem_s3_growth.step_average` with `step_expectation_lower`; "every permutation of `Y` is such a word with
`l ≤ L`" is the hypothesis of the lemma, used in `step_expectation_upper`; "Hence, `2L(b-a) ≥ a`, that is,
`b ≥ a(1+1/(2L))`" is `lem_s3_growth.step_conclude`. The remaining sentences describe the drawing. -/
def lem_s3_growth : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p, 1 ≤ p → p ≤ s.N → ∀ g h h', 1 ≤ g → g ≤ h → h < h' → h' ≤ s.m →
    ∀ L : ℕ, 1 ≤ L →
    (∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y, s.IsWordLE p (h + 1) h' γ L) →
    ∀ a : ℝ, 1 ≤ a →
    (∃ X : Finset ℕ, IsPSet s.N p X ∧ ∀ Y : Finset ℕ, IsPSet s.N p Y →
      a ≤ ((s.fiber g h X Y).card : ℝ)) →
    (s.maxFiber g h' p : ℝ) ≤ (p.factorial : ℝ) / 2 →
    a * (1 + 1 / (2 * (L : ℝ))) ≤ (s.maxFiber g h' p : ℝ)

/-- Proof of `lem:s3-growth` (lines 9267-9269): "Let `F = [h+1,h']` and `Δ = b-a`. Let `X` be the source set
of the hypothesis, and for each `p`-set `Y`, let `𝓑_Y = Φ_{g,h}(X,Y)`. By the choice of `X` and by
`lem:s3-join-pairings`(iii), we have `a ≤ |𝓑_Y| ≤ b`." (Hypotheses: `S3Refs.GrowthHyp`.) -/
def lem_s3_growth.step_bounds : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p g h h' L a X, s.GrowthHyp p g h h' L a X →
    ∀ Y : Finset ℕ, IsPSet s.N p Y →
      a ≤ ((s.fiber g h X Y).card : ℝ) ∧ (s.fiber g h X Y).card ≤ s.maxFiber g h' p

/-- Proof of `lem:s3-growth` (lines 9270-9277): "For a bijection `β : Y → Z`, let
`β𝓑_Y = {β ∘ φ | φ ∈ 𝓑_Y}`, and let `△` denote the symmetric difference. If a bijection `β : Y → Z` is
realized in `F`, then `β𝓑_Y` and `𝓑_Z` are both subsets of `Φ_{g,h'}(X,Z)`, by `lem:s3-join-pairings`.
Hence, their union has at most `b` elements. As each of them has at least `a` elements, we obtain
`|β𝓑_Y △ 𝓑_Z| ≤ 2(b-a) = 2Δ`. Applying `β⁻¹` to both sets, we obtain the same bound
`|β⁻¹𝓑_Z △ 𝓑_Y| ≤ 2Δ` for the inverse `β⁻¹ : Z → Y`."

Formalization: `β𝓑_Y` is `compSet β 𝓑_Y`; `△` is `symmDiff`; `Y, Z` are `p`-sets; `b = maxFiber g h' p`. -/
def lem_s3_growth.step_letter : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p g h h' L a X, s.GrowthHyp p g h h' L a X →
    ∀ Y Z : Finset ℕ, IsPSet s.N p Y → IsPSet s.N p Z → ∀ β : ↥Y ≃ ↥Z, s.IsRealized (h + 1) h' β →
      ((symmDiff (compSet β (s.fiber g h X Y)) (s.fiber g h X Z)).card : ℝ) ≤
          2 * ((s.maxFiber g h' p : ℝ) - a) ∧
      ((symmDiff (compSet β.symm (s.fiber g h X Z)) (s.fiber g h X Y)).card : ℝ) ≤
          2 * ((s.maxFiber g h' p : ℝ) - a)

/-- Proof of `lem:s3-growth` (lines 9278-9282): "The size of the symmetric difference satisfies the triangle
inequality and is preserved by bijections. Hence, for every word `f : Y → Z` of length `l` in `F`, we have
`|f𝓑_Y △ 𝓑_Z| ≤ 2lΔ`." -/
def lem_s3_growth.step_word : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p g h h' L a X, s.GrowthHyp p g h h' L a X →
    ∀ (Y Z : Finset ℕ) (f : ↥Y ≃ ↥Z) (l : ℕ), s.IsWord p (h + 1) h' Y Z f l →
      ((symmDiff (compSet f (s.fiber g h X Y)) (s.fiber g h X Z)).card : ℝ) ≤
        2 * l * ((s.maxFiber g h' p : ℝ) - a)

/-- Proof of `lem:s3-growth` (lines 9288-9292): "Let `c = |𝓑_Y|`, and choose `γ` uniformly at random among
the `p!` permutations of `Y`. For each fixed bijection from `X` to `Y`, its composition with `γ` is uniformly
distributed among all `p!` such bijections. Hence ... we obtain `𝔼_γ|γ𝓑_Y △ 𝓑_Y| = 2c(1 - c/p!)`".

Formalization: the expectation is the average over the `p!` permutations `γ` of `Y`; the identity holds for
every set `𝓑` of bijections `X → Y` between sets of the same size `p` (no probability theory is used). -/
def lem_s3_growth.step_average : Prop :=
  ∀ (X Y : Finset ℕ) (p : ℕ), X.card = p → Y.card = p → ∀ B : Finset (↥X ≃ ↥Y),
    (∑ γ : Equiv.Perm ↥Y, ((symmDiff (compSet γ B) B).card : ℝ)) / (p.factorial : ℝ) =
      2 * (B.card : ℝ) * (1 - (B.card : ℝ) / (p.factorial : ℝ))

/-- Proof of `lem:s3-growth` (lines 9289-9292): "Hence, since `c ≤ b ≤ p!/2`, we obtain ...
`= 2c(1 - c/p!) ≥ c`" (real arithmetic, for a natural number `c ≤ p!/2`). -/
def lem_s3_growth.step_expectation_lower : Prop :=
  ∀ c p : ℕ, (c : ℝ) ≤ (p.factorial : ℝ) / 2 →
    (c : ℝ) ≤ 2 * (c : ℝ) * (1 - (c : ℝ) / (p.factorial : ℝ))

/-- Proof of `lem:s3-growth` (lines 9285-9287 and 9294): "Now let `Y` be a `p`-set. By hypothesis, every
permutation `γ : Y → Y` is a word of length at most `L` in `F`. Thus, `|γ𝓑_Y △ 𝓑_Y| ≤ 2LΔ` for every such
`γ`. ... As this expectation is at most `2LΔ`" (the average over the `p!` permutations of `Y`). -/
def lem_s3_growth.step_expectation_upper : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting →
    ∀ p g h h' L a X, s.GrowthHyp p g h h' L a X →
    ∀ Y : Finset ℕ, IsPSet s.N p Y →
      (∑ γ : Equiv.Perm ↥Y, ((symmDiff (compSet γ (s.fiber g h X Y)) (s.fiber g h X Y)).card : ℝ)) /
          (p.factorial : ℝ) ≤ 2 * L * ((s.maxFiber g h' p : ℝ) - a)

/-- Proof of `lem:s3-growth` (line 9294): "we conclude that `2L(b-a) ≥ a`, that is, `b ≥ a(1 + 1/(2L))`"
(real arithmetic, for an integer `L ≥ 1`). -/
def lem_s3_growth.step_conclude : Prop :=
  ∀ (a b : ℝ) (L : ℕ), 1 ≤ L → a ≤ 2 * L * (b - a) → a * (1 + 1 / (2 * (L : ℝ))) ≤ b

/-- Line 9300: "The next theorem needs no uniformity, and its bounds are polynomial."

Formalization: the width `N = 4(4p-7)(w-1)` and the number `2Q` of clusters of `thm:s3-extraction` are
given, on the range `w ≥ p ≥ 2` of the theorem, by polynomials with integer coefficients in `p` and `w`
(variables `0 ↦ p`, `1 ↦ w`). Reading: integer coefficients, as for every polynomial of Section 13 (see
`IsPolyOfDegree`); the closed forms of `thm:s3-extraction` are built from `p`, `w` and integer constants by
sums, products and subtractions that are exact on this range, and the rational reading follows. -/
def sec_s3_growth.bounds_polynomial : Prop :=
  ∃ PN PQ : MvPolynomial (Fin 2) ℤ, ∀ p w : ℕ, 2 ≤ p → p ≤ w →
    MvPolynomial.eval (![(p : ℤ), (w : ℤ)]) PN = (bufferN p w : ℤ) ∧
    MvPolynomial.eval (![(p : ℤ), (w : ℤ)]) PQ = (2 * bufferQ p : ℤ)

/-! ## `thm:s3-extraction`: buffers of bounded rank -/

/-- `thm:s3-extraction` (lines 9302-9310): "Let `w ≥ p ≥ 2` be integers, and let `N = 4(4p-7)(w-1)`,
`T = 4p-3`, `L = (12p+1)p³`, `M = 2Lp²`, `Q = 3+M(T+1)`. Let `(𝓢,𝓟)` be a path of well-linked sets of width
`N` in `D` with `2Q` clusters `S_1, …, S_{2Q}`, each of which has one-shift routing. Then there are sets
`A* ⊆ A(S_1)` and `B* ⊆ B(S_{2Q})` of size `w`, and linear orders of `A*` and of `B*`, for which `A*` and
`B*` have increasing linkage through rank `p` in `D(𝓢,𝓟)`. Moreover, `A*` is well-linked to `B*` in
`D(𝓢,𝓟)`."

Formalization: `N = bufferN p w`, `Q = bufferQ p` (`Paper.Defs.Stage3`); the path is `IsWLPath D P N 1 (2Q)`
(clusters `S_1, …, S_{2Q}`, union `P.part 1 (2Q)`); one-shift routing of a cluster is
`ClusterHasOneShiftRouting`; the conclusion is `HasBufferSets P 1 (2Q) w p`. -/
def thm_s3_extraction : Prop :=
  ∀ w p : ℕ, 2 ≤ p → p ≤ w →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V),
    IsWLPath D P (bufferN p w) 1 (2 * bufferQ p) →
    (∀ i ∈ Finset.Icc 1 (2 * bufferQ p), ClusterHasOneShiftRouting P i) →
    HasBufferSets P 1 (2 * bufferQ p) w p

/-- Proof of `thm:s3-extraction` (line 9386): "Note that `N ≥ 4(w-1) ≥ w ≥ p`, since `4p-7 ≥ 1` and
`w ≥ 2`." (For all integers `w ≥ p ≥ 2`.) -/
def thm_s3_extraction.step_N : Prop :=
  ∀ w p : ℕ, 2 ≤ p → p ≤ w → 1 ≤ 4 * p - 7 ∧ 4 * (w - 1) ≤ bufferN p w ∧ w ≤ 4 * (w - 1) ∧ p ≤ w

/-- Proof of `thm:s3-extraction` (lines 9387-9388): "Choose references and local orders as in
`def:s3-oneshift-refs`. By `lem:consecutive`, `A(S_1)` is well-linked to `B(S_{2Q})` in `D(𝓢,𝓟)`, so the
subsets of these outer interfaces that we choose below inherit well-linkedness."

Formalization: for every path of well-linked sets with clusters `S_1, …, S_m`, `A(S_1)` is well-linked to
`B(S_m)` in `D_{1,m}`, and so is every subset of `A(S_1)` to every subset of `B(S_m)`. (That references and
local orders can be chosen is `def_s3_oneshift_refs.identity_exists` and `def_s3_temporal`.) -/
def thm_s3_extraction.step_wl : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (N m : ℕ), IsWLPath D P N 1 m →
    WellLinkedTo (P.part 1 m) (P.A 1) (P.B m) ∧
    ∀ A' ⊆ P.A 1, ∀ B' ⊆ P.B m, WellLinkedTo (P.part 1 m) A' B'

/-- Proof of `thm:s3-extraction` (lines 9390-9394): "We treat each half `H = [g, g+Q-1]`, for `g = 1` and
`g = Q+1`, as follows. We reserve the first and the last cluster of `H`, and we start with `J_0 = {g+1}`.
For `i = 1, …, M`, we append one cluster to `J_{i-1}` to form `J'_i`, and then we append a block `F_i` of
`T` consecutive clusters to `J'_i` to form `J_i`. Thus, `J_M = [g+1, g+Q-2]` consists of all clusters of
`H` except the two reserved ones (see `fig:s3-extraction`). Let `j_i` be the first index of `F_i`."

Formalization: with `J_i = [g+1, extJEnd g T i]`, `J'_i = [g+1, extJEnd g T (i-1) + 1]` and
`F_i = [extJEnd g T (i-1) + 2, extJEnd g T i]`: `J_0 = {g+1}`; for `i ∈ [M]`, `F_i` has `T` clusters and
`J_i` ends where `F_i` ends; `J_M` ends at `g + Q - 2`, the cluster before the last cluster `g + Q - 1` of
`H`; and `Q ≥ 3`, so that `J_M = [g+1, g+Q-2]` is a non-empty interval of `H` strictly between the two
reserved clusters `g` and `g + Q - 1`. -/
def thm_s3_extraction.step_layout : Prop :=
  ∀ p : ℕ, 2 ≤ p → ∀ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) →
    extJEnd g (bufferT p) 0 = g + 1 ∧
    (∀ i ∈ Finset.Icc 1 (bufferM p),
      extJEnd g (bufferT p) i + 1 - (extJEnd g (bufferT p) (i - 1) + 2) = bufferT p) ∧
    extJEnd g (bufferT p) (bufferM p) + 2 = g + bufferQ p ∧ 3 ≤ bufferQ p

/-- Proof of `thm:s3-extraction` (lines 9396-9406): "First, suppose that, for some block `F_i` in either
half, `(F_i, j_i)` has no long pair (see `def:s3-long-pair`). Since `N = 4(4p-7)(w-1)` and `|F_i| = 4p-3`,
`lem:s3-window` applies to `F_i` and `j_i` and gives us labels `λ_1, …, λ_{2w-1}`. We define the sets
`A* = {a_1(λ_1), …, a_1(λ_w)}`, `B* = {b_{2Q}(λ_w), …, b_{2Q}(λ_{2w-1})}`, and we order them as listed. By
`lem:s3-window`, every increasing partial matching of rank at most `p` between the labels of `A*` and those
of `B*` is realized in `F_i`. We extend these realizations along the references to the outer interfaces,
by `lem:s3-join-pairings`(iii). Hence, `A*` and `B*` have increasing linkage through rank `p` in
`D(𝓢,𝓟)`, and we are done."

Formalization: in the setting of the proof (`S3Refs.ExtrHyp`), if `(F_i, j_i)` has no long pair for some
half `g` and some `i ∈ [M]`, then the conclusion of the theorem holds (`HasBufferSets`). -/
def thm_s3_extraction.step_case_no_long_pair : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    ∀ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) → ∀ i ∈ Finset.Icc 1 (bufferM p),
      ¬ s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
          (extJEnd g (bufferT p) (i - 1) + 2) →
      HasBufferSets s.P 1 (2 * bufferQ p) w p

/-- Proof of `thm:s3-extraction` (lines 9408-9410): "We may therefore assume that `(F_i, j_i)` has a long
pair for every block `F_i` in both halves. By `lem:s3-short-words`, every permutation of every `p`-set is
then a word of length at most `2p³` in `F_i`, and hence of length at most `L`, since `2p³ ≤ L`. We remark that
the proof uses `L` only through this inequality."

Formalization: `2p³ ≤ L`, and if `(F_i, j_i)` has a long pair, every permutation of every `p`-set is a word
of length at most `L` in `F_i`. (The remark is reflected in the statements of the other steps, which hold for
every integer `L ≥ 1`: `step_binomial`, `step_contradiction`.) -/
def thm_s3_extraction.step_words_L : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    2 * p ^ 3 ≤ bufferL p ∧
    ∀ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) → ∀ i ∈ Finset.Icc 1 (bufferM p),
      s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
          (extJEnd g (bufferT p) (i - 1) + 2) →
      ∀ Y : Finset ℕ, IsPSet s.N p Y → ∀ γ : Equiv.Perm ↥Y,
        s.IsWordLE p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i) γ (bufferL p)

/-- Proof of `thm:s3-extraction` (lines 9411-9415): "In each half, let `m_i` be the maximum size of a
rank-`p` fiber of `J_i`. Writing `Φ_J` for the fibers of an interval `J`, we choose, for each `i ∈ [M]`, a
fiber `Φ_{J_{i-1}}(X_i, Y_i)` of size `m_{i-1}`. For every `p`-set `Y`, the cluster appended to `J_{i-1}`
realizes a bijection `η_Y : Y_i → Y`, by `lem:s3-join-pairings`(v). By (ii) of the same observation, the map
`φ ↦ η_Y ∘ φ` injects this maximum fiber into `Φ_{J'_i}(X_i, Y)`. Thus, `|Φ_{J'_i}(X_i, Y)| ≥ m_{i-1}` for
every `p`-set `Y`." -/
def thm_s3_extraction.step_eta : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    ∀ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) → ∀ i ∈ Finset.Icc 1 (bufferM p),
    ∀ Xi Yi : Finset ℕ, IsPSet s.N p Xi → IsPSet s.N p Yi →
      (s.fiber (g + 1) (extJEnd g (bufferT p) (i - 1)) Xi Yi).card =
        s.maxFiber (g + 1) (extJEnd g (bufferT p) (i - 1)) p →
      ∀ Y : Finset ℕ, IsPSet s.N p Y →
        s.maxFiber (g + 1) (extJEnd g (bufferT p) (i - 1)) p ≤
          (s.fiber (g + 1) (extJEnd g (bufferT p) (i - 1) + 1) Xi Y).card

/-- Proof of `thm:s3-extraction` (lines 9417-9422): "By contradiction, assume that `m_M ≤ p!/2`. Since
extending an interval does not shrink its fibers (`lem:s3-join-pairings`(iii)), the same bound holds for
all `m_i`. Hence, we can apply `lem:s3-growth`, with our value of `L`, to `J'_i` followed by `F_i` and obtain
`m_i ≥ (1 + 1/(2L)) m_{i-1}` (`i ∈ [M]`)."

Formalization: in a half `g` in which every `(F_i, j_i)` has a long pair, if `m_M ≤ p!/2` then
`m_i ≥ (1 + 1/(2L)) m_{i-1}` for every `i ∈ [M]` (`m_i = maxFiber (g+1) (extJEnd g T i) p`). -/
def thm_s3_extraction.step_growth : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    ∀ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) →
    (∀ i ∈ Finset.Icc 1 (bufferM p),
      s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
        (extJEnd g (bufferT p) (i - 1) + 2)) →
    (s.maxFiber (g + 1) (extJEnd g (bufferT p) (bufferM p)) p : ℝ) ≤ (p.factorial : ℝ) / 2 →
    ∀ i ∈ Finset.Icc 1 (bufferM p),
      (1 + 1 / (2 * (bufferL p : ℝ))) * (s.maxFiber (g + 1) (extJEnd g (bufferT p) (i - 1)) p : ℝ) ≤
        (s.maxFiber (g + 1) (extJEnd g (bufferT p) i) p : ℝ)

/-- Proof of `thm:s3-extraction` (line 9423): "By the binomial theorem, we have `(1 + 1/(2L))^{2L} ≥ 2`."
Formalization: for every integer `L ≥ 1` (the remark of line 9410: `L` is used only through `2p³ ≤ L`). -/
def thm_s3_extraction.step_binomial : Prop :=
  ∀ L : ℕ, 1 ≤ L → (2 : ℝ) ≤ (1 + 1 / (2 * (L : ℝ))) ^ (2 * L)

/-- Proof of `thm:s3-extraction` (lines 9424-9429): "Since `m_0 ≥ 1` and `M = 2Lp²`, we obtain
`m_M ≥ (1 + 1/(2L))^M ≥ 2^{p²} > p^p ≥ p!`, a contradiction."

Formalization: for integers `p ≥ 2`, `L ≥ 1`, `M = 2Lp²`, and every real sequence `m_0, …, m_M` with
`m_0 ≥ 1` and `m_i ≥ (1 + 1/(2L)) m_{i-1}` for `i ∈ [M]`: the displayed chain. (`L` arbitrary, see
`step_binomial`.) -/
def thm_s3_extraction.step_contradiction : Prop :=
  ∀ p L : ℕ, 2 ≤ p → 1 ≤ L → ∀ m : ℕ → ℝ, 1 ≤ m 0 →
    (∀ i ∈ Finset.Icc 1 (2 * L * p ^ 2), (1 + 1 / (2 * (L : ℝ))) * m (i - 1) ≤ m i) →
    (1 + 1 / (2 * (L : ℝ))) ^ (2 * L * p ^ 2) ≤ m (2 * L * p ^ 2) ∧
    (2 : ℝ) ^ (p ^ 2) ≤ (1 + 1 / (2 * (L : ℝ))) ^ (2 * L * p ^ 2) ∧
    (p : ℝ) ^ p < (2 : ℝ) ^ (p ^ 2) ∧ (p.factorial : ℝ) ≤ (p : ℝ) ^ p

/-- Proof of `thm:s3-extraction` (line 9430): "Thus, in each half, `J_M` has a rank-`p` fiber with more than
`p!/2` elements" (under the assumption that every `(F_i, j_i)` has a long pair, line 9408). -/
def thm_s3_extraction.step_large_fiber : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    ∀ g : ℕ, (g = 1 ∨ g = bufferQ p + 1) →
    (∀ i ∈ Finset.Icc 1 (bufferM p),
      s.HasLongPair p (extJEnd g (bufferT p) (i - 1) + 2) (extJEnd g (bufferT p) i)
        (extJEnd g (bufferT p) (i - 1) + 2)) →
    ∃ U V' : Finset ℕ, IsPSet s.N p U ∧ IsPSet s.N p V' ∧
      (p.factorial : ℝ) / 2 < ((s.fiber (g + 1) (extJEnd g (bufferT p) (bufferM p)) U V').card : ℝ)

/-- Proof of `thm:s3-extraction` (lines 9431-9437): "We denote these two fibers, in path order, by
`𝓐 = Φ_{g_1,h_1}(U_1,V_1)`, `𝓑 = Φ_{g_2,h_2}(U_2,V_2)`, where `[g_1,h_1] = [2, Q-1]` and
`[g_2,h_2] = [Q+2, 2Q-1]` are the two intervals `J_M`. The reserved first and last clusters of the two
halves form non-empty intervals before, between, and after the two intervals `J_M`."

Formalization: for `g = 1` and `g = Q+1`, `J_M = [g+1, extJEnd g T M]` is `[2, Q-1]`, resp. `[Q+2, 2Q-1]`;
the reserved intervals `[1,1]`, `[Q, Q+1]`, `[2Q, 2Q]` are non-empty and adjacent to them. -/
def thm_s3_extraction.step_fibers : Prop :=
  ∀ p : ℕ, 2 ≤ p →
    extJEnd 1 (bufferT p) (bufferM p) = bufferQ p - 1 ∧
    extJEnd (bufferQ p + 1) (bufferT p) (bufferM p) = 2 * bufferQ p - 1 ∧
    1 + 1 = 2 ∧ 2 ≤ bufferQ p - 1 ∧ (bufferQ p - 1) + 1 = bufferQ p ∧
    (bufferQ p + 1) + 1 = bufferQ p + 2 ∧ (2 * bufferQ p - 1) + 1 = 2 * bufferQ p

/-- Proof of `thm:s3-extraction` (lines 9439-9449): "We now show that every bijection between two `p`-sets
is realized in `[1,2Q]`. We fix `p`-sets `X, Y` and a bijection `φ : X → Y`. By `lem:s3-join-pairings`(v),
we can choose bijections `σ : X → U_1`, `τ : V_1 → U_2`, and `ω : V_2 → Y` that are realized in the reserved
intervals `[1,1]`, `[Q,Q+1]`, and `[2Q,2Q]`, respectively. Each of the families
`{φ ∘ (τ ∘ α ∘ σ)⁻¹ | α ∈ 𝓐}`, `{ω ∘ β | β ∈ 𝓑}` consists of bijections `U_2 → Y` and has more than `p!/2`
elements. Since there are only `p!` such bijections, the two families intersect, and hence
`φ = ω ∘ β ∘ τ ∘ α ∘ σ` for some `α ∈ 𝓐` and `β ∈ 𝓑`. By `lem:s3-join-pairings`(ii), the bijection `φ` is
realized in `[1,2Q]`."

Formalization: in the setting of the proof, if `|Φ_{2,Q-1}(U_1,V_1)| > p!/2` and
`|Φ_{Q+2,2Q-1}(U_2,V_2)| > p!/2` for `p`-sets `U_1, V_1, U_2, V_2`, then every bijection between two `p`-sets
is realized in `[1, 2Q]`. -/
def thm_s3_extraction.step_all_bijections : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    ∀ U₁ V₁ U₂ V₂ : Finset ℕ, IsPSet s.N p U₁ → IsPSet s.N p V₁ → IsPSet s.N p U₂ →
    IsPSet s.N p V₂ →
    (p.factorial : ℝ) / 2 < ((s.fiber 2 (bufferQ p - 1) U₁ V₁).card : ℝ) →
    (p.factorial : ℝ) / 2 < ((s.fiber (bufferQ p + 2) (2 * bufferQ p - 1) U₂ V₂).card : ℝ) →
    ∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y → ∀ φ : ↥X ≃ ↥Y,
      s.IsRealized 1 (2 * bufferQ p) φ

/-- Proof of `thm:s3-extraction` (lines 9450-9451): "Every bijection of smaller rank extends to one of rank
`p`, so, by restriction (`lem:s3-join-pairings`(iv)), every bijection of rank at most `p` is realized in
`[1,2Q]` as well." -/
def thm_s3_extraction.step_smaller_rank : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    (∀ X Y : Finset ℕ, IsPSet s.N p X → IsPSet s.N p Y → ∀ φ : ↥X ≃ ↥Y,
      s.IsRealized 1 (2 * bufferQ p) φ) →
    ∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card → X.card ≤ p →
      ∀ φ : ↥X ≃ ↥Y, s.IsRealized 1 (2 * bufferQ p) φ

/-- Proof of `thm:s3-extraction` (lines 9451-9453): "Finally, since `N ≥ w`, we can choose any two sets of
`w` labels, one for each outer interface, and order each of them arbitrarily. We let `A*` and `B*` be the
corresponding sets of vertices of the outer interfaces, ordered in the same way. Hence, `A*` and `B*` have
increasing linkage through rank `p` in `D(𝓢,𝓟)`, and `A*` is well-linked to `B*` in `D(𝓢,𝓟)`, as
required." -/
def thm_s3_extraction.step_final : Prop :=
  ∀ (V : Type) [DecidableEq V] [Inhabited V] (s : S3Refs V), s.IsSetting → ∀ w p, s.ExtrHyp w p →
    (∀ X Y : Finset ℕ, X ⊆ Finset.Icc 1 s.N → Y ⊆ Finset.Icc 1 s.N → X.card = Y.card → X.card ≤ p →
      ∀ φ : ↥X ≃ ↥Y, s.IsRealized 1 (2 * bufferQ p) φ) →
    HasBufferSets s.P 1 (2 * bufferQ p) w p

/-- `fig:s3-extraction` (lines 9312-9383), caption: "The layout in the proof of `thm:s3-extraction`, drawn
with `M = 2` rounds and blocks of `T = 3` clusters instead of `M = 2Lp²` and `T = 4p-3`, so that each half
has `Q = 3 + M(T+1) = 11` clusters. In each half `[g, g+Q-1]`, for `g = 1` and `g = Q+1`, the first and the
last cluster (hatched) are reserved, and `J_0 = {g+1}`. Round `i` appends one cluster (orange) to
`J_{i-1}`, forming `J'_i`, and then the block `F_i` of `T` clusters, forming `J_i`. This yields
`J_M = [g+1, g+Q-2]`." (The other sentences of the caption restate the proof:
`thm_s3_extraction.step_eta`, `step_all_bijections`.)

Formalization: the drawn layout (reserved clusters `1, 11, 12, 22`; appended clusters `3, 7, 14, 18`;
blocks `[4,6]`, `[8,10]`, `[15,17]`, `[19,21]`; `J_M = [2,10]` and `[13,21]`) agrees with the formulas of
`extJEnd` for `T = 3`, `M = 2`, `Q = 11`. -/
def fig_s3_extraction : Prop :=
  3 + 2 * (3 + 1) = 11 ∧ 11 + 1 = 12 ∧ 1 + 11 - 1 = 11 ∧ 12 + 11 - 1 = 22 ∧
  extJEnd 1 3 0 = 2 ∧ extJEnd 12 3 0 = 13 ∧
  extJEnd 1 3 0 + 1 = 3 ∧ extJEnd 1 3 1 + 1 = 7 ∧ extJEnd 12 3 0 + 1 = 14 ∧ extJEnd 12 3 1 + 1 = 18 ∧
  extJEnd 1 3 0 + 2 = 4 ∧ extJEnd 1 3 1 = 6 ∧ extJEnd 1 3 1 + 2 = 8 ∧ extJEnd 1 3 2 = 10 ∧
  extJEnd 12 3 0 + 2 = 15 ∧ extJEnd 12 3 1 = 17 ∧ extJEnd 12 3 1 + 2 = 19 ∧ extJEnd 12 3 2 = 21 ∧
  extJEnd 1 3 2 = 1 + 11 - 2 ∧ extJEnd 12 3 2 = 12 + 11 - 2

/-! ## `sec:s3-parameters`: a rooted acyclic grid (`lem:anchored-grid`) -/

/-- `lem:anchored-grid` (lines 9461-9477), first claim: "Let `K ≥ 2` be an integer, and let `w = w_K` and
`q = q_K` be the assembly parameters of `lem:s3-assembly`. Let `N` and `Q` be the buffer parameters of
`thm:s3-extraction` for `p = K` and output width `w` ... `ℓ_A = (w-1)⁴`, `ℓ_B = 2Q((N-1)⁴+1) - 1`, and let
`W(K) = (N-1)² + 1`, `C(K) = (q+1)ℓ_B + qℓ_A + 2q`. Then `W` and `C` are polynomials in `K` of degrees `10`
and `29`, respectively".

Formalization: `W = anchorW`, `C = anchorC` (`Paper.Defs.Stage3`); "a polynomial in `K` of degree `d`" is
`IsPolyOfDegree` (a polynomial with integer coefficients of degree `d` that agrees with the parameter at
every integer `K ≥ 2`; reading: integer coefficients, the convention of Section 13, see `IsPolyOfDegree`
and `thm_stage3.degrees`). -/
def lem_anchored_grid.degrees : Prop := IsPolyOfDegree anchorW 10 ∧ IsPolyOfDegree anchorC 29

/-- `lem:anchored-grid` (lines 9477-9478), second claim: "and their values at integers `K ≥ 2` are positive
integers" (the values are natural numbers by definition, and they agree with the polynomials of
`lem_anchored_grid.degrees`). -/
def lem_anchored_grid.positive : Prop := ∀ K : ℕ, 2 ≤ K → 0 < anchorW K ∧ 0 < anchorC K

/-- `lem:anchored-grid` (line 9478), third claim: "with `C(K) ≥ K`" (for integers `K ≥ 2`). -/
def lem_anchored_grid.C_ge_K : Prop := ∀ K : ℕ, 2 ≤ K → K ≤ anchorC K

/-- `lem:anchored-grid` (lines 9478-9479), fourth claim: "Moreover, every path of well-linked sets of width
at least `W(K)` with at least `C(K)` clusters contains an acyclic grid of size `K` rooted in it (see
`def:s3-grid`)."

Formalization: for every path of well-linked sets `P` of width `w ≥ W(K)` in a digraph `D`, with clusters
`S_a, …, S_b` (any numbering, as allowed after `def:wl-path`) and `b + 1 - a ≥ C(K)` clusters, its union
`D_{a,b}` contains an acyclic grid of size `K` rooted in it (`HasRootedGrid`, `Paper.Defs.Stage3`). -/
def lem_anchored_grid.grid : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (w a b : ℕ),
    IsWLPath D P w a b → anchorW K ≤ w → anchorC K ≤ b + 1 - a → HasRootedGrid P a b K

/-- `lem:anchored-grid` (lines 9461-9479), the whole statement: the conjunction of its four claims
(`degrees`, `positive`, `C_ge_K`, `grid`). -/
def lem_anchored_grid : Prop :=
  lem_anchored_grid.degrees ∧ lem_anchored_grid.positive ∧ lem_anchored_grid.C_ge_K ∧
    lem_anchored_grid.grid

/-- Proof of `lem:anchored-grid` (lines 9482-9489): "We first verify the claims about `W` and `C`, using the
following degrees in `K` (see the remark after `lem:s3-assembly` for `w` and `q`): `w` 4, `q` 2, `N` 5,
`L` 4, `M` 6, `Q` 7, `ℓ_A` 16, `ℓ_B` 27. Since all leading coefficients are positive, we have `deg W = 10`
and `deg C = 29`."

Formalization: each listed parameter (at `p = K`, `w = w_K`) is a polynomial in `K` with integer
coefficients of the listed degree and with positive leading coefficient (`IsPolyOfDegreePos`). For `w` and
`q` the paper refers to the remark after `lem:s3-assembly` (`lem_s3_assembly.param_degrees`), which gives
the degrees; the positivity of their leading coefficients follows from it, since a polynomial of positive
degree with a negative leading coefficient takes negative values at large integers, while `w_K` and `q_K`
are natural numbers. -/
def lem_anchored_grid.step_degree_table : Prop :=
  IsPolyOfDegreePos assemblyW 4 ∧ IsPolyOfDegreePos assemblyQ 2 ∧ IsPolyOfDegreePos anchorN 5 ∧
  IsPolyOfDegreePos bufferL 4 ∧ IsPolyOfDegreePos bufferM 6 ∧ IsPolyOfDegreePos anchorQ 7 ∧
  IsPolyOfDegreePos anchorLA 16 ∧ IsPolyOfDegreePos anchorLB 27

/-- Proof of `lem:anchored-grid` (lines 9490-9491): "For `K ≥ 2`, we have `w ≥ 2K ≥ 4` and `Q ≥ 3`, and also
`N ≥ 4(w-1) ≥ w`, since `4K-7 ≥ 1`."

Formalization: in `ℤ` (so that no subtraction is truncated): `w_K ≥ 2K ≥ 4`, `Q ≥ 3`, `4K - 7 ≥ 1`,
`N = 4(4K-7)(w_K-1)` (the natural-number value of `anchorN` agrees with the integer expression),
`N ≥ 4(w_K - 1) ≥ w_K`. -/
def lem_anchored_grid.step_param_bounds : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    2 * (K : ℤ) ≤ assemblyW K ∧ (4 : ℤ) ≤ 2 * K ∧ (3 : ℤ) ≤ anchorQ K ∧ (1 : ℤ) ≤ 4 * K - 7 ∧
    (anchorN K : ℤ) = 4 * (4 * (K : ℤ) - 7) * ((assemblyW K : ℤ) - 1) ∧
    4 * ((assemblyW K : ℤ) - 1) ≤ anchorN K ∧ (assemblyW K : ℤ) ≤ 4 * ((assemblyW K : ℤ) - 1)

/-- Proof of `lem:anchored-grid` (line 9491): "Hence, all parameters are positive integers."

Formalization: `w, q, N, T, L, M, Q, ℓ_A, ℓ_B, W, C` are positive for every integer `K ≥ 2` (they are
natural numbers by definition; `step_param_bounds` and `step_degree_table` show that the natural-number
subtractions in their definitions are exact). -/
def lem_anchored_grid.step_params_positive : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    0 < assemblyW K ∧ 0 < assemblyQ K ∧ 0 < anchorN K ∧ 0 < bufferT K ∧ 0 < bufferL K ∧
    0 < bufferM K ∧ 0 < anchorQ K ∧ 0 < anchorLA K ∧ 0 < anchorLB K ∧ 0 < anchorW K ∧ 0 < anchorC K

/-- Proof of `lem:anchored-grid` (line 9492): "Moreover, `C(K) ≥ 2q ≥ K`." -/
def lem_anchored_grid.step_C_bound : Prop :=
  ∀ K : ℕ, 2 ≤ K → 2 * assemblyQ K ≤ anchorC K ∧ K ≤ 2 * assemblyQ K

/-- Proof of `lem:anchored-grid` (lines 9494-9495): "Now let `(𝓢,𝓟)` be a path of well-linked sets of width
at least `W(K)` with at least `C(K)` clusters. By `rem:restrict`, we may assume that its width is exactly
`W(K)`, since a grid rooted in a consistent restriction is rooted in `(𝓢,𝓟)`."

Formalization (the reduction): if every path of well-linked sets of width exactly `W(K)` with clusters
`S_0, …, S_ℓ`, `ℓ + 1 ≥ C(K)`, contains a rooted acyclic grid of size `K`, then so does every such path of
width at least `W(K)`. -/
def lem_anchored_grid.step_restrict : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    (∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (ℓ : ℕ),
      IsWLPath D P (anchorW K) 0 ℓ → anchorC K ≤ ℓ + 1 → HasRootedGrid P 0 ℓ K) →
    ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (w ℓ : ℕ),
      IsWLPath D P w 0 ℓ → anchorW K ≤ w → anchorC K ≤ ℓ + 1 → HasRootedGrid P 0 ℓ K

/-- Proof of `lem:anchored-grid` (lines 9496-9498): "We partition its clusters into alternating buffer and
active blocks `B_0, A_1, B_1, …, A_q, B_q`, where every `A_i` has `ℓ_A` clusters, every `B_i` has `ℓ_B`
clusters, and one cluster is reserved as a joint between any two consecutive blocks. Any excess clusters at
the end are included in `B_q`, so that `B_0` and `B_q` retain the outer interfaces of `(𝓢,𝓟)`."

Formalization: for clusters `S_0, …, S_ℓ` with `ℓ + 1 ≥ C(K)`, the blocks `ν ∈ [2q+1]` (`ν = 2i+1` is `B_i`,
`ν = 2i` is `A_i`) with the intervals `[agStart ν, agEnd ν]` satisfy the conditions of `obs:s3-blocks`
(`IsBlockIntervals`: non-empty, `α_1 = 0`, `β_{2q+1} = ℓ`, `α_{ν+1} = β_ν + 2`); every active block has
exactly `ℓ_A` clusters, every buffer block other than `B_q` exactly `ℓ_B`, and `B_q` at least `ℓ_B`. -/
def lem_anchored_grid.step_partition : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ℓ : ℕ, anchorC K ≤ ℓ + 1 →
    IsBlockIntervals ℓ (2 * assemblyQ K + 1) (agStart (anchorLA K) (anchorLB K))
        (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ) ∧
    (∀ ν ∈ Finset.Icc 1 (2 * assemblyQ K + 1), ν % 2 = 0 →
      agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν + 1 - agStart (anchorLA K) (anchorLB K) ν =
        anchorLA K) ∧
    (∀ ν ∈ Finset.Icc 1 (2 * assemblyQ K), ν % 2 = 1 →
      agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν + 1 - agStart (anchorLA K) (anchorLB K) ν =
        anchorLB K) ∧
    anchorLB K ≤ agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ (2 * assemblyQ K + 1) + 1 -
      agStart (anchorLA K) (anchorLB K) (2 * assemblyQ K + 1)

/-- Proof of `lem:anchored-grid` (lines 9609-9611), the parameters of the buffers: "we apply
`lem:s3-clean-columns` with `h = N` and `m = 2Q` to each `B_i`, and then `thm:s3-extraction` with `p = K` ...
Indeed, we have `h = N ≥ w ≥ K² ≥ 4`, and `W(K)` and `ℓ_B` are exactly the width and the minimum number of
clusters that `lem:s3-clean-columns` requires for these values of `h` and `m`. Moreover,
`thm:s3-extraction` applies since `w ≥ K² ≥ K ≥ 2`."

Formalization: `N ≥ w_K ≥ K² ≥ 4`; `W(K) = (h-1)² + 1` and `ℓ_B = m(b+1) - 1` with `h = N`, `m = 2Q`,
`b = (h-1)⁴` (the width `P` and the bound `ℓ + 1 ≥ m(b+1) - 1` of `lem:s3-clean-columns`); `K² ≥ K ≥ 2`. -/
def lem_anchored_grid.step_buffer_params : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    assemblyW K ≤ anchorN K ∧ K ^ 2 ≤ assemblyW K ∧ 4 ≤ K ^ 2 ∧
    anchorW K = (anchorN K - 1) ^ 2 + 1 ∧
    anchorLB K = 2 * anchorQ K * ((anchorN K - 1) ^ 4 + 1) - 1 ∧ K ≤ K ^ 2

/-- Proof of `lem:anchored-grid` (lines 9609-9614), the buffers: "To prepare the buffers, we apply
`lem:s3-clean-columns` with `h = N` and `m = 2Q` to each `B_i`, and then `thm:s3-extraction` with `p = K` to
the resulting path of well-linked sets. ... We obtain an ordered set of size `w` in each of the two original
outer interfaces of `B_i`. Inside the block, these two sets have increasing linkage through rank `K`, and the
first is well-linked to the second. Let the buffer `R_i` be the union of the whole block `B_i`, with these
sets as its interfaces."

Formalization: for every path of well-linked sets of width `W(K)` with clusters `S_α, …, S_β` and at least
`ℓ_B` clusters (a buffer block), there are ordered sets of size `w_K` in `A(S_α)` and `B(S_β)` with
increasing linkage through rank `K` in its union `D_{α,β}`, the first well-linked to the second there
(`HasBufferSets`). -/
def lem_anchored_grid.step_buffers : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (α β : ℕ),
    IsWLPath D P (anchorW K) α β → anchorLB K ≤ β + 1 - α → HasBufferSets P α β (assemblyW K) K

/-- Proof of `lem:anchored-grid` (lines 9616-9618), the parameters of the active blocks: "we first restrict
each `A_i` to width `(w-1)²+1`, which we can do since `N ≥ w`. We then apply `lem:s3-column` with `h = w ≥ 4`
to the restricted block, which has `ℓ_A = (w-1)⁴` clusters".

Formalization: `(w_K - 1)² + 1 ≤ W(K)`, `w_K ≥ 4`, and `ℓ_A = (h-1)⁴` for `h = w_K` (the number `b` of
`lem:s3-column`). -/
def lem_anchored_grid.step_active_params : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    (assemblyW K - 1) ^ 2 + 1 ≤ anchorW K ∧ 4 ≤ assemblyW K ∧ anchorLA K = (assemblyW K - 1) ^ 4

/-- Proof of `lem:anchored-grid` (lines 9616-9620), the active blocks: "We then apply `lem:s3-column` with
`h = w ≥ 4` to the restricted block ... and to a set of reference paths of this block chosen as in
`def:s3-temporal`. This lemma selects `w` of these references and provides a path `Z` that is a clean column
for the selected references. Let `C_i` be the union of the whole block `A_i` before this restriction, with
the starts and the ends of the selected references as its interfaces. By `lem:consecutive,obs:linked`, the
set of these starts is well-linked to the set of these ends in `C_i`." With line 9624: "the selected
references form an `A(C_i)`-`B(C_i)`-linkage of order `w`, and `C_i` contains a clean column for them."

Formalization: for every path of well-linked sets of width `W(K)` with clusters `S_α, …, S_β` and at least
`ℓ_A` clusters (an active block), there are sets `A' ⊆ A(S_α)` and `B' ⊆ B(S_β)` of size `w_K`, an
`A'`-`B'`-linkage of order `w_K` in `D_{α,β}` with a clean column `T` in `D_{α,β}` (`IsCleanColumn`), and
`A'` is well-linked to `B'` in `D_{α,β}`. -/
def lem_anchored_grid.step_actives : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (α β : ℕ),
    IsWLPath D P (anchorW K) α β → anchorLA K ≤ β + 1 - α →
    ∃ (As Bs : Finset V) (Lk : Finset (List V)) (T : List V),
      As ⊆ P.A α ∧ Bs ⊆ P.B β ∧ As.card = assemblyW K ∧ Bs.card = assemblyW K ∧
      IsXYLinkage (P.part α β) As Bs Lk ∧ Lk.card = assemblyW K ∧ IsCleanColumn (P.part α β) Lk T ∧
      WellLinkedTo (P.part α β) As Bs

/-- Proof of `lem:anchored-grid` (lines 9622-9626): "Finally, by `obs:s3-blocks`, we can join the selected
interfaces of any two consecutive blocks through the reserved joint between them. By the same observation,
the block unions `R_0, C_1, R_1, …, C_q, R_q` with these interfaces and the resulting joint linkages form a
path of well-linked sets of width `w` whose union is a subgraph of `D(𝓢,𝓟)` ... In each active cluster `C_i`
of this path, the selected references form an `A(C_i)`-`B(C_i)`-linkage of order `w`, and `C_i` contains a
clean column for them. Moreover, every buffer `R_i` has increasing linkage through rank `K`, and so, by
`lem:s3-assembly`, the union of this path contains an acyclic grid of size `K` rooted in this path. Hence,
`D(𝓢,𝓟)` contains an acyclic grid of size `K` rooted in `(𝓢,𝓟)`, since `A(R_0)` and `B(R_q)` lie in the
outer interfaces of `(𝓢,𝓟)`."

Formalization: for a path of width `W(K)` with clusters `S_0, …, S_ℓ`, `ℓ + 1 ≥ C(K)`, cut into the blocks
of `step_partition`: if every buffer block has buffer sets (`HasBufferSets`, as in `step_buffers`) and every
active block has sets, a linkage and a clean column as in `step_actives`, then the path contains an acyclic
grid of size `K` rooted in it. -/
def lem_anchored_grid.step_join_and_assemble : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (ℓ : ℕ),
    IsWLPath D P (anchorW K) 0 ℓ → anchorC K ≤ ℓ + 1 →
    (∀ ν ∈ Finset.Icc 1 (2 * assemblyQ K + 1), ν % 2 = 1 →
      HasBufferSets P (agStart (anchorLA K) (anchorLB K) ν)
        (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν) (assemblyW K) K) →
    (∀ ν ∈ Finset.Icc 1 (2 * assemblyQ K + 1), ν % 2 = 0 →
      ∃ (As Bs : Finset V) (Lk : Finset (List V)) (T : List V),
        As ⊆ P.A (agStart (anchorLA K) (anchorLB K) ν) ∧
        Bs ⊆ P.B (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν) ∧
        As.card = assemblyW K ∧ Bs.card = assemblyW K ∧
        IsXYLinkage (P.part (agStart (anchorLA K) (anchorLB K) ν)
          (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν)) As Bs Lk ∧
        Lk.card = assemblyW K ∧
        IsCleanColumn (P.part (agStart (anchorLA K) (anchorLB K) ν)
          (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν)) Lk T ∧
        WellLinkedTo (P.part (agStart (anchorLA K) (anchorLB K) ν)
          (agEnd (anchorLA K) (anchorLB K) (assemblyQ K) ℓ ν)) As Bs) →
    HasRootedGrid P 0 ℓ K

/-- `fig:s3-scales` (lines 9500-9607), caption: "Hence, `C(K) = (q+1)ℓ_B + qℓ_A + 2q` clusters suffice ... In
`B_1`, `lem:s3-clean-columns` with `h = N` and `m = 2Q` uses `2Q` blocks of `(N-1)⁴` clusters with `2Q-1`
joints between them, so that `ℓ_B = 2Q((N-1)⁴+1) - 1`." (The other sentences restate the proof:
`step_partition`, `step_buffers`, `step_actives`, `step_join_and_assemble`.)

Formalization: for every integer `K ≥ 2`, `2Q · (N-1)⁴ + (2Q - 1) = ℓ_B`, and for a buffer block with exactly
`ℓ_B` clusters (`ℓ + 1 = ℓ_B`), the last of the `2Q` blocks of `lem:s3-clean-columns` (`cleanAlpha`,
`cleanBeta`) has exactly `(N-1)⁴` clusters. -/
def fig_s3_scales : Prop :=
  ∀ K : ℕ, 2 ≤ K →
    2 * anchorQ K * (anchorN K - 1) ^ 4 + (2 * anchorQ K - 1) = anchorLB K ∧
    cleanBeta ((anchorN K - 1) ^ 4) (2 * anchorQ K) (anchorLB K - 1) (2 * anchorQ K) + 1 -
        cleanAlpha ((anchorN K - 1) ^ 4) (2 * anchorQ K) = (anchorN K - 1) ^ 4

/-! ## `sec:s3-closing`: closing the grid (`lem:close-grid`) -/

/-- `lem:close-grid` (lines 9774-9779): "Let `k ≥ 2` be an integer, let `q = 4k²`, and let `K ≥ 2q + k² + k`
be an integer. Let `U_1, …, U_K` and `Z_1, …, Z_K` be the rows and the columns of an acyclic grid of size `K`
(see `def:s3-grid`) in a digraph `F`, and let `Δ₀` be the union of this grid. Let `𝓡` be a linkage of order
`q` in `F` from `{en(U_x) | K-q < x ≤ K}` to `{st(U_x) | x ∈ [q]}` whose paths have no inner vertex in `Δ₀`.
Then the union of `Δ₀` and of the paths of `𝓡` contains the cylindrical grid `G_k` as a butterfly minor."

Formalization: the hypotheses on `F`, the grid and `𝓡` are `IsCloseGridInput`; the union is `retUnion`
(subgraph union); `G_k = cylGrid k`; butterfly minors as in `def:butterfly` (`IsButterflyMinor`). -/
def lem_close_grid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)),
    IsCloseGridInput F K (4 * k ^ 2) U Z R → IsButterflyMinor (cylGrid k) (retUnion K U Z R)

/-- Proof of `lem:close-grid` (line 9797, tacit): "with the same pairing as `𝓡`" presupposes that `𝓡` pairs
the last `q` rows with the first `q` rows bijectively.

Formalization: under the hypotheses of the lemma, there is a bijection `π` from the indices of the last `q`
rows onto `[q]` such that `𝓡` has a path from `en(U_{x'})` to `st(U_{π x'})` for every such `x'`
(`IsRetPairing`). -/
def lem_close_grid.step_pairing : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)),
    IsCloseGridInput F K (4 * k ^ 2) U Z R →
    ∃ π : ℕ → ℕ, Set.BijOn π (retRows K (4 * k ^ 2) : Set ℕ) (Finset.Icc 1 (4 * k ^ 2) : Set ℕ) ∧
      IsRetPairing K (4 * k ^ 2) U R π

/-- Proof of `lem:close-grid` (lines 9784-9788): "Now we consider an arc `uv` of the common path of a row and
a column. Since the rows are pairwise disjoint, and so are the columns, this row and this column are the only
rows and columns that contain `u` or `v`. Both of them use `uv` as the arc leaving `u` and as the arc entering
`v`. Moreover, `u` is not a row end and `v` is not a row start, so the paths of `𝓡` add no arc leaving `u` or
entering `v`. Thus, we can butterfly contract `uv`."

Formalization: for rows, columns and a return linkage as in the lemma (`IsCloseGridInput` in some digraph
`F`; the statement applies at every stage of the repeated contractions of line 9789 at which the current
rows, columns and return paths again satisfy these hypotheses; that the contractions preserve them is part
of `lem_close_grid.step_contract_common`), and an arc `uv` of the common path `U_x ∩ Z_y` of a row and a column (`x, y ∈ [K]`), `uv` is the only arc of the
union `retUnion K U Z R` leaving `u` and the only arc of it entering `v`; in particular it can be butterfly
contracted (`IsContractibleArc`). (The argument does not use the deletion of the column parts of line 9783.)
-/
def lem_close_grid.step_arc_contractible : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)),
    IsCloseGridInput F K (4 * k ^ 2) U Z R →
    ∀ x ∈ Finset.Icc 1 K, ∀ y ∈ Finset.Icc 1 K, ∀ u v : V,
      (u, v) ∈ ((listGraph (U x)).inter (listGraph (Z y))).arcs →
      IsContractibleArc (retUnion K U Z R) u v ∧
      (∀ e ∈ (retUnion K U Z R).arcs, e.1 = u → e = (u, v)) ∧
      (∀ e ∈ (retUnion K U Z R).arcs, e.2 = v → e = (u, v))

/-- Proof of `lem:close-grid` (lines 9782-9789): "We first normalize the grid and the return linkage, working
in the union of `Δ₀` and of the paths of `𝓡`. We delete from each column the parts before its first and
after its last meeting with a row. Now we consider an arc `uv` of the common path of a row and a column.
Since the rows are pairwise disjoint, and so are the columns, this row and this column are the only rows
and columns that contain `u` or `v`. Both of them use `uv` as the arc leaving `u` and as the arc entering
`v`. Moreover, `u` is not a row end and `v` is not a row start, so the paths of `𝓡` add no arc leaving `u`
or entering `v`. Thus, we can butterfly contract `uv`. By repeating this, we contract every common path of
a row and a column to a single vertex, which we call the crossing of this row and this column."

Formalization: the union (with the hypotheses of the lemma and a pairing `π`) has as a butterfly minor the
union `retUnion K U' Z' R'` of new rows, columns and return paths that again satisfy the hypotheses (in this
union), with the same pairing `π`, in which every row meets every column in a single vertex and every
column starts on the first row and ends on the last row (`IsCrossingForm`). -/
def lem_close_grid.step_contract_common : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (U Z : ℕ → List V) (R : Finset (List V)) (π : ℕ → ℕ),
    IsCloseGridInput F K (4 * k ^ 2) U Z R → IsRetPairing K (4 * k ^ 2) U R π →
    ∃ (U' Z' : ℕ → List V) (R' : Finset (List V)),
      IsCloseGridInput (retUnion K U' Z' R') K (4 * k ^ 2) U' Z' R' ∧ IsCrossingForm K U' Z' ∧
      IsRetPairing K (4 * k ^ 2) U' R' π ∧ IsButterflyMinor (retUnion K U' Z' R') (retUnion K U Z R)

/-- Proof of `lem:close-grid` (lines 9790-9792): "Next, we contract the part of each row before its first
crossing into its first crossing, using arcs whose tails have out-degree one, and the part after its last
crossing into its last crossing, using arcs whose heads have in-degree one. Indeed, by (W1) of
`def:s3-grid`, every common vertex of a row and a column lies in their common path, which is now their
crossing, and so no column meets a row before its first crossing or after its last crossing. These
contractions move the endpoints of the paths of `𝓡` to the first and last crossings of the rows."

Formalization: from the state of `step_contract_common` (`IsCrossingForm`), a butterfly minor of the same
kind in which, moreover, every row starts on the first column and ends on the last column
(`IsRowCrossingForm`), with the same pairing. -/
def lem_close_grid.step_contract_row_ends : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (V : Type) [DecidableEq V] (U Z : ℕ → List V) (R : Finset (List V)) (π : ℕ → ℕ),
    IsCloseGridInput (retUnion K U Z R) K (4 * k ^ 2) U Z R → IsCrossingForm K U Z →
    IsRetPairing K (4 * k ^ 2) U R π →
    ∃ (U' Z' : ℕ → List V) (R' : Finset (List V)),
      IsCloseGridInput (retUnion K U' Z' R') K (4 * k ^ 2) U' Z' R' ∧ IsRowCrossingForm K U' Z' ∧
      IsRetPairing K (4 * k ^ 2) U' R' π ∧ IsButterflyMinor (retUnion K U' Z' R') (retUnion K U Z R)

/-- Proof of `lem:close-grid` (lines 9793-9798): "Finally, we suppress the inner vertices of the remaining
segments of rows, columns, and paths of `𝓡`, which have in-degree and out-degree one. Suppressing such a
vertex means butterfly contracting the arc that enters it. The resulting digraph is the ordinary grid with
the vertices `v_{r,h}` for `1 ≤ r,h ≤ K`, the horizontal arcs `v_{r,h} v_{r,h+1}`, and the vertical arcs
`v_{r,h} v_{r+1,h}`, together with return arcs. The return arcs join the ends of the last `q` rows, at column
`K`, to the starts of the first `q` rows, at column `1`, with the same pairing as `𝓡`."

Formalization: from the state of `step_contract_row_ends`, a finite sequence of butterfly contractions of
the whole union (`ButterflyContracts`, no deletion: the suppressions) yields a digraph `G` that is isomorphic
to the ordinary grid with return arcs of pairing `π` (`ordGrid K q π`; "the resulting digraph is", up to
the names of the vertices, the ordinary grid, `v_{r,h}` being the crossing of `U_r` and `Z_h`). The
relative clause "which have in-degree and out-degree one" is the reason why each suppression is a
butterfly contraction; `ButterflyContracts` checks the degree condition of every contracted arc in the
digraph at hand. -/
def lem_close_grid.step_suppress : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (V : Type) [DecidableEq V] (U Z : ℕ → List V) (R : Finset (List V)) (π : ℕ → ℕ),
    IsCloseGridInput (retUnion K U Z R) K (4 * k ^ 2) U Z R → IsRowCrossingForm K U Z →
    IsRetPairing K (4 * k ^ 2) U R π →
    ∃ G : Digraph V, ButterflyContracts (retUnion K U Z R) G ∧ IsIso G (ordGrid K (4 * k ^ 2) π)

/-- Proof of `lem:close-grid` (lines 9803-9805): "this sequence consists of `q = 4k² > (2k-1)²` distinct
terms" and "`x_{2k} ≤ q < K - q`" (the inequality `q < K - q` follows from the hypothesis `K ≥ 2q + k² + k`
of line 9775; compare `c_k = q + k² + k ≤ K - q`, line 9816). The subtraction `K - 4k²` is exact under this
hypothesis. -/
def lem_close_grid.step_es_count : Prop :=
  ∀ k : ℕ, 1 ≤ k → (2 * k - 1) ^ 2 < 4 * k ^ 2 ∧
    ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K → 4 * k ^ 2 < K - 4 * k ^ 2

/-- Proof of `lem:close-grid` (lines 9801-9808): "We now choose `2k` return arcs whose ends are in monotone
order. We list the return arcs in the increasing order of the indices of the rows that they leave, and we
apply `lem:erdos-szekeres` to the resulting sequence of the indices of the rows that they enter. Since `𝓡`
is a linkage, this sequence consists of `q = 4k² > (2k-1)²` distinct terms, and we obtain indices
`x_1 < ⋯ < x_{2k} ≤ q < K - q < x'_1 < ⋯ < x'_{2k}` and return arcs `R_s` from `v_{x'_s,K}` either to
`v_{x_s,1}` for every `s`, or to `v_{x_{2k+1-s},1}` for every `s`."

Formalization: for every bijection `π` from the last `q` row indices onto `[q]` (the pairing of the return
arcs), there are `x, x'` and a case (`incr`) with `IsMonotoneReturns K q k π x x' incr`. -/
def lem_close_grid.step_monotone_returns : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K → ∀ π : ℕ → ℕ,
    Set.BijOn π (retRows K (4 * k ^ 2) : Set ℕ) (Finset.Icc 1 (4 * k ^ 2) : Set ℕ) →
    ∃ (x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr

/-- Proof of `lem:close-grid` (lines 9811-9812): "We call a walk in this grid a staircase if it follows rows
rightward and switches to rows with successively larger indices by vertical segments, its jumps, at
increasing columns. Note that a staircase is a path, since both coordinates are non-decreasing along it and
every arc increases one of them."

Formalization: the staircase `stair K r c rows jumps` that starts at `v_{r,c}` and has strictly increasing
rows `r < rows_1 < ⋯` in `[1,K]` and strictly increasing jump columns `c ≤ j_1 < ⋯` in `[1,K]` (as many as
later rows) is a path of the ordinary grid with return arcs (for any `q`, `π`). The justification ("since
both coordinates are non-decreasing along it and every arc increases one of them") is the separate claim
`lem_close_grid.step_staircase_monotone`. -/
def lem_close_grid.step_staircase_is_path : Prop :=
  ∀ (K q : ℕ) (π : ℕ → ℕ) (r c : ℕ) (rows jumps : List ℕ), 1 ≤ r → r ≤ K → 1 ≤ c → c ≤ K →
    List.Pairwise (· < ·) (r :: rows) → (∀ t ∈ rows, t ≤ K) → List.Pairwise (· < ·) jumps →
    (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) → rows.length = jumps.length →
    IsPath (ordGrid K q π) (stair K r c rows jumps)

/-- Proof of `lem:close-grid` (line 9812), the justification in "Note that a staircase is a path, since both
coordinates are non-decreasing along it and every arc increases one of them."

Formalization: for a staircase `stair K r c rows jumps` as in `lem_close_grid.step_staircase_is_path`, both
coordinates are non-decreasing along it (every vertex is coordinatewise at most every later vertex), and
every arc of it (two consecutive vertices) increases the row or the column. -/
def lem_close_grid.step_staircase_monotone : Prop :=
  ∀ (K r c : ℕ) (rows jumps : List ℕ), 1 ≤ r → r ≤ K → 1 ≤ c → c ≤ K →
    List.Pairwise (· < ·) (r :: rows) → (∀ t ∈ rows, t ≤ K) → List.Pairwise (· < ·) jumps →
    (∀ j ∈ jumps, c ≤ j ∧ j ≤ K) → rows.length = jumps.length →
    (stair K r c rows jumps).Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
    ∀ e ∈ listArcs (stair K r c rows jumps), e.1.1 < e.2.1 ∨ e.1.2 < e.2.2

/-- Proof of `lem:close-grid` (lines 9813-9817): "Let `c_i = q + i(k+1)` for `0 ≤ i ≤ k`, and let
`y_i = 2k+1+i(k+1)` for `0 ≤ i < k`. All rows and columns that we use below exist, since
`c_k = q + k² + k ≤ K - q`, `y_{k-1} + k = k² + 3k ≤ K`." -/
def lem_close_grid.step_params : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
    cgC (4 * k ^ 2) k k = 4 * k ^ 2 + k ^ 2 + k ∧ cgC (4 * k ^ 2) k k + 4 * k ^ 2 ≤ K ∧
    cgY k (k - 1) + k = k ^ 2 + 3 * k ∧ k ^ 2 + 3 * k ≤ K

/-- Proof of `lem:close-grid` (lines 9818-9826), well-definedness of the staircases: "For `s > k`, let `Q_s`
be the staircase that starts at `v_{x_s,1}`, jumps to row `x'_s` at column `2k+1-s`, and ends at
`v_{x'_s,K}`. For `s ≤ k`, let `Q_s` be the staircase that again runs from column `1` to column `K`, follows
the successive rows `x_s, c_0+s, c_1+s, …, c_{k-1}+s, x'_s`, and jumps at the columns
`2k+1-s, y_0+k+1-s, …, y_{k-1}+k+1-s`."

Formalization: for every `s ∈ [2k]`, these rows increase strictly and lie in `[1,K]`, and these jump columns
increase strictly and lie in `[1,K]`, as many as the later rows, so that `Q_s = cgQ … s` is a staircase. -/
def lem_close_grid.step_staircases : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s ∈ Finset.Icc 1 (2 * k),
      1 ≤ x s ∧ List.Pairwise (· < ·) (x s :: stairRows (4 * k ^ 2) k x' s) ∧
      (∀ t ∈ stairRows (4 * k ^ 2) k x' s, t ≤ K) ∧ List.Pairwise (· < ·) (stairJumps k s) ∧
      (∀ j ∈ stairJumps k s, 1 ≤ j ∧ j ≤ K) ∧
      (stairRows (4 * k ^ 2) k x' s).length = (stairJumps k s).length

/-- Proof of `lem:close-grid` (line 9830): "The horizontal pieces of distinct staircases use distinct rows,
and all jump columns are distinct."

Formalization: the rows `x_s, stairRows …` of `Q_s` (the rows of its horizontal pieces) and those of `Q_t`
are disjoint for `s ≠ t` in `[2k]`, and so are their jump columns `stairJumps k s`, `stairJumps k t`; the
jump columns of each `Q_s` are distinct. -/
def lem_close_grid.step_rows_distinct : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    (∀ s ∈ Finset.Icc 1 (2 * k), (stairJumps k s).Nodup) ∧
    ∀ s ∈ Finset.Icc 1 (2 * k), ∀ t ∈ Finset.Icc 1 (2 * k), s ≠ t →
      Disjoint (x s :: stairRows (4 * k ^ 2) k x' s).toFinset
        (x t :: stairRows (4 * k ^ 2) k x' t).toFinset ∧
      Disjoint (stairJumps k s).toFinset (stairJumps k t).toFinset

/-- Proof of `lem:close-grid` (lines 9827 and 9831): "The jumps at the columns `1, …, 2k` form the first
phase, and for `0 ≤ i < k`, those at the columns `y_i+1, …, y_i+k` form a later phase." and "In each phase,
the jumps occur from left to right in decreasing order of `s`, and both their source and their destination
rows increase in `s`."

Formalization: the `m`-th jump of `Q_s` (`m` from `0`) is at the column `(stairJumps k s)[m]`, from the row
`(x_s :: stairRows …)[m]` (its source) to the row `(x_s :: stairRows …)[m+1]` (its destination) (`getD`
with default `0`; the indices used are in range). The first jump of every `Q_s` (`s ∈ [2k]`) lies in the
first phase, and the jump `i+1` of `Q_s` (`s ≤ k`, `i < k`) lies in the later phase `i`. Within each phase,
for `s < t`, the jump of `Q_t` is to the left of that of `Q_s`, and the source and destination rows of the
jump of `Q_s` are smaller than those of `Q_t`. -/
def lem_close_grid.step_phase_order : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    (∀ s ∈ Finset.Icc 1 (2 * k),
      1 ≤ (stairJumps k s).getD 0 0 ∧ (stairJumps k s).getD 0 0 ≤ 2 * k) ∧
    (∀ s ∈ Finset.Icc 1 k, ∀ i < k,
      cgY k i + 1 ≤ (stairJumps k s).getD (i + 1) 0 ∧ (stairJumps k s).getD (i + 1) 0 ≤ cgY k i + k) ∧
    (∀ s ∈ Finset.Icc 1 (2 * k), ∀ t ∈ Finset.Icc 1 (2 * k), s < t →
      (stairJumps k t).getD 0 0 < (stairJumps k s).getD 0 0 ∧
      (x s :: stairRows (4 * k ^ 2) k x' s).getD 0 0 < (x t :: stairRows (4 * k ^ 2) k x' t).getD 0 0 ∧
      (x s :: stairRows (4 * k ^ 2) k x' s).getD 1 0 < (x t :: stairRows (4 * k ^ 2) k x' t).getD 1 0) ∧
    ∀ s ∈ Finset.Icc 1 k, ∀ t ∈ Finset.Icc 1 k, s < t → ∀ i < k,
      (stairJumps k t).getD (i + 1) 0 < (stairJumps k s).getD (i + 1) 0 ∧
      (x s :: stairRows (4 * k ^ 2) k x' s).getD (i + 1) 0 <
        (x t :: stairRows (4 * k ^ 2) k x' t).getD (i + 1) 0 ∧
      (x s :: stairRows (4 * k ^ 2) k x' s).getD (i + 2) 0 <
        (x t :: stairRows (4 * k ^ 2) k x' t).getD (i + 2) 0

/-- Proof of `lem:close-grid` (line 9832): "When `Q_t` jumps, each `Q_s` with `s < t` is still on a row
of smaller index than the source of this jump, and each `Q_s` with `s > t` is already on a row of larger
index than its destination."

Formalization: for the `m`-th jump of `Q_t` (at the column `(stairJumps k t)[m]`, with source and destination
rows as in `lem_close_grid.step_phase_order`) and a staircase `Q_s` of the same phase (`m = 0`: all `s, t`
in `[2k]`; a later phase, `1 ≤ m ≤ k`: `s, t ≤ k`; the staircases with `s > k` in the later phases are
treated in `lem_close_grid.step_later_phases`), every vertex of `Q_s` in that column lies on a row smaller
than the source if `s < t`, and on a row larger than the destination if `s > t`. -/
def lem_close_grid.step_jump_position : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ t ∈ Finset.Icc 1 (2 * k), ∀ m, (m = 0 ∨ (1 ≤ m ∧ m ≤ k ∧ t ≤ k)) →
    ∀ s ∈ Finset.Icc 1 (2 * k), (m = 0 ∨ s ≤ k) →
    ∀ v ∈ cgQ K (4 * k ^ 2) k x x' s, v.2 = (stairJumps k t).getD m 0 →
      (s < t → v.1 < (x t :: stairRows (4 * k ^ 2) k x' t).getD m 0) ∧
      (t < s → (x t :: stairRows (4 * k ^ 2) k x' t).getD (m + 1) 0 < v.1)

/-- Proof of `lem:close-grid` (line 9833): "In the later phases, the staircases `Q_s` with `s > k` do not jump
and lie on their terminal rows, below every destination of these phases."

Formalization: for `k < s ≤ 2k`, all jumps of `Q_s` are at columns `≤ 2k` (first phase) and its only later
row is `x'_s`; every vertex of `Q_s` at a column `≥ y_0 + 1` (where the later phases start) lies on the row
`x'_s`; and `x'_s` is larger than every destination row `(x_t :: stairRows …)[i+2]` of the later phase `i`
(`t ≤ k`, `i < k`). -/
def lem_close_grid.step_later_phases : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s, k < s → s ≤ 2 * k →
      (∀ j ∈ stairJumps k s, j ≤ 2 * k) ∧ stairRows (4 * k ^ 2) k x' s = [x' s] ∧
      (∀ v ∈ cgQ K (4 * k ^ 2) k x x' s, cgY k 0 + 1 ≤ v.2 → v.1 = x' s) ∧
      ∀ t ∈ Finset.Icc 1 k, ∀ i < k, (x t :: stairRows (4 * k ^ 2) k x' t).getD (i + 2) 0 < x' s

/-- Proof of `lem:close-grid` (line 9834), first half: "Thus, no vertical piece of a staircase meets a
horizontal piece of another one". "Thus" refers to the four preceding sentences (lines 9830-9833), the claims
`lem_close_grid.step_rows_distinct`, `step_phase_order`, `step_jump_position` and `step_later_phases`.

Formalization: the staircase `Q_s = stair K x_s 1 rows jumps` (with `rows = stairRows …`, the rows after the
first, and `jumps = stairJumps k s`, see `cgQ`) is, by the definition `stair`, the succession of its
horizontal pieces (`hPiece`) and its vertical pieces (`vPiece`, the jumps). Its `m`-th vertical piece
(`m < |jumps|`, `m` from `0`) is `vPiece jumps[m] (x_s :: rows)[m] (x_s :: rows)[m+1]`: the column
`jumps[m]` below the row `(x_s :: rows)[m]` (the source) down to the row `(x_s :: rows)[m+1]` (the
destination). Its `m`-th horizontal piece (`m ≤ |jumps|`) is `hPiece (x_s :: rows)[m] a b`: the row
`(x_s :: rows)[m]` from the column `a` (`1` for `m = 0`, otherwise `jumps[m-1] + 1`) to the column `b`
(`jumps[m]`, or `K` for the last piece `m = |jumps|`). The claim: for distinct `s, t ∈ [2k]`, no vertex of a
vertical piece of `Q_s` lies on a horizontal piece of `Q_t`. Indices are read with `getD` (default `0`);
the indices used are in range. The corner vertex where a jump arrives on its destination row belongs to
the vertical piece in `stair` (the next horizontal piece starts one column to the right); this split of
the staircase into pieces is the one of the definition and does not change the set of vertices covered by
the pieces of `Q_s` (all of `Q_s`). The corner vertex where a jump departs from its source row,
`((x_s :: rows)[m], jumps[m])`, is not in the `m`-th vertical piece: it is the last vertex of the `m`-th
horizontal piece of `Q_s`. The paper's jumps are "vertical segments" (line 9811), which may be read as
containing both corners; under that reading the sentence also says that the departure corner lies on no
horizontal piece of `Q_t`. That part is covered by the first sentence of line 9830,
`lem_close_grid.step_rows_distinct`: the departure corner lies on the row `(x_s :: rows)[m]` of a
horizontal piece of `Q_s`, and no horizontal piece of `Q_t` uses that row. -/
def lem_close_grid.step_vertical_horizontal : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s ∈ Finset.Icc 1 (2 * k), ∀ t ∈ Finset.Icc 1 (2 * k), s ≠ t →
    ∀ m < (stairJumps k s).length, ∀ m' ≤ (stairJumps k t).length,
      ∀ v ∈ vPiece ((stairJumps k s).getD m 0) ((x s :: stairRows (4 * k ^ 2) k x' s).getD m 0)
          ((x s :: stairRows (4 * k ^ 2) k x' s).getD (m + 1) 0),
        v ∉ hPiece ((x t :: stairRows (4 * k ^ 2) k x' t).getD m' 0)
          (if m' = 0 then 1 else (stairJumps k t).getD (m' - 1) 0 + 1)
          (if m' = (stairJumps k t).length then K else (stairJumps k t).getD m' 0)

/-- Proof of `lem:close-grid` (lines 9830-9834): "The horizontal pieces of distinct staircases use distinct
rows, and all jump columns are distinct. In each phase, the jumps occur from left to right in decreasing
order of `s`, and both their source and their destination rows increase in `s`. When `Q_t` jumps, each `Q_s`
with `s < t` is still on a row of smaller index than the source of this jump, and each `Q_s` with `s > t` is
already on a row of larger index than its destination. In the later phases, the staircases `Q_s` with
`s > k` do not jump and lie on their terminal rows, below every destination of these phases. Thus, no
vertical piece of a staircase meets a horizontal piece of another one, and so the staircases `Q_s` are
pairwise disjoint." The first four sentences are the claims `lem_close_grid.step_rows_distinct`,
`step_phase_order`, `step_jump_position` and `step_later_phases`; the intermediate conclusion ("no vertical
piece of a staircase meets a horizontal piece of another one") is the claim
`lem_close_grid.step_vertical_horizontal`; this claim is the final conclusion ("and so the staircases `Q_s`
are pairwise disjoint"), which follows from the intermediate one and the first sentence (distinct rows for
the horizontal pieces, distinct columns for the vertical pieces). -/
def lem_close_grid.step_staircases_disjoint : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s ∈ Finset.Icc 1 (2 * k), ∀ t ∈ Finset.Icc 1 (2 * k), s ≠ t →
      Disjoint (cgQ K (4 * k ^ 2) k x x' s).toFinset (cgQ K (4 * k ^ 2) k x x' t).toFinset

/-- Proof of `lem:close-grid` (line 9842): "The odd paths use distinct columns and the row ranges
`[c_i+1, c_i+k]`, which contain none of the rows `c_1, …, c_k` of the even paths."

Formalization: the columns `y_i` (`i < k`) are distinct; every vertex of `P_{2i+1}` lies on the column `y_i`
and in the row range `[c_i+1, c_i+k]`; every vertex of `P_{2i+2}` lies on the row `c_{i+1}`; and no row
`c_{i'}` with `i' ∈ [k]` lies in a range `[c_i+1, c_i+k]` with `i < k`. -/
def lem_close_grid.step_P_rows : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ i < k, ∀ i' < k, i ≠ i' → cgY k i ≠ cgY k i') ∧
    (∀ i < k, ∀ v ∈ cgP (4 * k ^ 2) k (2 * i + 1),
      v.2 = cgY k i ∧ cgC (4 * k ^ 2) k i + 1 ≤ v.1 ∧ v.1 ≤ cgC (4 * k ^ 2) k i + k) ∧
    (∀ i < k, ∀ v ∈ cgP (4 * k ^ 2) k (2 * i + 2), v.1 = cgC (4 * k ^ 2) k (i + 1)) ∧
    ∀ i < k, ∀ i' ∈ Finset.Icc 1 k,
      ¬ (cgC (4 * k ^ 2) k i + 1 ≤ cgC (4 * k ^ 2) k i' ∧ cgC (4 * k ^ 2) k i' ≤ cgC (4 * k ^ 2) k i + k)

/-- Proof of `lem:close-grid` (lines 9836-9843): "Next, we define `2k` paths that cross the staircases in
alternating orders. For `0 ≤ i < k`, let `P_{2i+1} = Z_{y_i}[v_{c_i+1,y_i}, v_{c_i+k,y_i}]`,
`P_{2i+2} = U_{c_{i+1}}[v_{c_{i+1},y_i+1}, v_{c_{i+1},y_i+k}]`. The odd paths use distinct columns and the row
ranges `[c_i+1, c_i+k]`, which contain none of the rows `c_1, …, c_k` of the even paths. Hence, the paths
`P_j` are pairwise disjoint."

Formalization: every `P_j = cgP q k j` (`j ∈ [2k]`) is a path of the ordinary grid, and they are pairwise
disjoint. (The sentence before "Hence" is the claim `lem_close_grid.step_P_rows`.) -/
def lem_close_grid.step_P_disjoint : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K → ∀ π : ℕ → ℕ,
    (∀ j ∈ Finset.Icc 1 (2 * k), IsPath (ordGrid K (4 * k ^ 2) π) (cgP (4 * k ^ 2) k j)) ∧
    ∀ j ∈ Finset.Icc 1 (2 * k), ∀ j' ∈ Finset.Icc 1 (2 * k), j ≠ j' →
      Disjoint (cgP (4 * k ^ 2) k j).toFinset (cgP (4 * k ^ 2) k j').toFinset

/-- Proof of `lem:close-grid` (lines 9844-9848): "For `s ≤ k`, by considering the row of `Q_s` at the column
`y_i` and its unique jump across the row `c_{i+1}`, we obtain `V(P_{2i+1}) ∩ V(Q_s) = {v_{c_i+s,y_i}}`,
`V(P_{2i+2}) ∩ V(Q_s) = {v_{c_{i+1},y_i+k+1-s}}`." (The common vertex is `cgV q k s j`.) -/
def lem_close_grid.step_P_meets : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k),
      (cgP (4 * k ^ 2) k j).toFinset ∩ (cgQ K (4 * k ^ 2) k x x' s).toFinset =
        {cgV (4 * k ^ 2) k s j}

/-- Proof of `lem:close-grid` (line 9849): "For `s > k`, the terminal row of `Q_s` is below every odd path,
and `Q_s` crosses the row of each even path at column `2k+1-s ≤ k < y_i+1`."

Formalization: for `k < s ≤ 2k`, every vertex of an odd path `P_{2i+1}` lies on a row smaller than `x'_s`
(the terminal row of `Q_s`); every vertex of `Q_s` on the row `c_{i+1}` of the even path `P_{2i+2}` lies on
the column `2k+1-s`; and `2k+1-s ≤ k < y_i + 1` for `i < k`. -/
def lem_close_grid.step_high_staircases : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s, k < s → s ≤ 2 * k →
      (∀ i < k, ∀ v ∈ cgP (4 * k ^ 2) k (2 * i + 1), v.1 < x' s) ∧
      (∀ i < k, ∀ v ∈ cgQ K (4 * k ^ 2) k x x' s, v.1 = cgC (4 * k ^ 2) k (i + 1) → v.2 = 2 * k + 1 - s) ∧
      2 * k + 1 - s ≤ k ∧ ∀ i < k, k < cgY k i + 1

/-- Proof of `lem:close-grid` (lines 9849-9850): "For `s > k`, the terminal row of `Q_s` is below every odd
path, and `Q_s` crosses the row of each even path at column `2k+1-s ≤ k < y_i+1`. Thus, `Q_s` misses every
path `P_j`." (The sentence before "Thus" is the claim `lem_close_grid.step_high_staircases`.) -/
def lem_close_grid.step_P_misses : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    ∀ s, k < s → s ≤ 2 * k → ∀ j ∈ Finset.Icc 1 (2 * k),
      Disjoint (cgP (4 * k ^ 2) k j).toFinset (cgQ K (4 * k ^ 2) k x x' s).toFinset

/-- Proof of `lem:close-grid` (line 9851): "The paths `P_j` use only rows with indices `q < r ≤ K - q`, so they
also avoid all endpoints of the return arcs" (the return arcs go from `v_{x',K}` with `x' > K - q` to
`v_{x,1}` with `x ≤ q`). -/
def lem_close_grid.step_P_avoid_returns : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
    ∀ j ∈ Finset.Icc 1 (2 * k), ∀ v ∈ cgP (4 * k ^ 2) k j,
      4 * k ^ 2 < v.1 ∧ v.1 + 4 * k ^ 2 ≤ K ∧
      (∀ x' ∈ retRows K (4 * k ^ 2), v ≠ (x', K)) ∧ ∀ x ∈ Finset.Icc 1 (4 * k ^ 2), v ≠ (x, 1)

/-- Proof of `lem:close-grid` (lines 9853-9859): "Finally, we close the staircases into cycles by the return
arcs. In the increasing case, let `C_s = Q_s ∪ R_s` for `s ∈ [k]`. In the decreasing case, let
`C_s = Q_s ∪ R_s ∪ Q_{2k+1-s} ∪ R_{2k+1-s}` (`s ∈ [k]`). In both cases, we obtain `k` pairwise disjoint
cycles (see `fig:s3-cycles`)."

Formalization: the cyclic lists `cgCycle … s` (`s ∈ [k]`) are cycles of the ordinary grid with return arcs
of pairing `π` (core `IsCycle`; the closing arc is a return arc) and are pairwise disjoint. -/
def lem_close_grid.step_cycles : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    (∀ s ∈ Finset.Icc 1 k, IsCycle (ordGrid K (4 * k ^ 2) π) (cgCycle K (4 * k ^ 2) k x x' incr s)) ∧
    ∀ s ∈ Finset.Icc 1 k, ∀ t ∈ Finset.Icc 1 k, s ≠ t →
      Disjoint (cgCycle K (4 * k ^ 2) k x x' incr s).toFinset
        (cgCycle K (4 * k ^ 2) k x x' incr t).toFinset

/-- Proof of `lem:close-grid` (lines 9860-9864): "By the displayed intersections, each odd path `P_j` meets
`C_1, …, C_k` in this order, and each even path `P_j` meets them in the reverse order. Moreover, the
endpoints of `P_j` are its first and last common vertices with these cycles. On each cycle, the common
vertices with `P_1, …, P_{2k}` occur in this cyclic order. Indeed, along the staircase `Q_s` of `C_s` with
`s ≤ k`, the common vertex with each odd path `P_{2i+1}` precedes the one with `P_{2i+2}`, which precedes the
one with `P_{2i+3}` if `i < k-1`. In the decreasing case, the additional staircase `Q_{2k+1-s}` of `C_s`
meets no path `P_j`."

Formalization: `V(P_j) ∩ V(C_s) = {v_{s,j}}` (`cgV`); along an odd `P_j` the vertices `v_{1,j}, …, v_{k,j}`
occur in this order, along an even one in the reverse order; `P_j` starts at `v_{1,j}` and ends at `v_{k,j}`
if `j` is odd, and the reverse if `j` is even; along the cyclic list of `C_s`, which starts at `v_{x_s,1}`,
the vertices `v_{s,1}, …, v_{s,2k}` occur in this order (hence in this cyclic order on the cycle). -/
def lem_close_grid.step_cycle_order : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    (∀ j ∈ Finset.Icc 1 (2 * k), ∀ s ∈ Finset.Icc 1 k,
      (cgP (4 * k ^ 2) k j).toFinset ∩ (cgCycle K (4 * k ^ 2) k x x' incr s).toFinset =
        {cgV (4 * k ^ 2) k s j}) ∧
    (∀ j ∈ Finset.Icc 1 (2 * k), j % 2 = 1 → ∀ s ∈ Finset.Icc 1 k, ∀ s' ∈ Finset.Icc 1 k, s < s' →
      Precedes (cgP (4 * k ^ 2) k j) (cgV (4 * k ^ 2) k s j) (cgV (4 * k ^ 2) k s' j)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * k), j % 2 = 0 → ∀ s ∈ Finset.Icc 1 k, ∀ s' ∈ Finset.Icc 1 k, s < s' →
      Precedes (cgP (4 * k ^ 2) k j) (cgV (4 * k ^ 2) k s' j) (cgV (4 * k ^ 2) k s j)) ∧
    (∀ j ∈ Finset.Icc 1 (2 * k),
      StartsAt (cgP (4 * k ^ 2) k j) (cgV (4 * k ^ 2) k (if j % 2 = 1 then 1 else k) j) ∧
      EndsAt (cgP (4 * k ^ 2) k j) (cgV (4 * k ^ 2) k (if j % 2 = 1 then k else 1) j)) ∧
    ∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), ∀ j' ∈ Finset.Icc 1 (2 * k), j < j' →
      Precedes (cgCycle K (4 * k ^ 2) k x x' incr s) (cgV (4 * k ^ 2) k s j) (cgV (4 * k ^ 2) k s j')

/-- Proof of `lem:close-grid` (lines 9865-9866): "Therefore, the union of the cycles `C_s` and of the paths
`P_j` is a subdivision of `G_k`. In this union, every vertex that is not a common vertex of a cycle `C_s` and
a path `P_j` has in-degree and out-degree one."

Formalization: the union `cgUnion` is a subgraph of the ordinary grid with return arcs, the union is a
subdivision of `G_k` (`IsSubdivisionOf`: it consists exactly of the images of the vertices of `G_k` and of
internally disjoint paths for the arcs of `G_k`, so it has no other vertices or arcs), and every vertex
of the union other than the vertices `v_{s,j}` has in-degree and out-degree one in the union. -/
def lem_close_grid.step_subdivision : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    (cgUnion K (4 * k ^ 2) k x x' incr).IsSubgraph (ordGrid K (4 * k ^ 2) π) ∧
    IsSubdivisionOf (cylGrid k) (cgUnion K (4 * k ^ 2) k x x' incr) ∧
    ∀ v ∈ (cgUnion K (4 * k ^ 2) k x x' incr).verts,
      (∀ s ∈ Finset.Icc 1 k, ∀ j ∈ Finset.Icc 1 (2 * k), v ≠ cgV (4 * k ^ 2) k s j) →
      (cgUnion K (4 * k ^ 2) k x x' incr).inDeg v = 1 ∧
      (cgUnion K (4 * k ^ 2) k x x' incr).outDeg v = 1

/-- Proof of `lem:close-grid` (line 9867): "By suppressing these vertices, we obtain `G_k` as a butterfly
minor of the ordinary grid with its return arcs." -/
def lem_close_grid.step_gk_minor : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ K →
  ∀ (π x x' : ℕ → ℕ) (incr : Bool), IsMonotoneReturns K (4 * k ^ 2) k π x x' incr →
    IsButterflyMinor (cylGrid k) (ordGrid K (4 * k ^ 2) π)

/-- `fig:s3-staircase` (lines 9641-9678), caption: "One later phase of the staircase in the proof of
`lem:close-grid`, for `k = 3` ... The staircase paths `Q_1, Q_2, Q_3` jump from the rows `U_{c_i+s}` to the
rows `U_{c_{i+1}+s}`, in the order `Q_3, Q_2, Q_1` and at the columns `y_i+1, y_i+2, y_i+3`, respectively.
The crossing path `P_{2i+1}` (on the column `Z_{y_i}`) meets them in the order `Q_1, Q_2, Q_3`. The crossing
path `P_{2i+2}` (on the row `U_{c_{i+1}}`, which no path `Q_s` uses) meets them in the reverse order
`Q_3, Q_2, Q_1`."

Formalization (`k = 3`, `q = 36`, any `x'`): for `i < 3` and `s ∈ [3]`, the jump of `Q_s` in the phase `i`
is at the column `y_i + 4 - s`; for the phases `i < k - 1 = 2` (the drawn kind), `Q_s` jumps from the row
`c_i + s` to the row `c_{i+1} + s`; `P_{2i+1}` lists `v_{c_i+1,y_i}, v_{c_i+2,y_i}, v_{c_i+3,y_i}` (its
common vertices with `Q_1, Q_2, Q_3`) and `P_{2i+2}` lists `v_{c_{i+1},y_i+1}, …, v_{c_{i+1},y_i+3}` (its
common vertices with `Q_3, Q_2, Q_1`); and no row `c_t + s` (`t < 3`, `s ∈ [3]`) of the staircases in the
middle band is the row `c_{i+1}`. -/
def fig_s3_staircase : Prop :=
  ∀ x' : ℕ → ℕ, ∀ i < 3,
    (∀ s ∈ Finset.Icc 1 3, (stairJumps 3 s)[i + 1]? = some (cgY 3 i + 4 - s)) ∧
    (i < 2 → ∀ s ∈ Finset.Icc 1 3, (stairRows 36 3 x' s)[i]? = some (cgC 36 3 i + s) ∧
      (stairRows 36 3 x' s)[i + 1]? = some (cgC 36 3 (i + 1) + s)) ∧
    cgP 36 3 (2 * i + 1) = [cgV 36 3 1 (2 * i + 1), cgV 36 3 2 (2 * i + 1), cgV 36 3 3 (2 * i + 1)] ∧
    cgP 36 3 (2 * i + 2) = [cgV 36 3 3 (2 * i + 2), cgV 36 3 2 (2 * i + 2), cgV 36 3 1 (2 * i + 2)] ∧
    (∀ t < 3, ∀ s ∈ Finset.Icc 1 3, cgC 36 3 t + s ≠ cgC 36 3 (i + 1))

/-- `fig:s3-cycles` (lines 9680-9772), caption: "The whole construction in the proof of `lem:close-grid`, for
`k = 2` (so `q = 16`) in the decreasing case ... Here `c_0 = q`, `c_1 = q+3`, `c_2 = q+6`, `y_0 = 5`, and
`y_1 = 8`. ... The cycle `C_1 = Q_1 ∪ R_1 ∪ Q_4 ∪ R_4` is in blue, and the cycle
`C_2 = Q_2 ∪ R_2 ∪ Q_3 ∪ R_3` is in orange. Each staircase `Q_s` with `s ≤ k` follows the rows
`U_{x_s}, U_{c_0+s}, U_{c_1+s}, U_{x'_s}`, with jumps at the columns `Z_{2k+1-s}`, `Z_{y_0+k+1-s}`, and
`Z_{y_1+k+1-s}`. The staircases `Q_3` and `Q_4` jump from `U_{x_s}` directly to `U_{x'_s}` at the column
`Z_{2k+1-s}`, and they meet no crossing path. The return arc `R_s` goes from `v_{x'_s,K}` to
`v_{x_{2k+1-s},1}`. ... Namely, `P_1` and `P_3` meet `C_1` before `C_2`, `P_2` and `P_4` meet `C_2` before
`C_1`, and each cycle meets `P_1, P_2, P_3, P_4` in this cyclic order."

Formalization (`k = 2`, `q = 16`, any `x'`): the values of `c_i`, `y_i`; `2k + 1 - 1 = 4`, `2k + 1 - 2 = 3`;
the rows and jump columns of `Q_1, …, Q_4` (`Q_1` jumps at `4, 7, 10`, `Q_2` at `3, 6, 9`, `Q_3` at `2`, `Q_4`
at `1`); the lists of `P_1, …, P_4` (`P_1` on the column `5`, rows `17, 18`; `P_2` on the row `19`, columns
`6, 7`; `P_3` on the column `8`, rows `20, 21`; `P_4` on the row `22`, columns `9, 10`), with their common
vertices with `C_1` and `C_2` in the stated orders. The meeting claims in general are
`lem_close_grid.step_P_misses` and `step_cycle_order`. -/
def fig_s3_cycles : Prop :=
  ∀ x' : ℕ → ℕ,
    cgC 16 2 0 = 16 ∧ cgC 16 2 1 = 16 + 3 ∧ cgC 16 2 2 = 16 + 6 ∧ cgY 2 0 = 5 ∧ cgY 2 1 = 8 ∧
    2 * 2 + 1 - 1 = 4 ∧ 2 * 2 + 1 - 2 = 3 ∧
    stairRows 16 2 x' 1 = [17, 20, x' 1] ∧ stairRows 16 2 x' 2 = [18, 21, x' 2] ∧
    stairRows 16 2 x' 3 = [x' 3] ∧ stairRows 16 2 x' 4 = [x' 4] ∧
    stairJumps 2 1 = [4, 7, 10] ∧ stairJumps 2 2 = [3, 6, 9] ∧ stairJumps 2 3 = [2] ∧
    stairJumps 2 4 = [1] ∧
    cgP 16 2 1 = [cgV 16 2 1 1, cgV 16 2 2 1] ∧ cgV 16 2 1 1 = (17, 5) ∧ cgV 16 2 2 1 = (18, 5) ∧
    cgP 16 2 2 = [cgV 16 2 2 2, cgV 16 2 1 2] ∧ cgV 16 2 2 2 = (19, 6) ∧ cgV 16 2 1 2 = (19, 7) ∧
    cgP 16 2 3 = [cgV 16 2 1 3, cgV 16 2 2 3] ∧ cgV 16 2 1 3 = (20, 8) ∧ cgV 16 2 2 3 = (21, 8) ∧
    cgP 16 2 4 = [cgV 16 2 2 4, cgV 16 2 1 4] ∧ cgV 16 2 2 4 = (22, 9) ∧ cgV 16 2 1 4 = (22, 10)

/-! ## The proof of `thm:stage3` (lines 9870-9889) -/

/-- Proof of `thm:stage3` (lines 9872-9875): "Let `K = 11k²` and `q = 4k²`. We first verify the claims about
`w_3` and `ℓ_3`. Since `K = 11k² ≥ 2`, `lem:anchored-grid` applies with this value of `K`. By its claims about
`W` and `C`, the polynomials `w_3` and `ℓ_3` have the stated degrees `20` and `58`, and their values are
positive integers with `ℓ_3(k) = C(K) + 1 ≥ K + 1 ≥ 2`."

Formalization: the arithmetic of this paragraph for every integer `k ≥ 2` (`ℓ₃` of `eq:s3-thresholds`). The
claims about `w_3` and `ℓ_3` themselves (degrees, positive integer values, `ℓ_3(k) ≥ 2`) are the claims of
`thm:stage3`, stated with that theorem. -/
def thm_stage3.step_params : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    2 ≤ 11 * k ^ 2 ∧ ℓ₃ k = anchorC (11 * k ^ 2) + 1 ∧ 11 * k ^ 2 + 1 ≤ ℓ₃ k ∧ 2 ≤ 11 * k ^ 2 + 1

/-- Proof of `thm:stage3` (lines 9877-9881): "Now let `(𝓢,𝓟)` be the given cycle of well-linked sets, with
clusters `S_0, …, S_{ℓ-1}`. We reserve `S_0` for the final return. The remaining clusters `S_1, …, S_{ℓ-1}`
form a path of well-linked sets of width at least `W(K)` with at least `C(K)` clusters. By
`lem:anchored-grid`, the union `D'` of this path contains an acyclic grid of size `K` rooted in this path,
with rows `U_1, …, U_K` and union `Δ₀`. Thus, every row starts in `A(S_1)` and ends in `B(S_{ℓ-1})`."

Formalization: for a cycle of well-linked sets of width `w ≥ w_3(k)` and length `ℓ ≥ ℓ_3(k)` (`IsWLCycle`),
the clusters `S_1, …, S_{ℓ-1}` with their linkages form a path of well-linked sets of width `w` with at least
`C(K)` clusters, and its union `D_{1,ℓ-1}` contains an acyclic grid of size `K` rooted in it
(`HasRootedGrid`; rootedness gives the starts and ends of the rows). -/
def thm_stage3.step_path_and_grid : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (w ℓ : ℕ),
    IsWLCycle D P w ℓ → w₃ k ≤ w → ℓ₃ k ≤ ℓ →
    IsWLPath D P w 1 (ℓ - 1) ∧ anchorC (11 * k ^ 2) ≤ (ℓ - 1) + 1 - 1 ∧
    HasRootedGrid P 1 (ℓ - 1) (11 * k ^ 2)

/-- Proof of `thm:stage3` (lines 9883-9886): "We follow the paths of `𝓟_{ℓ-1}` from the ends of the last `q`
rows into `A(S_0)`, and we select the paths of `𝓟_0` that end at the starts of the first `q` rows. Since
`A(S_0)` is well-linked to `B(S_0)` in `S_0`, we can join the ends of the former paths to the starts of the
latter by a linkage in `S_0`. By concatenating these paths, we obtain a return linkage `𝓡` of order `q` from
the ends of the last `q` rows to the starts of the first `q` rows (see `fig:ov-s3-close`a). The inner
vertices of its paths lie in `S_0` or in the interiors of the paths of `𝓟_{ℓ-1}` and `𝓟_0`, so they avoid
`D' ⊇ Δ₀` by `rem:cycle`."

Formalization: for a cycle as in `step_path_and_grid` and an acyclic grid of size `K` in `D' = D_{1,ℓ-1}`
rooted in the path `S_1, …, S_{ℓ-1}`, there is a linkage `𝓡` of order `q` in the union of the cycle
(`stage3CycleUnion`) from `{en(U_x) | K-q < x ≤ K}` to `{st(U_x) | x ∈ [q]}` whose paths have no inner vertex
in `D'`. -/
def thm_stage3.step_return_linkage : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (w ℓ : ℕ)
    (U Z : ℕ → List V),
    IsWLCycle D P w ℓ → w₃ k ≤ w → ℓ₃ k ≤ ℓ →
    IsAcyclicGrid (P.part 1 (ℓ - 1)) (11 * k ^ 2) U Z → IsRootedIn P 1 (ℓ - 1) (11 * k ^ 2) U Z →
    ∃ R : Finset (List V),
      IsXYLinkage (stage3CycleUnion P ℓ) (lastRowEnds (11 * k ^ 2) (4 * k ^ 2) U)
        (firstRowStarts (4 * k ^ 2) U) R ∧ R.card = 4 * k ^ 2 ∧
      ∀ Q ∈ R, Disjoint (innerVerts Q) (P.part 1 (ℓ - 1)).verts

/-- Proof of `thm:stage3` (line 9887): "Since `K = 11k² ≥ 2q + k² + k`" (`q = 4k²`). -/
def thm_stage3.step_K_bound : Prop := ∀ k : ℕ, 2 * (4 * k ^ 2) + k ^ 2 + k ≤ 11 * k ^ 2

/-- Proof of `thm:stage3` (lines 9887-9888): "`lem:close-grid` gives us `G_k` as a butterfly minor of the
union of `Δ₀` and of the paths of `𝓡`. Since `Δ₀` and the paths of `𝓡` lie in the union of the cycle, this
union, and hence `D`, contains the cylindrical grid `G_k` as a butterfly minor, as desired."

Formalization: with the grid and the linkage `𝓡` of `step_return_linkage`, the union of the cycle
(`stage3CycleUnion`) and `D` contain `G_k` as a butterfly minor. -/
def thm_stage3.step_close : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V) (P : WLData V) (w ℓ : ℕ)
    (U Z : ℕ → List V) (R : Finset (List V)),
    IsWLCycle D P w ℓ → w₃ k ≤ w → ℓ₃ k ≤ ℓ →
    IsAcyclicGrid (P.part 1 (ℓ - 1)) (11 * k ^ 2) U Z → IsRootedIn P 1 (ℓ - 1) (11 * k ^ 2) U Z →
    IsXYLinkage (stage3CycleUnion P ℓ) (lastRowEnds (11 * k ^ 2) (4 * k ^ 2) U)
      (firstRowStarts (4 * k ^ 2) U) R → R.card = 4 * k ^ 2 →
    (∀ Q ∈ R, Disjoint (innerVerts Q) (P.part 1 (ℓ - 1)).verts) →
    IsButterflyMinor (cylGrid k) (stage3CycleUnion P ℓ) ∧ IsButterflyMinor (cylGrid k) D

end Paper.Statements
