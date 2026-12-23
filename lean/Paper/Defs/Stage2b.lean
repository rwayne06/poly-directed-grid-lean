import Paper.Defs.Stage2
import Paper.Defs.Chains
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation

/-!
# Stage 2, second half: layout, slices, good windows, slab, good rows, holes, sweeps, return walks
(Section 12: `sec:stage2-slab`, `sec:stage2-hole`, `sec:stage2-proof`, `sec:stage2-check`,
`main.tex` lines 7377-8061)

This file contains the definitions of the second half of Section 12: intervals below and above each
other (line 7385), the layout of stretches, spacers, windows and bands (`def:layout`), the fixed nested
slices `Ω^{(0)} ⊇ ⋯ ⊇ Ω^{(P)}` (`eq:stage2-nested`), good windows (`def:good-window`), the fixed good
windows `W₀` and `W^∘`, the slab, good rows, slab subpaths and retained forward paths (`def:slab`),
holes (`thm:hole`), the local objects of the proof of `thm:hole` (sweeps, their types, the pieces and the
web windows of the windowed web), the local objects of the proof of `thm:closing` (the choices of paths
and terminals and the return walks), and the explicit configurations of `fig:stage2-sweep` and
`fig:stage2-hole-web`.

Conventions (as in `Paper.Defs.Stage2`). Paths are lists of vertices, linkages are `Finset (List V)`.
An interval `[lo, hi]` of integers is the pair `(lo, hi) : ℕ × ℕ` (all intervals of the layout consist
of positive integers); its set of integers is `ivSet`. For an interval `I` of cluster indices,
`D₀[I] = τ.nf.part I.1 I.2` (`def:normal-form`). The setting of the section is refined in two more
stages: `Stage2Slices` (the slices fixed after `lem:slice-or-cycle`, lines 7470-7478) and `Stage2Slab`
(the good windows `W₀ ⊆ T₀` and `W^∘ ⊆ T_{P+1}` fixed at line 7508). Every statement of the section that
depends on these objects quantifies over all such structures.
-/

namespace Paper.Defs

/-! ### Intervals (line 7385) -/

/-- Line 7385 ("intervals `I, I'` of integers"): the set of integers of the interval `[I.1, I.2]` (empty
if `I.2 < I.1`). Convention of this file, not a notion of the paper: an interval of integers is given by
its two ends, and `ivSet` recovers its set of integers. -/
def ivSet (I : ℕ × ℕ) : Finset ℕ := Finset.Icc I.1 I.2

/-- Line 7385: "For intervals `I, I'` of integers, we say that `I` lies below `I'` if
`max I < min I'`". For the interval `[I.1, I.2]` (with `I.1 ≤ I.2`) the maximum is `I.2` and the minimum
of `[I'.1, I'.2]` is `I'.1`. Only used for non-empty intervals (`I.1 ≤ I.2`, `I'.1 ≤ I'.2`), where this is
the paper's notion; for other pairs the value has no meaning in the paper and is not used. -/
def IvBelow (I I' : ℕ × ℕ) : Prop := I.2 < I'.1

/-- Line 7385: "and above `I'` if `min I > max I'`". As for `IvBelow`, only used for non-empty intervals,
where `min I = I.1` and `max I' = I'.2`. -/
def IvAbove (I I' : ℕ × ℕ) : Prop := I'.2 < I.1

/-! ### The layout (`def:layout`, lines 7388-7400) -/

/-- `def:layout` (lines 7388-7400): the numbers that determine the layout: `ℓ` (the length of a band), `h₀` (the number
of bands of a window), `b` (the number of windows of a stretch), `s` (the length of a spacer) and `P`
(the number of middle stretches). In the setting these are `ℓ`, `h₀`, `b`, `s`, `P` of
`def:closing-params` (`Stage2Setting.layout`); the layout is defined for arbitrary values so that it can
be evaluated on small examples. -/
structure LayoutParams where
  /-- The length `ℓ` of a band. -/
  ℓ : ℕ
  /-- The number `h₀` of bands (blocks) of a window. -/
  h0 : ℕ
  /-- The number `b` of windows of a stretch. -/
  b : ℕ
  /-- The number `s` of indices of a spacer. -/
  s : ℕ
  /-- The number `P` of middle stretches. -/
  P : ℕ

namespace LayoutParams

variable (ly : LayoutParams)

/-- `def:layout` (line 7390): "We partition it consecutively into `h₀` blocks of `L = ℓ+1` indices."
The block length `L = ℓ + 1`. -/
def L : ℕ := ly.ℓ + 1

/-- `def:layout` (line 7389): "A window is an interval of `g = h₀L` cluster indices." -/
def g : ℕ := ly.h0 * (ly.ℓ + 1)

/-- `def:layout` (lines 7393-7398), auxiliary: the distance `bg+s` between the starts of two consecutive
stretches, a stretch (`bg` indices) followed by a spacer (`s` indices). Not named in the paper. -/
def period : ℕ := ly.b * ly.g + ly.s

/-- `def:layout` (lines 7393-7398): "Starting at index `1`, we place consecutively the intervals
`T₀, J₀, T₁, J₁, …, T_P, J_P, T_{P+1}`, where each stretch `T_t` has `bg` indices and each spacer `J_t`
has `s` indices." Hence `T_t = [t(bg+s)+1, t(bg+s)+bg]` for `0 ≤ t ≤ P+1`. -/
def stretch (t : ℕ) : ℕ × ℕ := (t * ly.period + 1, t * ly.period + ly.b * ly.g)

/-- `def:layout` (lines 7393-7398): the spacer `J_t = [t(bg+s)+bg+1, (t+1)(bg+s)]` for `0 ≤ t ≤ P`
(placed directly after `T_t`). -/
def spacer (t : ℕ) : ℕ × ℕ := (t * ly.period + ly.b * ly.g + 1, (t + 1) * ly.period)

/-- `def:layout` (line 7399): "We partition each stretch consecutively into `b` windows." The windows
are numbered `k = 0, …, b-1` in increasing order (the paper does not number them): the `k`-th window of
`T_t` is `[t(bg+s)+kg+1, t(bg+s)+(k+1)g]`. -/
def window (t k : ℕ) : ℕ × ℕ := (t * ly.period + k * ly.g + 1, t * ly.period + (k + 1) * ly.g)

/-- `def:layout` (lines 7390-7391): the `p`-th block (`p ∈ [h₀]`, numbered from `1`, as in line 7509
"For `p ∈ [h₀]`, let `B^0_p` ... denote the `p`-th bands") of the `k`-th window of `T_t`: the `p`-th
interval of `L = ℓ+1` consecutive indices of the window. (For `p = 0` the value is the empty interval
`(base+1, base)` with `base = t(bg+s)+kg`, because of truncated subtraction; never used.) -/
def block (t k p : ℕ) : ℕ × ℕ :=
  (t * ly.period + k * ly.g + (p - 1) * (ly.ℓ + 1) + 1, t * ly.period + k * ly.g + p * (ly.ℓ + 1))

/-- `def:layout` (line 7391): "The first `ℓ` indices of the `p`-th block form the `p`-th band of the
window". (For `p = 0` the value is that of `p = 1`, since `p - 1` truncates; never used: every statement
takes `p ∈ [h₀]`.) -/
def band (t k p : ℕ) : ℕ × ℕ :=
  (t * ly.period + k * ly.g + (p - 1) * (ly.ℓ + 1) + 1,
    t * ly.period + k * ly.g + (p - 1) * (ly.ℓ + 1) + ly.ℓ)

/-- `def:layout` (line 7391): "and the last index of the block is unused." -/
def unused (t k p : ℕ) : ℕ := t * ly.period + k * ly.g + p * (ly.ℓ + 1)

/-- `def:layout` (line 7400): "The stretches, the spacers, the windows, and the bands form the layout".
`IsWindow W`: `W` is a window of the layout, that is, one of the `b` windows of a stretch `T_t`,
`0 ≤ t ≤ P+1`. -/
def IsWindow (W : ℕ × ℕ) : Prop := ∃ t ≤ ly.P + 1, ∃ k < ly.b, W = ly.window t k

end LayoutParams

variable {V : Type} [DecidableEq V]

namespace Stage2Setting

variable (σ : Stage2Setting V)

/-- `def:closing-params`: `P = 4K₂` for the fixed `w`, `ℓ` (a natural number). -/
def cP : ℕ := closingP σ.w σ.ℓ

/-- `def:closing-params`: `h₀ = 2^{10} w^2 L^2` for the fixed `w`, `ℓ`. -/
def cH0 : ℕ := closingH0 σ.w σ.ℓ

/-- `def:closing-params`: `K₂ = 2^6 wL`. -/
def cK2 : ℕ := closingK2 σ.w σ.ℓ

/-- `def:closing-params`: `m₁ = 2^{20} w^5 L^2`. -/
def cM1 : ℕ := closingM1 σ.w σ.ℓ

/-- `def:closing-params`: `n₁ = 3·2^{12} w^3 L^2`. -/
def cN1 : ℕ := closingN1 σ.w σ.ℓ

/-- `def:closing-params`: `L = ℓ+1`. -/
def cL : ℕ := closingL σ.ℓ

/-- `def:closing-params`: `g = h₀L`. -/
def cG : ℕ := closingG σ.w σ.ℓ

/-- `def:layout` in the setting of the section: the layout with `ℓ`, `h₀`, `b = 4r+4m₁` and
`s = (2r+1)ℓ+4` (computed from the natural number `r = |𝓡₀| = r₂`, see `Stage2Setting.b`, `.s`) and
`P = 4K₂`. Its `g` is `h₀(ℓ+1) = h₀L`. -/
def layout : LayoutParams := ⟨σ.ℓ, closingH0 σ.w σ.ℓ, σ.b, σ.s, closingP σ.w σ.ℓ⟩

end Stage2Setting

namespace Stage2Normal

variable (τ : Stage2Normal V)

/-- `def:normal-form`: the part `D₀[I] = D₀[i,j]` for the interval `I = [i,j]` of cluster indices. -/
def D0On (I : ℕ × ℕ) : Digraph V := τ.nf.part I.1 I.2

/-- `def:normal-form` (line 6622) and `def:good-window` (lines 7483-7491): `V(D₀[I])`, the vertex set of
the part `D₀[I]` for the interval `I` (used in `def:good-window`, `lem:ordered-middle`). -/
def partV (I : ℕ × ℕ) : Finset V := (τ.D0On I).verts

/-- Line 7386: "A vertex `v` of `D₀` lies in an interval `I` if `f(v) ∈ I`". Formalization: `v ∈ V(D₀)`
and `f(v) ∈ I`. The equivalence with `v ∈ V(D₀[I])` ("that is, if `v ∈ V(D₀[I])`") is the claim
`sec_stage2_slab.lies_in_iff`. -/
def LiesIn (v : V) (I : ℕ × ℕ) : Prop := v ∈ τ.D0.verts ∧ τ.f v ∈ ivSet I

/-- Line 7386: "and a subgraph meets `I` if it has a vertex that lies in `I`." For a path (or any list
of vertices) `Q`: some vertex of `Q` is a vertex of `D₀` with index in `I` (a row may leave `D₀`; only
its vertices in `V(D₀)` count). -/
def MeetsIv (Q : List V) (I : ℕ × ℕ) : Prop := ∃ v ∈ Q, τ.LiesIn v I

end Stage2Normal

/-! ### The slices (`eq:stage2-nested`, lines 7470-7479) -/

namespace Stage2Cuts

variable (τ : Stage2Cuts V)

/-- `eq:stage2-nested` (lines 7470-7478): "we may apply `lem:slice-or-cycle` to the spacers
`J₀, …, J_P` ... Otherwise, we fix the slices that it provides, so that
`Ω^{(0)} ⊇ Ω^{(1)} ⊇ ⋯ ⊇ Ω^{(P)}`, `m_t ∈ J_t`, `m_t ≤ max J_t - 2`, and all but fewer than `w₀` rows
are simple at each slice."

Formalization: `IsNestedSlices sl m` says that, for `0 ≤ t ≤ P`, `sl t = Ω^{(t)}` is a slice at the
index `m t = m_t` (`IsSlice`, `def:slice`), `Ω^{(t+1)} ⊆ Ω^{(t)}` for `t < P`, `m_t ∈ J_t` and
`m_t + 2 ≤ max J_t` (no truncated subtraction), and fewer than `w₀` rows are not simple at `Ω^{(t)}`
(`nonSimple`). Only the indices `t ≤ P` matter. -/
def IsNestedSlices (sl : ℕ → Finset (V × Bool)) (m : ℕ → ℕ) : Prop :=
  (∀ t ≤ τ.cP, τ.IsSlice (sl t) (m t)) ∧
  (∀ t < τ.cP, sl (t + 1) ⊆ sl t) ∧
  (∀ t ≤ τ.cP, m t ∈ ivSet (τ.layout.spacer t) ∧ m t + 2 ≤ (τ.layout.spacer t).2) ∧
  (∀ t ≤ τ.cP, (τ.nonSimple (sl t)).card < τ.w0)

end Stage2Cuts

/-- Lines 7473-7478: the setting of the section (with the chain of cuts) together with the slices
`Ω^{(0)} ⊇ ⋯ ⊇ Ω^{(P)}` at the indices `m_0, …, m_P` that `lem:slice-or-cycle` provides when it provides
no cycle ("Otherwise, we fix the slices that it provides"), with the properties of `eq:stage2-nested`
(`Stage2Cuts.IsNestedSlices`). -/
structure Stage2Slices (V : Type) [DecidableEq V] extends Stage2Cuts V where
  /-- The slices `Ω^{(t)}`, `0 ≤ t ≤ P`. -/
  sl : ℕ → Finset (V × Bool)
  /-- The indices `m_t` at which they are located. -/
  m : ℕ → ℕ
  /-- `eq:stage2-nested`. -/
  hsl : toStage2Cuts.IsNestedSlices sl m

/-! ### Good windows (`def:good-window`, lines 7483-7491) -/

namespace Stage2Slices

variable (τ : Stage2Slices V)

/-- `def:good-window` (lines 7483-7491): "A window `W ⊆ T_j` of the layout is good if it lies on the
expected side of each slice adjacent to its stretch: `V(D₀[W]) ⊆ Bef(Ω^{(j-1)})` if `j ≥ 1`,
`V(D₀[W]) ∩ Bef(Ω^{(j)}) = ∅` if `j ≤ P`."

Formalization: `IsGoodWindow j k` says that the `k`-th window `W` of the stretch `T_j` of the layout
(`0 ≤ j ≤ P+1`, `k < b`) satisfies the two displayed conditions (`j - 1` only for `j ≥ 1`). Reading:
the slices adjacent to `T_j` are `Ω^{(j-1)}` (located in `J_{j-1}`, before `T_j`) and `Ω^{(j)}`
(located in `J_j`, after `T_j`), those that exist; the paper's conditions "if `j ≥ 1`", "if `j ≤ P`"
settle this. -/
def IsGoodWindow (j k : ℕ) : Prop :=
  j ≤ τ.cP + 1 ∧ k < τ.b ∧
  (1 ≤ j → τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl (j - 1))) ∧
  (j ≤ τ.cP → Disjoint (τ.partV (τ.layout.window j k)) (τ.Bef (τ.sl j)))

open Classical in
/-- `lem:good-windows`: the number of good windows of the stretch `T_j` (among its `b` windows). -/
noncomputable def numGood (j : ℕ) : ℕ := ((Finset.range τ.b).filter (fun k => τ.IsGoodWindow j k)).card

end Stage2Slices

/-- Lines 7508-7509: "we can fix good windows `W₀ ⊆ T₀` and `W^∘ ⊆ T_{P+1}`." The setting with the
slices together with the indices `k₀` and `k^∘` of two good windows `W₀` (the `k₀`-th window of `T₀`) and
`W^∘` (the `k^∘`-th window of `T_{P+1}`). Every claim from `def:slab` on is stated for every such
choice. -/
structure Stage2Slab (V : Type) [DecidableEq V] extends Stage2Slices V where
  /-- The index of the window `W₀` in `T₀`. -/
  k0 : ℕ
  /-- The index of the window `W^∘` in `T_{P+1}`. -/
  kc : ℕ
  /-- `W₀` is a good window of `T₀`. -/
  hk0 : toStage2Slices.IsGoodWindow 0 k0
  /-- `W^∘` is a good window of `T_{P+1}`. -/
  hkc : toStage2Slices.IsGoodWindow (closingP w ℓ + 1) kc

/-! ### The slab, good rows, slab subpaths, retained forward paths (`def:slab`, lines 7516-7533) -/

namespace Stage2Slab

variable (τ : Stage2Slab V)

/-- Line 7508: the good window `W₀ ⊆ T₀`. -/
def W0 : ℕ × ℕ := τ.layout.window 0 τ.k0

/-- Line 7508: the good window `W^∘ ⊆ T_{P+1}`. -/
def Wc : ℕ × ℕ := τ.layout.window (τ.cP + 1) τ.kc

/-- Line 7509: "For `p ∈ [h₀]`, let `B^0_p` ... denote the `p`-th bands of `W₀`". -/
def B0 (p : ℕ) : ℕ × ℕ := τ.layout.band 0 τ.k0 p

/-- Line 7509: "and `B^∘_p` ... of `W^∘`". -/
def Bc (p : ℕ) : ℕ × ℕ := τ.layout.band (τ.cP + 1) τ.kc p

/-- `def:slab` (i): "Let `Ω^* = Ω^{(0)}`". -/
def Ωs : Finset (V × Bool) := τ.sl 0

/-- `def:slab` (i): "and `Ω^∘ = Ω^{(P)}`." -/
def Ωc : Finset (V × Bool) := τ.sl τ.cP

/-- `def:slab` (i): "The slab is the vertex set `Slab = Bef(Ω^*) ∖ Bef(Ω^∘) ⊆ V(Γ)`." (The inclusion in
`V(Γ)` is the claim `def_slab.subset_Gamma`.) -/
def slab : Finset V := τ.Bef τ.Ωs \ τ.Bef τ.Ωc

/-- `def:slab` (ii): "A row is good if it is simple at every `Ω^{(t)}` with `t ∈ [0,P]`, meets each of
`B^0_1, …, B^0_{6w}` and `B^∘_1, …, B^∘_{6w}`, and meets `Slab`." Readings: `[0,P]` includes both ends;
"meets `B^0_p`" is `MeetsIv` (a vertex of `D₀` with index in the band); "meets `Slab`" is: has a vertex
in `Slab`. That the list is a row (`∈ 𝓡`) is imposed by `goodRows`. -/
def IsGoodRow (a : List V) : Prop :=
  (∀ t ≤ τ.cP, IsSimpleAt a (τ.sl t)) ∧
  (∀ p ∈ Finset.Icc 1 (6 * τ.w), τ.MeetsIv a (τ.B0 p) ∧ τ.MeetsIv a (τ.Bc p)) ∧
  ∃ v ∈ a, v ∈ τ.slab

open Classical in
/-- `def:slab` (ii): "Let `𝓒` be the set of good rows." -/
noncomputable def goodRows : Finset (List V) := τ.R.filter τ.IsGoodRow

/-- `def:slab` (iii) and (iv): "the slab subpath of `a` is the subgraph `a^-` of `a` induced by
`V(a) ∩ Slab`" (for a good row `a`), and "the slab subpath of `F` is the subgraph `F^+` of `F` induced
by `V(F) ∩ Slab`" (for a retained forward path `F`).

Formalization: the list of the vertices of `Q` that lie in `Slab`, in the order of `Q`. The paper's
subgraph is the induced subgraph `(listGraph Q).induce Slab` of the path `Q`; it is the subgraph formed
by this list (`listGraph (slabSub Q)`) whenever the list is a contiguous segment of `Q`, which
`lem:ordered-middle` (iv) and (v) assert (together with that equality) for good rows and retained
forward paths. (The notation `a^-`, `F^+` is unrelated to the auxiliary copies `v^-`, `v^+` of
`def:residual`.) -/
def slabSub (Q : List V) : List V := Q.filter (fun v => decide (v ∈ τ.slab))

/-- `def:slab` (iii): "Let `𝓒^- = {a^- | a ∈ 𝓒}`." -/
noncomputable def Cminus : Finset (List V) := τ.goodRows.image τ.slabSub

/-- `def:slab` (iv): "A forward path `F` is retained if it has no vertex in `X(Ω^*) ∪ X(Ω^∘)`." -/
def IsRetained (F : List V) : Prop := Disjoint F.toFinset (τ.Xs τ.Ωs ∪ τ.Xs τ.Ωc)

open Classical in
/-- `def:slab` (iv): "Let `𝓕_ret` be the linkage of retained forward paths." (That it is a linkage is
the claim `def_slab.Fret_linkage`.) -/
noncomputable def Fret : Finset (List V) := τ.F.filter τ.IsRetained

/-- `def:slab` (iv): "Let `𝓥 = {F^+ | F ∈ 𝓕_ret}`." -/
noncomputable def Vcal : Finset (List V) := τ.Fret.image τ.slabSub

/-- `thm:hole` (line 7640): "`𝓡₂^- = {a^- | a ∈ 𝓡₂}` ... the set of the slab subpaths of the rows in
`𝓡₂`". -/
def slabSubs (R2 : Finset (List V)) : Finset (List V) := R2.image τ.slabSub

/-- `thm:hole` (lines 7640-7645): "Let `𝓛 ⊆ 𝓥` and `𝓡₂ ⊆ 𝓒` each have size `n₁`, and let
`𝓡₂^- = {a^- | a ∈ 𝓡₂}` ... Suppose that `V(𝓛) ∩ V(𝓡₂^-) = ∅`. We call such a pair `(𝓛,𝓡₂)` a hole." -/
def IsHole (Lc R2 : Finset (List V)) : Prop :=
  Lc ⊆ τ.Vcal ∧ R2 ⊆ τ.goodRows ∧ Lc.card = τ.cN1 ∧ R2.card = τ.cN1 ∧
    Disjoint (linkVerts Lc) (linkVerts (τ.slabSubs R2))

/-- Lines 7703-7706 (proof of `thm:hole`): the orientation of the lines. If the common type of the kept
stretches is the forward type (`fwd = true`), "we let `𝓛' = 𝓛` and `𝓩^* = 𝓡₂^-`, and otherwise we let
`𝓛' = 𝓡₂^-` and `𝓩^* = 𝓛`." `linesOf fwd 𝓛 𝓡₂ = 𝓛'`. -/
def linesOf (fwd : Bool) (Lc R2 : Finset (List V)) : Finset (List V) :=
  if fwd then Lc else τ.slabSubs R2

/-- Lines 7703-7706 (proof of `thm:hole`), as for `linesOf`: "`𝓩^* = 𝓡₂^-`" if the common type is the
forward type (`fwd = true`), "and otherwise ... `𝓩^* = 𝓛`". `missedOf fwd 𝓛 𝓡₂ = 𝓩^*`. -/
def missedOf (fwd : Bool) (Lc R2 : Finset (List V)) : Finset (List V) :=
  if fwd then τ.slabSubs R2 else Lc

end Stage2Slab

/-! ### Sweeps (proof of `thm:hole`, lines 7657-7663) -/

/-- Proof of `thm:hole` (line 7660): the number of paths of the family `A` that the list `Q` "has met",
that is, the number of paths of `A` with a vertex in common with `Q`. -/
def numMet (A : Finset (List V)) (Q : List V) : ℕ := (A.filter (fun x => ∃ v ∈ Q, v ∈ x)).card

/-- Proof of `thm:hole` (lines 7660-7661): "We follow `Q_W` up to the first vertex at which it has met
`h₀` paths of one of the families `𝓛` and `𝓡₂^-`". The length `i` of the shortest initial segment
`Q.take i` of `Q` that meets at least `h₀` paths of `A` or at least `h₀` paths of `B`; the length of `Q`
if there is none (then the step `thm_hole.step_sweep` does not apply). -/
def sweepLen (A B : Finset (List V)) (h0 : ℕ) (Q : List V) : ℕ :=
  ((List.range (Q.length + 1)).find?
    (fun i => decide (h0 ≤ numMet A (Q.take i) ∨ h0 ≤ numMet B (Q.take i)))).getD Q.length

/-- Proof of `thm:hole` (lines 7660-7661): "and we call this initial subpath the sweep `C_W`": the
initial segment of `Q` up to and including the first vertex at which it has met `h₀` paths of `A` or
of `B` (`A = 𝓛`, `B = 𝓡₂^-`, `Q = Q_W`). -/
def sweep (A B : Finset (List V)) (h0 : ℕ) (Q : List V) : List V := Q.take (sweepLen A B h0 Q)

/-- Proof of `thm:hole` (line 7663): "We say that the sweep is of forward type if the family that
reaches `h₀` paths is `𝓛`, and of row type otherwise." For a sweep `C` (of `Q_W`, with `A = 𝓛`): `C` is
of forward type if it meets at least `h₀` paths of `A` (by `thm_hole.step_sweep`, exactly one family
reaches `h₀` paths, so this is the family that reaches `h₀` paths). -/
def IsForwardType (A : Finset (List V)) (h0 : ℕ) (C : List V) : Prop := h0 ≤ numMet A C

/-! ### The windowed web of the hole (proof of `thm:hole`, lines 7714-7727) -/

/-- Proof of `thm:hole` (lines 7720-7721): "For a line `x`, let `x[k]` be the subpath of `x` from its first
to its last vertex in `V(𝓠_k)`, or the empty subgraph if there is no such vertex". `holePiece x S`: the
segment of the list `x` from its first to its last entry in `S` (`S = V(𝓠_k)`), and the empty list if
no entry lies in `S`. -/
def holePiece (x : List V) (S : Finset V) : List V :=
  ((x.dropWhile (fun v => decide (v ∉ S))).reverse.dropWhile (fun v => decide (v ∉ S))).reverse

/-- Proof of `thm:hole` (lines 7721-7723): "`I_k = V(𝓠_k) ∪ ⋃_{x ∈ 𝓛'} V(x[k])`", for the set `Qk = 𝓠_k`
of kept sweeps and the lines `Lp = 𝓛'`. -/
def holeWebWindow (Lp Qk : Finset (List V)) : Finset V :=
  linkVerts Qk ∪ Lp.biUnion (fun x => (holePiece x (linkVerts Qk)).toFinset)

/-- Proof of `thm:hole` (lines 7726-7727): "Thus, `𝓛'`, the web windows `I_k`, and the sets `𝓠_k` of
crossers form a windowed web". The data of this web: lines `Lp = 𝓛'`, `K = K₂` windows, the web windows
`I_k = holeWebWindow Lp (Qs k)` and the crossers `Qs k = 𝓠_k` (for `k ∈ [1, K₂]`). -/
def holeWeb (Lp : Finset (List V)) (K : ℕ) (Qs : ℕ → Finset (List V)) : WindowedWeb V :=
  ⟨Lp, K, fun k => holeWebWindow Lp (Qs k), Qs⟩

namespace Stage2Slab

variable (τ : Stage2Slab V)

/-- Proof of `thm:hole` (lines 7702-7719): the kept sweeps and the kept stretches, as they are used from
line 7714 on. For a hole `(𝓛, 𝓡₂)`, the orientation `fwd` (`𝓛' = linesOf fwd 𝓛 𝓡₂`,
`𝓩^* = missedOf fwd 𝓛 𝓡₂`), the group `Z`, the kept stretches `T_{ts k}` and the sets `Qs k = 𝓠_k` of kept
sweeps (`k ∈ [1, K₂]`), `IsKeptFamily` collects the properties that the construction gives them:
* "We enumerate the kept stretches in increasing order of their indices if `𝓛' = 𝓛`, and in decreasing
  order if `𝓛' = 𝓡₂^-`" (line 7716): the `ts k` are middle stretches (`1 ≤ ts k ≤ P`), increasing in `k`
  if `fwd`, decreasing otherwise;
* "Let `𝓠_k` be the set of the `m₁` sweeps kept in the `k-th` kept stretch" (line 7717): `|𝓠_k| = m₁`,
  `𝓠_k` is a linkage of `D` (the sweeps of distinct windows are disjoint, line 7664), and each sweep `q`
  is a path of `D₀[W]` for a good window `W` of `T_{ts k}`;
* "every sweep of this common type meets `h₀` paths of `𝓛'` and fewer than `h₀` paths of `𝓩^*`"
  (lines 7705-7706);
* "We partition `𝓩^*` into `4h₀` groups of `w₀` paths ... one of the groups, which we call `𝓩` ... we
  keep `m₁` sweeps that avoid `𝓩`" (lines 7707-7713): `Z ⊆ 𝓩^*`, `|Z| = w₀`, and every kept sweep has no
  vertex on a path of `Z`. -/
def IsKeptFamily (Lc R2 : Finset (List V)) (fwd : Bool) (Z : Finset (List V)) (ts : ℕ → ℕ)
    (Qs : ℕ → Finset (List V)) : Prop :=
  (∀ k ∈ Finset.Icc 1 τ.cK2, 1 ≤ ts k ∧ ts k ≤ τ.cP) ∧
  (∀ k ∈ Finset.Icc 1 τ.cK2, ∀ k' ∈ Finset.Icc 1 τ.cK2, k < k' →
    (if fwd then ts k < ts k' else ts k' < ts k)) ∧
  (∀ k ∈ Finset.Icc 1 τ.cK2, (Qs k).card = τ.cM1 ∧ IsLinkage τ.D (Qs k) ∧
    ∀ q ∈ Qs k, (∃ kk, τ.IsGoodWindow (ts k) kk ∧ IsPath (τ.D0On (τ.layout.window (ts k) kk)) q) ∧
      numMet (τ.linesOf fwd Lc R2) q = τ.cH0 ∧ numMet (τ.missedOf fwd Lc R2) q < τ.cH0 ∧
      ∀ z ∈ Z, Disjoint q.toFinset z.toFinset) ∧
  Z ⊆ τ.missedOf fwd Lc R2 ∧ Z.card = τ.w0

end Stage2Slab

/-! ### The return walks (proof of `thm:closing`, lines 7946-7994) -/

namespace Stage2Slab

variable (τ : Stage2Slab V)

/-- Proof of `thm:closing` (line 7949): "We choose an alternative of `clm:stage2-step1` that holds
for `(𝓢'',𝓟'')`, and we denote by `𝓧` the family along which it is entered and by `𝓨` the family by
which it is missed." `Xfam side = 𝓧`: the good rows `𝓒` if `side = true`, the retained forward paths
`𝓕_ret` otherwise. -/
noncomputable def Xfam (side : Bool) : Finset (List V) := if side then τ.goodRows else τ.Fret

/-- Proof of `thm:closing` (line 7949): "and we denote ... by `𝓨` the family by which it is
missed." `Yfam side = 𝓨`, the other family: `𝓕_ret` if `side = true`, `𝓒` otherwise. -/
noncomputable def Yfam (side : Bool) : Finset (List V) := if side then τ.Fret else τ.goodRows

/-- `clm:stage2-step1` (lines 7916-7918), the objects it provides: `p` is a path of well-linked sets of
`D̄` of width `w₀` and length `ℓ-1`, with clusters `S''₁, …, S''_ℓ` (`p.S 1, …, p.S ℓ`), all of whose
vertices lie in `Slab`, and that is entered along `𝓧 = Xfam side` and missed by `𝓨 = Yfam side`
(`def:entered`, `IsEnteredMissed`). -/
def IsStep1Path (p : WLData V) (side : Bool) : Prop :=
  IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧ (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
    IsEnteredMissed p τ.w0 1 τ.ℓ (τ.Xfam side) (τ.Yfam side)

/-- Line 7957: "Let `(U,U') = (W₀,W^∘)` if `𝓧 = 𝓒`, and let `(U,U') = (W^∘,W₀)` otherwise." The stretch
index of `U` (`0` for `W₀`, `P+1` for `W^∘`). -/
def tU (side : Bool) : ℕ := if side then 0 else τ.cP + 1

/-- Line 7957 ("`(U,U') = (W₀,W^∘)` if `𝓧 = 𝓒` ... `(W^∘,W₀)` otherwise"): the window index of `U` in
its stretch (`k₀` for `W₀`, `k^∘` for `W^∘`). -/
def kU (side : Bool) : ℕ := if side then τ.k0 else τ.kc

/-- Line 7957 ("`(U,U') = (W₀,W^∘)` if `𝓧 = 𝓒` ... `(W^∘,W₀)` otherwise"): the stretch index of `U'`
(`P+1` for `W^∘`, `0` for `W₀`). -/
def tU' (side : Bool) : ℕ := if side then τ.cP + 1 else 0

/-- Line 7957 ("`(U,U') = (W₀,W^∘)` if `𝓧 = 𝓒` ... `(W^∘,W₀)` otherwise"): the window index of `U'` in
its stretch (`k^∘` for `W^∘`, `k₀` for `W₀`). -/
def kU' (side : Bool) : ℕ := if side then τ.kc else τ.k0

/-- Line 7957: the window `U`. -/
def U (side : Bool) : ℕ × ℕ := τ.layout.window (τ.tU side) (τ.kU side)

/-- Line 7957: the window `U'`. -/
def U' (side : Bool) : ℕ × ℕ := τ.layout.window (τ.tU' side) (τ.kU' side)

/-- Line 7961: "We denote by `B_p` and `B'_p` the `p`-th bands of `U` and `U'`". The band `B_p`. -/
def BU (side : Bool) (p : ℕ) : ℕ × ℕ := τ.layout.band (τ.tU side) (τ.kU side) p

/-- Line 7961: "We denote by `B_p` and `B'_p` the `p`-th bands of `U` and `U'`". The band `B'_p` of `U'`
(`p ∈ [h₀]`). -/
def BU' (side : Bool) (p : ℕ) : ℕ × ℕ := τ.layout.band (τ.tU' side) (τ.kU' side) p

end Stage2Slab

/-- Proof of `thm:closing` (lines 7950-7954): the labelled outer interfaces and the chosen paths:
`B(S''_ℓ) = {b₁, …, b_{w₀}}`, `A(S''₁) = {c₁, …, c_{w₀}}`, and the paths `X_j`, `X'_j`, `Y_j`
(`j ∈ [w₀]`). The conditions are `Stage2Slab.IsReturnChoice`. -/
structure ReturnChoice (V : Type) where
  /-- `b_j`. -/
  bv : ℕ → V
  /-- `c_j`. -/
  cv : ℕ → V
  /-- `X_j ∈ 𝓧`, containing `b_j`. -/
  X : ℕ → List V
  /-- `X'_j ∈ 𝓧`, containing `c_j`. -/
  X' : ℕ → List V
  /-- `Y_j ∈ 𝓨`, missing `D''`. -/
  Y : ℕ → List V

/-- Proof of `thm:closing` (lines 7961-7967): the terminals `x_j ∈ V(X_j)` in `B_j`,
`y_j ∈ V(Y_j)` in `B_{w₀+j}`, `y'_j ∈ V(Y_j)` in `B'_j`, `x'_j ∈ V(X'_j)` in `B'_{w₀+j}`. -/
structure Terminals (V : Type) where
  /-- `x_j`. -/
  x : ℕ → V
  /-- `y_j`. -/
  y : ℕ → V
  /-- `y'_j`. -/
  y' : ℕ → V
  /-- `x'_j`. -/
  x' : ℕ → V

namespace Stage2Slab

variable (τ : Stage2Slab V)

/-- Proof of `thm:closing` (lines 7950-7954): "We label the outer interfaces of `(𝓢'',𝓟'')` as
`B(S''_ℓ) = {b₁, …, b_{w₀}}`, `A(S''₁) = {c₁, …, c_{w₀}}`. By (D1) and (D3), we can choose distinct
`X_j ∈ 𝓧` containing `b_j`, distinct `X'_j ∈ 𝓧` containing `c_j`, and distinct `Y_j ∈ 𝓨` missing `D''`."

Formalization: `j ↦ b_j` is a bijection from `[1, w₀]` onto `B(S''_ℓ)`, `j ↦ c_j` one onto `A(S''₁)`; the
maps `j ↦ X_j`, `j ↦ X'_j`, `j ↦ Y_j` are injective on `[1, w₀]` with the stated properties; "missing
`D''`" is: no vertex in `V(D'') = V(D(𝓢'',𝓟''))`. -/
def IsReturnChoice (p : WLData V) (side : Bool) (c : ReturnChoice V) : Prop :=
  Set.BijOn c.bv (Finset.Icc 1 τ.w0 : Set ℕ) (p.B τ.ℓ : Set V) ∧
  Set.BijOn c.cv (Finset.Icc 1 τ.w0 : Set ℕ) (p.A 1 : Set V) ∧
  (∀ j ∈ Finset.Icc 1 τ.w0, c.X j ∈ τ.Xfam side ∧ c.bv j ∈ c.X j) ∧
  Set.InjOn c.X (Finset.Icc 1 τ.w0 : Set ℕ) ∧
  (∀ j ∈ Finset.Icc 1 τ.w0, c.X' j ∈ τ.Xfam side ∧ c.cv j ∈ c.X' j) ∧
  Set.InjOn c.X' (Finset.Icc 1 τ.w0 : Set ℕ) ∧
  (∀ j ∈ Finset.Icc 1 τ.w0, c.Y j ∈ τ.Yfam side ∧ Disjoint (c.Y j).toFinset (p.part 1 τ.ℓ).verts) ∧
  Set.InjOn c.Y (Finset.Icc 1 τ.w0 : Set ℕ)

/-- Proof of `thm:closing` (lines 7961-7967): "we choose `x_j ∈ V(X_j)` in `B_j`, `y_j ∈ V(Y_j)` in
`B_{w₀+j}`, `y'_j ∈ V(Y_j)` in `B'_j`, `x'_j ∈ V(X'_j)` in `B'_{w₀+j}` (`j ∈ [w₀]`)", where "in `B_p`" is
"lies in `B_p`" (`LiesIn`, line 7386). -/
def IsTerminals (side : Bool) (c : ReturnChoice V) (tm : Terminals V) : Prop :=
  ∀ j ∈ Finset.Icc 1 τ.w0,
    (tm.x j ∈ c.X j ∧ τ.LiesIn (tm.x j) (τ.BU side j)) ∧
    (tm.y j ∈ c.Y j ∧ τ.LiesIn (tm.y j) (τ.BU side (τ.w0 + j))) ∧
    (tm.y' j ∈ c.Y j ∧ τ.LiesIn (tm.y' j) (τ.BU' side j)) ∧
    (tm.x' j ∈ c.X' j ∧ τ.LiesIn (tm.x' j) (τ.BU' side (τ.w0 + j)))

end Stage2Slab

/-- Proof of `thm:closing` (line 7973): "We concatenate the paths of the following five families, where
each family after the first starts at the set of ends of the previous one". For a family `M` and a
vertex `x`, the path of `M` that starts at `x` (for a linkage there is at most one); `[x]` if there is
none (not used). -/
noncomputable def pathFrom (M : Finset (List V)) (x : V) : List V :=
  open Classical in if h : ∃ Q ∈ M, StartsAt Q x then Classical.choose h else [x]

/-- Proof of `thm:closing` (lines 7973-7980): the concatenation of two families `A` and `B` of paths, where
`B` starts at the set of ends of `A`: each path `Q ∈ A` followed by the path of `B` that starts at the
last vertex of `Q` (`Q · B_Q`, with the common vertex taken once, `concat`). -/
noncomputable def famConcat (A B : Finset (List V)) : Finset (List V) :=
  A.image (fun Q => match Q.getLast? with
    | some y => concat Q (pathFrom B y)
    | none => Q)

namespace Stage2Slab

variable (τ : Stage2Slab V)

/-- Proof of `thm:closing` (lines 7975-7977): the first of the five families, `{X_j[b_j, x_j]}`, with
`X_j[b_j,x_j]` the subpath of `X_j` from `b_j` to `x_j` (`subpath`). -/
def firstPieces (c : ReturnChoice V) (tm : Terminals V) : Finset (List V) :=
  (Finset.Icc 1 τ.w0).image (fun j => subpath (c.X j) (c.bv j) (tm.x j))

/-- Proof of `thm:closing` (lines 7975-7977): the third of the five families, `{Y_j[y_j, y'_j]}`, with
`Y_j[y_j, y'_j]` the subpath of `Y_j` from `y_j` to `y'_j` (`subpath`). -/
def middlePieces (c : ReturnChoice V) (tm : Terminals V) : Finset (List V) :=
  (Finset.Icc 1 τ.w0).image (fun j => subpath (c.Y j) (tm.y j) (tm.y' j))

/-- Proof of `thm:closing` (lines 7975-7977): the fifth of the five families, `{X'_j[x'_j, c_j]}`, with
`X'_j[x'_j, c_j]` the subpath of `X'_j` from `x'_j` to `c_j` (`subpath`). -/
def lastPieces (c : ReturnChoice V) (tm : Terminals V) : Finset (List V) :=
  (Finset.Icc 1 τ.w0).image (fun j => subpath (c.X' j) (tm.x' j) (c.cv j))

/-- Proof of `thm:closing` (lines 7973-7980): "We concatenate the paths of the following five families
... `{X_j[b_j,x_j]}`, `𝓜`, `{Y_j[y_j,y'_j]}`, `𝓜'`, `{X'_j[x'_j,c_j]}` ... We denote by `Λ_j` the
resulting walk that starts at `b_j`." The family `{Λ_j}` of the resulting walks (`famConcat`, applied
four times). -/
noncomputable def returnWalks (c : ReturnChoice V) (tm : Terminals V) (M M' : Finset (List V)) :
    Finset (List V) :=
  famConcat (famConcat (famConcat (famConcat (τ.firstPieces c tm) M) (τ.middlePieces c tm)) M')
    (τ.lastPieces c tm)

end Stage2Slab

/-! ### Polynomials (`sec:stage2-check`, lines 8015-8016) -/

/-- Lines 8015-8016: "each of `r₂`, `w₂'`, ... is obtained from `w`, `ℓ` (with `L = ℓ+1`), and positive
integer constants by sums and products. Hence, all of them are polynomials in `w` and `ℓ` whose values
at integers `w ≥ 1` and `ℓ ≥ 2` are positive integers."

`IsPosIntPoly F`: there is a polynomial `p` in two variables with natural-number coefficients (sums and
products of `w`, `ℓ` and positive integer constants) such that `F w ℓ` equals the value of `p` at
`(w, ℓ)`, and this value is a positive integer, for all integers `w ≥ 1`, `ℓ ≥ 2`. -/
def IsPosIntPoly (F : ℕ → ℕ → ℝ) : Prop :=
  ∃ p : MvPolynomial (Fin 2) ℕ, ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    F w ℓ = ((MvPolynomial.eval ![w, ℓ] p : ℕ) : ℝ) ∧ 1 ≤ MvPolynomial.eval ![w, ℓ] p

/-! ### The configuration of `fig:stage2-sweep` (lines 7666-7698) -/

/-- `fig:stage2-sweep`: the drawn path `Q_W` (black), with vertices numbered along it: its start `0`,
then `u₁ = 1`, the crossing with the first red path `2`, `u₂ = 3`, the crossing with the second red path
`4`, `u₃ = 5`, the crossing with the third red path `6`, and `u₄ = 7`, where it ends. Reading of the
drawing: the curve descends monotonically from height `3.55` to `0.9`; it passes the blue paths `F_p^+`
(heights `3.3, 2.5, 1.7, 0.9`) at the drawn dots `u_p` and the red paths `a^-` at heights `2.9, 2.1, 1.3`,
which are drawn uninterrupted, so that these crossings are common vertices; it does not reach the red
path at height `0.5`. -/
def figSweep.Q : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

/-- `fig:stage2-sweep`: the four paths `F₁^+, …, F₄^+` of `𝓛` (blue), each through its vertex `u_p`
(plus two end vertices of its own). -/
def figSweep.L : Finset (List ℕ) := {[10, 1, 11], [12, 3, 13], [14, 5, 15], [16, 7, 17]}

/-- `fig:stage2-sweep`: the four paths `a^-` of `𝓡₂^-` (red, directed to the left), at heights
`2.9, 2.1, 1.3, 0.5`; the first three contain the crossings `2, 4, 6` of the black path. -/
def figSweep.R : Finset (List ℕ) := {[21, 2, 20], [23, 4, 22], [25, 6, 24], [27, 26]}

/-! ### The configuration of `fig:stage2-hole-web` (lines 7730-7824) -/

/-- `fig:stage2-hole-web`: points of the drawing, with coordinates multiplied by `100` (the vertex
`(x, y)` is the point `(x/100, y/100)` of the TikZ code; all drawn `y` are non-negative except the
stretch boxes). The vertices of each path are its drawn end points, its corners, and its drawn common
vertices (dots); a path that is interrupted where it crosses a sweep has no vertex there (caption). The
lines `x` of `𝓛' = 𝓡₂^-` run from right to left; this is the top line (`y = 3`), with the detour of its
piece `x[2]` (`\lobe`). -/
def figHoleWeb.lineTop : List (ℕ × ℕ) :=
  [(1275, 300), (995, 300), (738, 300), (695, 300), (695, 370), (905, 370), (905, 408), (655, 408),
    (655, 300), (540, 300), (76, 300), (0, 300)]

/-- `fig:stage2-hole-web`: the second line (`y = 2`), from right to left. It passes under the right
sweep of `𝓠₂` at `x = 7.62` without a common vertex. -/
def figHoleWeb.line2 : List (ℕ × ℕ) :=
  [(1275, 200), (1155, 200), (1030, 200), (572, 200), (330, 200), (215, 200), (112, 200), (0, 200)]

/-- `fig:stage2-hole-web`: the third line (`y = 1`), from right to left. -/
def figHoleWeb.line1 : List (ℕ × ℕ) :=
  [(1275, 100), (1190, 100), (1070, 100), (785, 100), (605, 100), (365, 100), (245, 100), (140, 100),
    (0, 100)]

/-- `fig:stage2-hole-web`: the bottom line (`y = 0`), from right to left. -/
def figHoleWeb.line0 : List (ℕ × ℕ) :=
  [(1275, 0), (1232, 0), (805, 0), (408, 0), (278, 0), (0, 0)]

/-- `fig:stage2-hole-web`: the four drawn lines of `𝓛' = 𝓡₂^-`. -/
def figHoleWeb.lines : Finset (List (ℕ × ℕ)) :=
  {figHoleWeb.lineTop, figHoleWeb.line2, figHoleWeb.line1, figHoleWeb.line0}

/-- `fig:stage2-hole-web`: the two drawn paths of the group `𝓩` (blue, left to right, at `y = 2.5` and
`y = 0.5`); the upper one meets the thin gray sweep at `(0.95, 2.5)`. -/
def figHoleWeb.Z : Finset (List (ℕ × ℕ)) :=
  {[(20, 250), (95, 250), (1275, 250)], [(20, 50), (1275, 50)]}

/-- `fig:stage2-hole-web`: the kept sweeps of the `k`-th kept stretch (`\swOneA`, `\swOneB` for `k = 1`,
the right stretch; `\swTwoA`, `\swTwoB` for `k = 2`; `\swThreeA`, `\swThreeB` for `k = 3`, the left
stretch), each given by its start and its drawn common vertices with the lines (black dots). -/
def figHoleWeb.Q (k : ℕ) : Finset (List (ℕ × ℕ)) :=
  if k = 1 then {[(986, 320), (995, 300), (1030, 200), (1070, 100)],
      [(1145, 220), (1155, 200), (1190, 100), (1232, 0)]}
  else if k = 2 then {[(531, 320), (540, 300), (572, 200), (605, 100)],
      [(727, 320), (738, 300), (785, 100), (805, 0)]}
  else if k = 3 then {[(190, 275), (215, 200), (245, 100), (278, 0)],
      [(320, 220), (330, 200), (365, 100), (408, 0)]}
  else ∅

/-- `fig:stage2-hole-web`: the thin gray sweep (`\swD`), which is not kept; its common vertices are the
gray dots, among them `(0.95, 2.5)` on the upper path of `𝓩`. -/
def figHoleWeb.graySweep : List (ℕ × ℕ) := [(66, 320), (76, 300), (95, 250), (112, 200), (140, 100)]

/-- `fig:stage2-hole-web`: the second kept stretch (gray box `(5.05,-0.4)`-`(8.25,3.5)`): a point `(x, y)`
with `y ≥ 0` lies in it if `505 ≤ x ≤ 825` and `y ≤ 350`. -/
abbrev figHoleWeb.inStretch2 (v : ℕ × ℕ) : Prop := 505 ≤ v.1 ∧ v.1 ≤ 825 ∧ v.2 ≤ 350

end Paper.Defs
