import Paper.Defs.Stage2b

/-!
# Statements of Section 12, second half (`sec:stage2-slab` to `sec:stage2-check`, lines 7377-8061)

One `def … : Prop` for every claim of the range: the layout and its properties (`def:layout`,
`eq:stage2-layout`, `eq:stage2-bands`), the nested slices (`eq:stage2-nested`), good windows
(`lem:good-windows`), the slab (`def:slab`, `lem:ordered-middle`), holes (`thm:hole`), the proof of
`thm:closing` (`clm:stage2-step1` and the return walks), the verification of the parameters and
`rem:closing-size`, the claims of the captions of `fig:stage2-layout`, `fig:stage2-sweep`,
`fig:stage2-hole-web` and `fig:stage2-return`, and the steps of the proofs.

Conventions (see `Paper.Defs.Stage2` and `Paper.Defs.Stage2b`). Statements that the paper makes in the
standing setting of the section quantify over the structures `Stage2Setting`, `Stage2Normal`, `Stage2Cuts`
(the setting with the normalized base path, forward paths, rows and chain of cuts), `Stage2Slices` (with
the slices of `eq:stage2-nested`) and `Stage2Slab` (with the good windows `W₀`, `W^∘`). Steps of the proof
of `thm:hole` that concern the windowed web quantify over a hole and a kept family of sweeps
(`Stage2Slab.IsKeptFamily`); steps of the proof of `thm:closing` quantify over the path of
`clm:stage2-step1` (`Stage2Slab.IsStep1Path`) and the chosen paths, terminals and linkages. Pure counting
steps are stated for arbitrary finite data with the parameters of the section. Thresholds that depend on
`n_*` and `γ` are real numbers; "a cycle" is `HasCycle` (line 6588). "Linkage" without a digraph means a
linkage of the digraph `D` of `thm:closing` (Section 3.1: a set of disjoint paths of `D`).
-/

namespace Paper.Statements

open Paper.Defs

/-! ## The layout (`sec:stage2-slab`, lines 7384-7467) -/

/-- Line 7386: "A vertex `v` of `D₀` lies in an interval `I` if `f(v) ∈ I`, that is, if
`v ∈ V(D₀[I])`."

Reading: `D₀[I]` is defined for intervals `I = [i,j] ⊆ [0,ℓ']` (`def:normal-form`); the equivalence is
stated for those (every interval used in the section lies in `[1, ℓ'-1]`). -/
def sec_stage2_slab.lies_in_iff : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (v : V) (I : ℕ × ℕ),
    I.1 ≤ I.2 → I.2 ≤ τ.ℓ' → v ∈ τ.D0.verts → (τ.LiesIn v I ↔ v ∈ τ.partV I)

/-- Line 7402: "Note that the layout consists of `P+2` stretches and `P+1` spacers, so it covers the
interval `[1,(P+2)bg+(P+1)s]`."

Reading: "covers" is: the union of the stretches `T₀, …, T_{P+1}` and of the spacers `J₀, …, J_P` is this
interval. -/
def sec_stage2_slab.layout_cover : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    (Finset.range (σ.cP + 2)).biUnion (fun t => ivSet (σ.layout.stretch t)) ∪
        (Finset.range (σ.cP + 1)).biUnion (fun t => ivSet (σ.layout.spacer t)) =
      Finset.Icc 1 ((σ.cP + 2) * σ.b * σ.cG + (σ.cP + 1) * σ.s)

/-- Line 7403: "Moreover, its windows are pairwise disjoint." Windows are the `k`-th windows
(`k < b`) of the stretches `T_t` (`t ≤ P+1`). -/
def sec_stage2_slab.windows_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V) (t k t' k' : ℕ),
    t ≤ σ.cP + 1 → k < σ.b → t' ≤ σ.cP + 1 → k' < σ.b → (t, k) ≠ (t', k') →
      Disjoint (ivSet (σ.layout.window t k)) (ivSet (σ.layout.window t' k'))

/-- Line 7404: "A window of `T_{t'}` lies below `J_t` if `t' ≤ t`, and above `J_t` if `t' ≥ t+1`."
(For `0 ≤ t' ≤ P+1` and `0 ≤ t ≤ P`.) -/
def sec_stage2_slab.window_vs_spacer : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V) (t' k t : ℕ),
    t' ≤ σ.cP + 1 → k < σ.b → t ≤ σ.cP →
      (t' ≤ t → IvBelow (σ.layout.window t' k) (σ.layout.spacer t)) ∧
      (t + 1 ≤ t' → IvAbove (σ.layout.window t' k) (σ.layout.spacer t))

/-- Line 7405: "By (eq:stage2-more), we have `(P+2)bg+(P+1)s < ℓ₂' ≤ ℓ'` and `bg+1 > 2r`, and every
spacer starts at or after the index `bg+1`." In the setting (`b`, `s`, `r` the natural numbers of
`Stage2Setting`); the comparison with the real threshold `ℓ₂'` is taken in `ℝ`. -/
def sec_stage2_slab.layout_bounds : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    ((σ.cP : ℝ) + 2) * σ.b * σ.cG + ((σ.cP : ℝ) + 1) * σ.s < closingEll2 σ.w σ.ℓ ∧
    closingEll2 σ.w σ.ℓ ≤ (σ.ℓ' : ℝ) ∧ 2 * σ.r < σ.b * σ.cG + 1 ∧
    ∀ t ≤ σ.cP, σ.b * σ.cG + 1 ≤ (σ.layout.spacer t).1

/-- `eq:stage2-layout` (lines 7406-7412): "Hence, every band is an interval of `ℓ` integers contained in
`[1,ℓ'-1]`, and every spacer is an interval of `s` integers contained in `[2r,ℓ'-1]`."
(`[a, ℓ'-1]` is written `Finset.Ico a ℓ'`; the bands are the `p`-th bands, `p ∈ [h₀]`, of the windows
of the layout.) -/
def eq_stage2_layout : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    (∀ t ≤ σ.cP + 1, ∀ k < σ.b, ∀ p ∈ Finset.Icc 1 σ.cH0,
      (ivSet (σ.layout.band t k p)).card = σ.ℓ ∧ ivSet (σ.layout.band t k p) ⊆ Finset.Ico 1 σ.ℓ') ∧
    (∀ t ≤ σ.cP,
      (ivSet (σ.layout.spacer t)).card = σ.s ∧ ivSet (σ.layout.spacer t) ⊆ Finset.Ico (2 * σ.r) σ.ℓ')

/-- `eq:stage2-bands` (lines 7413-7417): "Furthermore, if `u,v ∈ V(D₀)` lie in the `p`-th and in the
`p'`-th band of one window, respectively, where `p < p'`, then `f(u) ≤ f(v)-2`, since the unused last
index of the `p`-th block lies between these two bands." (`f(u) ≤ f(v)-2` is written `f(u)+2 ≤ f(v)`.) -/
def eq_stage2_bands : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (t k p p' : ℕ) (u v : V),
    t ≤ τ.cP + 1 → k < τ.b → p ∈ Finset.Icc 1 τ.cH0 → p' ∈ Finset.Icc 1 τ.cH0 → p < p' →
      τ.LiesIn u (τ.layout.band t k p) → τ.LiesIn v (τ.layout.band t k p') → τ.f u + 2 ≤ τ.f v

/-- Line 7418: "In particular, vertices of `D₀` that lie in pairwise distinct bands of one window form a
spaced set." Formalization: a set `X` of vertices, each lying in the band `β x` of the `k`-th window of
`T_t`, with `β` injective on `X` (pairwise distinct bands), is spaced. -/
def sec_stage2_slab.bands_spaced : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Normal V) (t k : ℕ) (X : Finset V) (β : V → ℕ),
    t ≤ τ.cP + 1 → k < τ.b →
    (∀ x ∈ X, β x ∈ Finset.Icc 1 τ.cH0 ∧ τ.LiesIn x (τ.layout.band t k (β x))) →
    Set.InjOn β (X : Set V) → τ.Spaced X

/-- Caption of `fig:stage2-layout` (lines 7463-7465): "A window ... consists of `h₀` bands of `ℓ`
consecutive clusters (here `ℓ = 3`), each followed by an unused cluster". For every window of the
layout: it is the union of its bands and their unused indices, every band has `ℓ` indices, and the unused
index of the `p`-th block directly follows the `p`-th band. (The value `ℓ = 3` is the drawn example. The
other sentences of the caption restate `sec_stage2_slab.bands_spaced` and the position `m_t ∈ J_t` of
`eq:stage2-nested`.) -/
def fig_stage2_layout.window_bands : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V) (t k : ℕ), t ≤ σ.cP + 1 → k < σ.b →
    ivSet (σ.layout.window t k) =
      (Finset.Icc 1 σ.cH0).biUnion (fun p => ivSet (σ.layout.band t k p) ∪ {σ.layout.unused t k p}) ∧
    ∀ p ∈ Finset.Icc 1 σ.cH0, (ivSet (σ.layout.band t k p)).card = σ.ℓ ∧
      σ.layout.unused t k p = (σ.layout.band t k p).2 + 1

/-! ## The slices (lines 7470-7479) -/

/-- Line 7471: "By (eq:stage2-layout), we may apply `lem:slice-or-cycle` to the spacers `J₀, …, J_P`,
which are in increasing order by `def:layout`." The hypotheses of `lem:slice-or-cycle` (with `d = P` and
`J_t = [q t, q t + s - 1]`, `q t = min J_t`): `2r ≤ min J_t`, `max J_t ≤ ℓ'-1` and
`max J_t < min J_{t+1}`. -/
def eq_stage2_nested.spacers : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    (∀ t ≤ σ.cP, 2 * σ.r ≤ (σ.layout.spacer t).1 ∧ (σ.layout.spacer t).1 + σ.s ≤ σ.ℓ' ∧
      (σ.layout.spacer t).2 + 1 = (σ.layout.spacer t).1 + σ.s) ∧
    ∀ t < σ.cP, (σ.layout.spacer t).1 + σ.s ≤ (σ.layout.spacer (t + 1)).1

/-- `eq:stage2-nested` (lines 7470-7478): "If this lemma provides a cycle, then `thm:closing` is proved.
Otherwise, we fix the slices that it provides, so that `Ω^{(0)} ⊇ Ω^{(1)} ⊇ ⋯ ⊇ Ω^{(P)}`, `m_t ∈ J_t`,
`m_t ≤ max J_t - 2`, and all but fewer than `w₀` rows are simple at each slice."

Formalization (inventory reading): there is a cycle, or there are slices `Ω^{(t)}` at indices `m_t`
(`t ≤ P`) with these properties (`Stage2Cuts.IsNestedSlices`). The later claims take such slices as
fixed data (`Stage2Slices`). -/
def eq_stage2_nested : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Cuts V),
    τ.HasCycle ∨ ∃ (sl : ℕ → Finset (V × Bool)) (m : ℕ → ℕ), τ.IsNestedSlices sl m

/-- Line 7479: "By `def:cuts`, the sets `Bef(Ω^{(t)})` are nested in the same order." -/
def sec_stage2_slab.bef_nested : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (t t' : ℕ), t ≤ t' → t' ≤ τ.cP →
    τ.Bef (τ.sl t') ⊆ τ.Bef (τ.sl t)

/-! ## Good windows (lines 7481-7510) -/

/-- Line 7493: "Note that, by (eq:stage2-nested), a good window lies inside `Bef(Ω^{(t)})` for every
spacer `J_t` below it, and outside that set for every spacer above it."

Readings: "lies inside" is `V(D₀[W]) ⊆ Bef(Ω^{(t)})`, "outside" is `V(D₀[W]) ∩ Bef(Ω^{(t)}) = ∅`
(as in `def:good-window`); "`J_t` below `W`" is `IvBelow J_t W`, "above" is `IvBelow W J_t`. -/
def sec_stage2_slab.good_window_sides : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (j k : ℕ), τ.IsGoodWindow j k →
    ∀ t ≤ τ.cP,
      (IvBelow (τ.layout.spacer t) (τ.layout.window j k) →
        τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl t)) ∧
      (IvBelow (τ.layout.window j k) (τ.layout.spacer t) →
        Disjoint (τ.partV (τ.layout.window j k)) (τ.Bef (τ.sl t)))

/-- `lem:good-windows` (lines 7496-7498): "Every stretch contains at least `4m₁` good windows." -/
def lem_good_windows : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (j : ℕ), j ≤ τ.cP + 1 → 4 * τ.cM1 ≤ τ.numGood j

/-- Proof of `lem:good-windows` (lines 7501-7502): "We consider a stretch, which has at most two adjacent
slices. For each adjacent slice `Ω^{(t)}`, which is located at the index `m_t ∈ J_t`, every window of the
stretch lies entirely at indices at most `m_t`, or entirely at indices at least `m_t+3`."

Reading: the slices adjacent to `T_j` are `Ω^{(t)}` with `t + 1 = j` or `t = j` (and `t ≤ P`). -/
def lem_good_windows.step_sides : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (j k t : ℕ), j ≤ τ.cP + 1 → k < τ.b →
    t ≤ τ.cP → (t + 1 = j ∨ t = j) →
      (τ.layout.window j k).2 ≤ τ.m t ∨ τ.m t + 3 ≤ (τ.layout.window j k).1

open Classical in
/-- Proof of `lem:good-windows` (lines 7503-7504): "If a window of the stretch does not lie on the expected
side of `Ω^{(t)}`, then it contains a cluster counted in (S1) in the first case, and in (S2) in the
second. Since each of these conditions allows at most `2r` such clusters and the windows are disjoint, we
conclude that each adjacent slice excludes at most `2r` windows."

Formalization: among the `b` windows of `T_j`, at most `2r` are not inside `Bef(Ω^{(j-1)})` (if
`j ≥ 1`), and at most `2r` are not outside `Bef(Ω^{(j)})` (if `j ≤ P`). -/
def lem_good_windows.step_excluded : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (j : ℕ), j ≤ τ.cP + 1 →
    (1 ≤ j → ((Finset.range τ.b).filter
        (fun k => ¬ τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl (j - 1)))).card ≤ 2 * τ.r) ∧
    (j ≤ τ.cP → ((Finset.range τ.b).filter
        (fun k => ¬ Disjoint (τ.partV (τ.layout.window j k)) (τ.Bef (τ.sl j)))).card ≤ 2 * τ.r)

open Classical in
/-- Proof of `lem:good-windows` (line 7505): "Hence, at least `b-4r = 4m₁` windows of the stretch are
good." Formalization: if each adjacent slice excludes at most `2r` windows (the conclusion of
`step_excluded`), then `b ≤ (number of good windows) + 4r`, and `b = 4r + 4m₁` (`b - 4r = 4m₁` without
truncated subtraction). -/
def lem_good_windows.step_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (j : ℕ), j ≤ τ.cP + 1 →
    (1 ≤ j → ((Finset.range τ.b).filter
        (fun k => ¬ τ.partV (τ.layout.window j k) ⊆ τ.Bef (τ.sl (j - 1)))).card ≤ 2 * τ.r) →
    (j ≤ τ.cP → ((Finset.range τ.b).filter
        (fun k => ¬ Disjoint (τ.partV (τ.layout.window j k)) (τ.Bef (τ.sl j)))).card ≤ 2 * τ.r) →
    τ.b ≤ τ.numGood j + 4 * τ.r ∧ τ.b = 4 * τ.r + 4 * τ.cM1

/-- Lines 7508-7509: "By `lem:good-windows`, and since `4m₁ ≥ 1`, we can fix good windows `W₀ ⊆ T₀` and
`W^∘ ⊆ T_{P+1}`." Formalization: `4m₁ ≥ 1`, and every setting with slices extends to a setting with the
two good windows (`Stage2Slab`). -/
def sec_stage2_slab.fix_end_windows : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V),
    1 ≤ 4 * τ.cM1 ∧ ∃ τ' : Stage2Slab V, τ'.toStage2Slices = τ

/-- Line 7510: "Note that `h₀ ≥ 6w` by (eq:stage2-more), and so the first `6w` bands of both windows
exist." Formalization: `6w ≤ h₀`, so the band indices `p ∈ [1, 6w]` are band indices `p ∈ [h₀]`. -/
def sec_stage2_slab.bands_exist : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    6 * σ.w ≤ σ.cH0 ∧ Finset.Icc 1 (6 * σ.w) ⊆ Finset.Icc 1 σ.cH0

/-! ## The slab (`def:slab`, lines 7512-7538) -/

/-- `def:slab` (i) (line 7520): "The slab is the vertex set `Slab = Bef(Ω^*) ∖ Bef(Ω^∘) ⊆ V(Γ)`." The
inclusion. -/
def def_slab.subset_Gamma : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), τ.slab ⊆ τ.Gamma.verts

/-- `def:slab` (iv) (line 7530): "Let `𝓕_ret` be the linkage of retained forward paths." The retained
forward paths form a linkage (of `D₀`, in which `𝓕` is a linkage). Reading of the bare word "linkage":
here a linkage of `D₀`, the digraph in which the forward paths `𝓕` are given; `lem_ordered_middle.om_linkages`
states its linkages as linkages of `D`. Both readings hold, since a linkage of `D₀ ⊆ D` is a linkage of
`D`, and the choice affects no later statement. -/
def def_slab.Fret_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), IsLinkage τ.D0 τ.Fret

/-- Line 7535: "By (eq:stage2-nested), we have `Ω^∘ ⊆ Ω^*`, and hence `Bef(Ω^∘) ⊆ Bef(Ω^*)`." -/
def sec_stage2_slab.slab_nested : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), τ.Ωc ⊆ τ.Ωs ∧ τ.Bef τ.Ωc ⊆ τ.Bef τ.Ωs

/-! ## `lem:ordered-middle` (lines 7567-7630) -/

open Classical in
/-- `lem:ordered-middle` (i) (`item:om-rows`, line 7570): "There is a cycle, or fewer than
`3w(P+2)+36w²` rows are not good." -/
def lem_ordered_middle.om_rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    τ.HasCycle ∨
      (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card < 3 * τ.w * (τ.cP + 2) + 36 * τ.w ^ 2

/-- `lem:ordered-middle` (ii) (`item:om-order`, lines 7571-7572): "Let `a` be a good row, and let
`0 ≤ t < t' ≤ P+1`. Then every vertex of `a` that lies in a good window of `T_{t'}` precedes on `a` every
vertex of `a` that lies in a good window of `T_t`." ("Precedes" is strict, `Precedes`.) -/
def lem_ordered_middle.om_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), ∀ a ∈ τ.goodRows, ∀ t t' : ℕ, t < t' →
    t' ≤ τ.cP + 1 → ∀ k k' : ℕ, τ.IsGoodWindow t' k' → τ.IsGoodWindow t k →
      ∀ u ∈ a, ∀ v ∈ a, τ.LiesIn u (τ.layout.window t' k') → τ.LiesIn v (τ.layout.window t k) →
        Precedes a u v

/-- `lem:ordered-middle` (iii) (`item:om-slab`, lines 7573-7575): "For every good window `W` of a middle
stretch, `V(D₀[W]) ⊆ Slab`. Moreover, `V(D₀[W₀]) ∩ Bef(Ω^*) = ∅` and `V(D₀[W^∘]) ⊆ Bef(Ω^∘)`. In
particular, `D₀[W₀]` and `D₀[W^∘]` have no vertex in `Slab`." (Middle stretches: `T_1, …, T_P`.) -/
def lem_ordered_middle.om_slab : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ j k : ℕ, 1 ≤ j → j ≤ τ.cP → τ.IsGoodWindow j k → τ.partV (τ.layout.window j k) ⊆ τ.slab) ∧
    Disjoint (τ.partV τ.W0) (τ.Bef τ.Ωs) ∧ τ.partV τ.Wc ⊆ τ.Bef τ.Ωc ∧
    Disjoint (τ.partV τ.W0) τ.slab ∧ Disjoint (τ.partV τ.Wc) τ.slab

/-- `lem:ordered-middle` (iv) (`item:om-row`, lines 7576-7578): "For every good row `a`, the subgraph
`a^-` is a non-empty subpath of `a` with `V(a^-) = V(a) ∩ Slab`. Every vertex of `a` in `Bef(Ω^∘)` precedes
every vertex of `a^-`, and every vertex of `a` outside `Bef(Ω^*)` comes after every vertex of `a^-`. In
particular, the vertices of `a` that lie in `W^∘` precede, and those that lie in `W₀` come after, every
vertex of `a^-`."

Formalization: the paper's `a^-` is the induced subgraph `(listGraph a).induce Slab` (`def:slab` (iii));
"is a non-empty subpath of `a`" is: the list `slabSub a` of the vertices of `a` in `Slab` is non-empty, is
a subpath of `a` (`IsSubpath`), and forms exactly that induced subgraph. "Lie in `W`" is `LiesIn`. -/
def lem_ordered_middle.om_row : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), ∀ a ∈ τ.goodRows,
    (τ.slabSub a ≠ [] ∧ IsSubpath a (τ.slabSub a) ∧
      listGraph (τ.slabSub a) = (listGraph a).induce τ.slab ∧
      (τ.slabSub a).toFinset = a.toFinset ∩ τ.slab) ∧
    (∀ u ∈ a, u ∈ τ.Bef τ.Ωc → ∀ v ∈ τ.slabSub a, Precedes a u v) ∧
    (∀ u ∈ a, u ∉ τ.Bef τ.Ωs → ∀ v ∈ τ.slabSub a, Precedes a v u) ∧
    (∀ u ∈ a, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub a, Precedes a u v) ∧
    (∀ u ∈ a, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub a, Precedes a v u)

/-- `lem:ordered-middle` (v) (`item:om-forward`, lines 7579-7581): "For every retained forward path `F`,
the subgraph `F^+` is a non-empty subpath of `F` with `V(F^+) = V(F) ∩ Slab`. Every vertex of `F` outside
`Bef(Ω^*)` precedes every vertex of `F^+`, and every vertex of `F` in `Bef(Ω^∘)` comes after every vertex
of `F^+`. In particular, the vertices of `F` that lie in `W₀` precede, and those that lie in `W^∘` come
after, every vertex of `F^+`." (Formalization as in `om_row`.) -/
def lem_ordered_middle.om_forward : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), ∀ F ∈ τ.Fret,
    (τ.slabSub F ≠ [] ∧ IsSubpath F (τ.slabSub F) ∧
      listGraph (τ.slabSub F) = (listGraph F).induce τ.slab ∧
      (τ.slabSub F).toFinset = F.toFinset ∩ τ.slab) ∧
    (∀ u ∈ F, u ∉ τ.Bef τ.Ωs → ∀ v ∈ τ.slabSub F, Precedes F u v) ∧
    (∀ u ∈ F, u ∈ τ.Bef τ.Ωc → ∀ v ∈ τ.slabSub F, Precedes F v u) ∧
    (∀ u ∈ F, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub F, Precedes F u v) ∧
    (∀ u ∈ F, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub F, Precedes F v u)

/-- `lem:ordered-middle` (vi) (`item:om-linkages`, lines 7582-7583): "The set `𝓒^-` is a linkage of order
`|𝓒|`, and the map `a ↦ a^-` is a bijection from `𝓒` to `𝓒^-`. The set `𝓥` is a linkage of order at least
`h-4r ≥ γr`, and the map `F ↦ F^+` is a bijection from `𝓕_ret` to `𝓥`."

Formalization: linkages of `D`; the maps are onto by the definitions `𝓒^- = image`, `𝓥 = image`, so
"bijection" is injectivity on `𝓒` and on `𝓕_ret`; `h = w₂'`, `r = r₂` (the natural number `|𝓡₀|`), `γ`,
and `h - 4r` are real numbers. -/
def lem_ordered_middle.om_linkages : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    IsLinkage τ.D τ.Cminus ∧ τ.Cminus.card = τ.goodRows.card ∧
    Set.InjOn τ.slabSub (τ.goodRows : Set (List V)) ∧
    IsLinkage τ.D τ.Vcal ∧ closingW2 τ.w τ.ℓ - 4 * (τ.r : ℝ) ≤ (τ.Vcal.card : ℝ) ∧
    closingGamma τ.w τ.ℓ * τ.r ≤ closingW2 τ.w τ.ℓ - 4 * (τ.r : ℝ) ∧
    Set.InjOn τ.slabSub (τ.Fret : Set (List V))

/-! ### Proof of `lem:ordered-middle` (i) -/

open Classical in
/-- Proof of `lem:ordered-middle` (i) (lines 7589-7590): "We may assume that there is no cycle. Then, by
`lem:close-rows` (a), which applies to every band by (eq:stage2-layout), each band is missed by fewer than
`w₀` rows." ("Missed": the row does not meet the band, `MeetsIv`.) -/
def lem_ordered_middle.om_rows.step_bands : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), ¬ τ.HasCycle →
    ∀ t ≤ τ.cP + 1, ∀ k < τ.b, ∀ p ∈ Finset.Icc 1 τ.cH0,
      (τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.layout.band t k p))).card < τ.w0

open Classical in
/-- Proof of `lem:ordered-middle` (i) (lines 7592-7594): "Since `P ≥ 1`, there is a middle stretch, and
it contains a good window by `lem:good-windows`. We choose a band of such a window. By `def:good-window`
and (eq:stage2-nested), this band lies in `Slab`, and so fewer than `w₀` rows miss `Slab`." (Under the
assumption of `step_bands`: there is no cycle.) -/
def lem_ordered_middle.om_rows.step_slab : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), ¬ τ.HasCycle →
    (τ.R.filter (fun a => ∀ v ∈ a, v ∉ τ.slab)).card < τ.w0

open Classical in
/-- Proof of `lem:ordered-middle` (i) (lines 7595-7598): "By the union bound over the `P+1` slices, the
`12w` bands `B^0_p` and `B^∘_p` with `p ≤ 6w`, and the slab, we conclude that the number of rows that are
not good is at most `(P+12w+2)(w₀-1)`". Formalization: if fewer than `w₀` rows fail each of these
`P + 12w + 2` conditions, then at most `(P+12w+2)(w₀-1)` rows are not good. -/
def lem_ordered_middle.om_rows.step_union : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ t ≤ τ.cP, (τ.nonSimple (τ.sl t)).card < τ.w0) →
    (∀ p ∈ Finset.Icc 1 (6 * τ.w),
      (τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.B0 p))).card < τ.w0 ∧
      (τ.R.filter (fun a => ¬ τ.MeetsIv a (τ.Bc p))).card < τ.w0) →
    (τ.R.filter (fun a => ∀ v ∈ a, v ∉ τ.slab)).card < τ.w0 →
    (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card ≤ (τ.cP + 12 * τ.w + 2) * (τ.w0 - 1)

/-- Proof of `lem:ordered-middle` (i) (lines 7597-7599): "`(P+12w+2)(w₀-1) < 3w(P+2)+36w²`, where the
inequality holds since `w₀ = 3w`." For the parameters `P`, `w₀` of `def:closing-params` (`w₀ - 1` in `ℕ`
is exact since `w₀ = 3w ≥ 3`). -/
def lem_ordered_middle.om_rows.step_union_arith : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    (closingP w ℓ + 12 * w + 2) * (closingW0 w - 1) < 3 * w * (closingP w ℓ + 2) + 36 * w ^ 2

/-! ### Proof of `lem:ordered-middle` (ii) -/

/-- Proof of `lem:ordered-middle` (ii) (line 7603): "By `def:good-window` and (eq:stage2-nested), the
vertices in good windows of `T_{t'}` lie in `Bef(Ω^{(t)})`, whereas those in good windows of `T_t` lie
outside it." (For `0 ≤ t < t' ≤ P+1`.) -/
def lem_ordered_middle.om_order.step_sides : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slices V) (t t' : ℕ), t < t' → t' ≤ τ.cP + 1 →
    (∀ k', τ.IsGoodWindow t' k' → τ.partV (τ.layout.window t' k') ⊆ τ.Bef (τ.sl t)) ∧
    (∀ k, τ.IsGoodWindow t k → Disjoint (τ.partV (τ.layout.window t k)) (τ.Bef (τ.sl t)))

/-- Proof of `lem:ordered-middle` (ii) (line 7604): "As a good row, `a` is simple at `Ω^{(t)}`, and so we
obtain from `lem:order-at-cut` (ii) that the vertices of `a` in `Bef(Ω^{(t)})` form a prefix of `a`."
(For `t ≤ P`; prefixes as in Section 3.1, `IsPrefixSet`.) -/
def lem_ordered_middle.om_order.step_prefix : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), ∀ a ∈ τ.goodRows, ∀ t ≤ τ.cP,
    IsPrefixSet a (a.toFinset ∩ τ.Bef (τ.sl t))

/-! ### Proof of `lem:ordered-middle` (iv) and (v) -/

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7613-7615): "We prove both items together, reading a
good row in its own direction and a retained forward path in the reverse direction. In both cases, the
vertices of the path in `Bef(Ω^*)` and those in `Bef(Ω^∘)` form two nested prefixes, by
`lem:order-at-cut` (ii) for the row and by `lem:order-at-cut` (i) for the forward path. For the forward
path, we use here that the slices are closed and that the path avoids both exceptional sets, since it is
retained."

Formalization: for a good row, two prefixes (`IsPrefixSet`) with the second contained in the first; for
a retained forward path, read in the reverse direction, prefixes of the reversed path, that is, suffixes
(`IsSuffixSet`) of the path. -/
def lem_ordered_middle.om_row_forward.step_prefixes : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ a ∈ τ.goodRows, IsPrefixSet a (a.toFinset ∩ τ.Bef τ.Ωs) ∧
      IsPrefixSet a (a.toFinset ∩ τ.Bef τ.Ωc) ∧ a.toFinset ∩ τ.Bef τ.Ωc ⊆ a.toFinset ∩ τ.Bef τ.Ωs) ∧
    (∀ F ∈ τ.Fret, IsSuffixSet F (F.toFinset ∩ τ.Bef τ.Ωs) ∧
      IsSuffixSet F (F.toFinset ∩ τ.Bef τ.Ωc) ∧ F.toFinset ∩ τ.Bef τ.Ωc ⊆ F.toFinset ∩ τ.Bef τ.Ωs)

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7616-7618): "The row meets `Slab` because it is good.
The forward path meets every cluster of a good window of a middle stretch by (eq:stage2-forward), and so
it also meets `Slab`, by (iii). In both cases, we obtain a vertex of the path in `Slab`, which belongs to
the first prefix but not to the second one." -/
def lem_ordered_middle.om_row_forward.step_meets_slab : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ a ∈ τ.goodRows, ∃ v ∈ a, v ∈ τ.Bef τ.Ωs ∧ v ∉ τ.Bef τ.Ωc) ∧
    (∀ F ∈ τ.Fret, ∃ v ∈ F, v ∈ τ.Bef τ.Ωs ∧ v ∉ τ.Bef τ.Ωc)

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7619-7620): "Thus, the second prefix is properly
contained in the first one, and their difference is a non-empty interval of the path, by `obs:prefix`
(ii). Since this difference induces `a^-` or `F^+`, we conclude that `a^-` and `F^+` are non-empty
subpaths with the required vertex sets." (Formalization of "non-empty subpath" as in `om_row`.) -/
def lem_ordered_middle.om_row_forward.step_interval : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ a ∈ τ.goodRows, τ.slabSub a ≠ [] ∧ IsSubpath a (τ.slabSub a) ∧
      listGraph (τ.slabSub a) = (listGraph a).induce τ.slab ∧
      (τ.slabSub a).toFinset = a.toFinset ∩ τ.slab) ∧
    (∀ F ∈ τ.Fret, τ.slabSub F ≠ [] ∧ IsSubpath F (τ.slabSub F) ∧
      listGraph (τ.slabSub F) = (listGraph F).induce τ.slab ∧
      (τ.slabSub F).toFinset = F.toFinset ∩ τ.slab)

/-- Proof of `lem:ordered-middle` (iv), (v) (lines 7621-7623): "The smaller prefix precedes this interval,
and the complement of the larger prefix follows it. These are the required order statements, where the
order is reversed for `F`. Finally, the assertions about `W₀` and `W^∘` follow from these order statements
and (iii)." -/
def lem_ordered_middle.om_row_forward.step_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ a ∈ τ.goodRows,
      (∀ u ∈ a, u ∈ τ.Bef τ.Ωc → ∀ v ∈ τ.slabSub a, Precedes a u v) ∧
      (∀ u ∈ a, u ∉ τ.Bef τ.Ωs → ∀ v ∈ τ.slabSub a, Precedes a v u) ∧
      (∀ u ∈ a, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub a, Precedes a u v) ∧
      (∀ u ∈ a, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub a, Precedes a v u)) ∧
    (∀ F ∈ τ.Fret,
      (∀ u ∈ F, u ∉ τ.Bef τ.Ωs → ∀ v ∈ τ.slabSub F, Precedes F u v) ∧
      (∀ u ∈ F, u ∈ τ.Bef τ.Ωc → ∀ v ∈ τ.slabSub F, Precedes F v u) ∧
      (∀ u ∈ F, τ.LiesIn u τ.W0 → ∀ v ∈ τ.slabSub F, Precedes F u v) ∧
      (∀ u ∈ F, τ.LiesIn u τ.Wc → ∀ v ∈ τ.slabSub F, Precedes F v u))

/-! ### Proof of `lem:ordered-middle` (vi) -/

/-- Proof of `lem:ordered-middle` (vi) (lines 7626-7627): "By (iv) and (v), the slab subpaths are
non-empty. Since non-empty subpaths of disjoint paths are disjoint and distinct, `𝓒^-` and `𝓥` are
linkages, and both maps are bijections." -/
def lem_ordered_middle.om_linkages.step_linkages : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    IsLinkage τ.D τ.Cminus ∧ Set.InjOn τ.slabSub (τ.goodRows : Set (List V)) ∧
    IsLinkage τ.D τ.Vcal ∧ Set.InjOn τ.slabSub (τ.Fret : Set (List V))

/-- Proof of `lem:ordered-middle` (vi) (lines 7628-7629): "By the definition of a slice, the two
exceptional sets together have at most `4r` vertices, and each of these vertices lies on at most one
forward path. Thus, at least `h-4r` forward paths are retained". (`h = w₂'` real.) -/
def lem_ordered_middle.om_linkages.step_retained : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (τ.Xs τ.Ωs ∪ τ.Xs τ.Ωc).card ≤ 4 * τ.r ∧
    closingW2 τ.w τ.ℓ - 4 * (τ.r : ℝ) ≤ (τ.Fret.card : ℝ)

/-- Caption of `fig:stage2-return` (line 7904): "Good rows meet `W^∘` before `W₀`, and retained
forward paths meet `W₀` before `W^∘`." Formalization: on a good row, every vertex that lies in `W^∘`
precedes every vertex that lies in `W₀`; on a retained forward path, every vertex that lies in `W₀`
precedes every vertex that lies in `W^∘`. (The other sentences of the caption describe the walk
`Λ_j` of the proof of `thm:closing`; see `thm_closing.step_walks`.) -/
def fig_stage2_return.order : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (∀ a ∈ τ.goodRows, ∀ u ∈ a, ∀ v ∈ a, τ.LiesIn u τ.Wc → τ.LiesIn v τ.W0 → Precedes a u v) ∧
    (∀ F ∈ τ.Fret, ∀ u ∈ F, ∀ v ∈ F, τ.LiesIn u τ.W0 → τ.LiesIn v τ.Wc → Precedes F u v)

/-! ## Holes: `thm:hole` (lines 7639-7845) -/

/-- `thm:hole` (lines 7639-7646): "Let `𝓛 ⊆ 𝓥` and `𝓡₂ ⊆ 𝓒` each have size `n₁`, and let
`𝓡₂^- = {a^- | a ∈ 𝓡₂}` be the set of the slab subpaths of the rows in `𝓡₂` (see `def:slab`). Suppose that
`V(𝓛) ∩ V(𝓡₂^-) = ∅`. We call such a pair `(𝓛,𝓡₂)` a hole. Then `D̄` contains a path of well-linked sets
`(𝓢'',𝓟'')` of width `w₀` and length `ℓ-1`, with clusters `S''₁, …, S''_ℓ`, whose vertices all lie in
`Slab` and that is entered along one of the linkages `𝓛` and `𝓡₂^-` and missed by the other (see
`def:entered`)."

Readings: stated in the setting of the section (with the slices and `W₀`, `W^∘`, `Stage2Slab`); the
clusters are `p.S 1, …, p.S ℓ` (`IsWLPath … 1 ℓ`, length `ℓ-1`); "whose vertices all lie in `Slab`" is
`V(D(𝓢'',𝓟'')) ⊆ Slab`; "entered along one ... and missed by the other" is the disjunction of the two
orders (`IsEnteredMissed`). -/
def thm_hole : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    ∃ p : WLData V, IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧ (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
      (IsEnteredMissed p τ.w0 1 τ.ℓ Lc (τ.slabSubs R2) ∨
        IsEnteredMissed p τ.w0 1 τ.ℓ (τ.slabSubs R2) Lc)

/-- Proof of `thm:hole` (line 7651): "The two linkages `𝓛` and `𝓡₂^-` are disjoint and have order
`n₁ = 4w₀h₀`." -/
def thm_hole.step_families : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    IsLinkage τ.D Lc ∧ IsLinkage τ.D (τ.slabSubs R2) ∧
    Disjoint (linkVerts Lc) (linkVerts (τ.slabSubs R2)) ∧ Lc.card = τ.cN1 ∧
    (τ.slabSubs R2).card = τ.cN1 ∧ τ.cN1 = 4 * τ.w0 * τ.cH0

/-- Proof of `thm:hole` (lines 7652-7654): "Every good window `W` of a middle stretch lies in `Slab`, by
`lem:ordered-middle` (iii). Moreover, every path of `𝓛` meets every cluster of `W`. Indeed, every forward
path meets every cluster by (eq:stage2-forward), and `V(F^+) = V(F) ∩ Slab` for every retained forward
path `F` (see `def:slab`)." ("Cluster of `W`": `S_i` with `i ∈ W`.) -/
def thm_hole.step_lines_meet_clusters : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    ∀ j k : ℕ, 1 ≤ j → j ≤ τ.cP → τ.IsGoodWindow j k →
      τ.partV (τ.layout.window j k) ⊆ τ.slab ∧
      ∀ x ∈ Lc, ∀ i ∈ ivSet (τ.layout.window j k), ∃ v ∈ x, v ∈ (τ.nf.S i).verts

/-- Proof of `thm:hole` (lines 7657-7659): "We choose `4m₁` good windows in each middle stretch, which is
possible by `lem:good-windows`, and we fix distinct paths `F₁^+, …, F_{h₀}^+ ∈ 𝓛`. In each chosen window
`W`, we choose a vertex `u_p ∈ V(F_p^+)` in its `p`-th band, for each `p ∈ [h₀]`. By (eq:stage2-bands), we
have `f(u_{p+1}) ≥ f(u_p)+2` for `p ∈ [h₀-1]`, and so `lem:spaced-path` gives us a path `Q_W ⊆ D₀[W]`
through these vertices in order."

Formalization: for distinct `F_p^+ = Fs p ∈ 𝓛` (`p ∈ [h₀]`) and every good window `W` of a middle stretch,
there are `u_p ∈ V(F_p^+)` lying in the `p`-th band of `W`, with `f(u_p) + 2 ≤ f(u_{p+1})`, and a path
`Q_W` of `D₀[W]` that contains them and passes through them in order. (The choice of `4m₁` good windows
is `lem:good-windows`.) -/
def thm_hole.step_choose : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    ∀ Fs : ℕ → List V, (∀ p ∈ Finset.Icc 1 τ.cH0, Fs p ∈ Lc) →
      Set.InjOn Fs (Finset.Icc 1 τ.cH0 : Set ℕ) →
    ∀ j k : ℕ, 1 ≤ j → j ≤ τ.cP → τ.IsGoodWindow j k →
      ∃ u : ℕ → V, (∀ p ∈ Finset.Icc 1 τ.cH0, u p ∈ Fs p ∧ τ.LiesIn (u p) (τ.layout.band j k p)) ∧
        (∀ p, 1 ≤ p → p + 1 ≤ τ.cH0 → τ.f (u p) + 2 ≤ τ.f (u (p + 1))) ∧
        ∃ Q : List V, IsPath (τ.D0On (τ.layout.window j k)) Q ∧
          (∀ p ∈ Finset.Icc 1 τ.cH0, u p ∈ Q) ∧
          ∀ p ∈ Finset.Icc 1 τ.cH0, ∀ p' ∈ Finset.Icc 1 τ.cH0, p < p' → Precedes Q (u p) (u p')

/-- Proof of `thm:hole` (lines 7660-7663): "We follow `Q_W` up to the first vertex at which it has met
`h₀` paths of one of the families `𝓛` and `𝓡₂^-`, and we call this initial subpath the sweep `C_W`. This
vertex exists, since `Q_W` meets the chosen `h₀` paths of `𝓛`. As every vertex lies on at most one path of
the two families together, exactly one family reaches `h₀` paths at this vertex, and the sweep meets fewer
than `h₀` paths of the other family."

Formalization: for every list `Q` that meets at least `h₀` paths of `𝓛`, the sweep `C = sweep 𝓛 𝓡₂^- h₀ Q`
is a non-empty initial segment of `Q`, and either it meets exactly `h₀` paths of `𝓛` and fewer than `h₀`
of `𝓡₂^-`, or the reverse. -/
def thm_hole.step_sweep : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    ∀ Q : List V, τ.cH0 ≤ numMet Lc Q →
      sweep Lc (τ.slabSubs R2) τ.cH0 Q <+: Q ∧ sweep Lc (τ.slabSubs R2) τ.cH0 Q ≠ [] ∧
      ((numMet Lc (sweep Lc (τ.slabSubs R2) τ.cH0 Q) = τ.cH0 ∧
          numMet (τ.slabSubs R2) (sweep Lc (τ.slabSubs R2) τ.cH0 Q) < τ.cH0) ∨
        (numMet (τ.slabSubs R2) (sweep Lc (τ.slabSubs R2) τ.cH0 Q) = τ.cH0 ∧
          numMet Lc (sweep Lc (τ.slabSubs R2) τ.cH0 Q) < τ.cH0))

/-- Proof of `thm:hole` (line 7661): "This vertex exists, since `Q_W` meets the chosen `h₀` paths of
`𝓛`."

Formalization: for distinct paths `F_p^+ = Fs p ∈ 𝓛` (`p ∈ [h₀]`) and a list `Q` that contains a vertex
`u_p` of `F_p^+` for each `p` (as the path `Q_W` of `step_choose` does), `Q` meets at least `h₀` paths of
`𝓛`. This is the hypothesis of `step_sweep`, under which the vertex at which the sweep ends exists (the
sweep is a non-empty initial segment of `Q` that meets `h₀` paths of one family). -/
def thm_hole.step_sweep_exists : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    ∀ Fs : ℕ → List V, (∀ p ∈ Finset.Icc 1 τ.cH0, Fs p ∈ Lc) →
      Set.InjOn Fs (Finset.Icc 1 τ.cH0 : Set ℕ) →
    ∀ (Q : List V) (u : ℕ → V), (∀ p ∈ Finset.Icc 1 τ.cH0, u p ∈ Fs p ∧ u p ∈ Q) →
      τ.cH0 ≤ numMet Lc Q

/-- Proof of `thm:hole` (line 7664): "All sweeps lie in `Slab`, and sweeps of distinct windows are
disjoint." Formalization: for paths `Q_W` of `D₀[W]` (`W` a good window of a middle stretch), every vertex
of the sweep of `Q_W` lies in `Slab`, and the sweeps of paths of `D₀[W]` and `D₀[W']` for distinct good
windows `W ≠ W'` are disjoint. -/
def thm_hole.step_sweeps_slab_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    (∀ j k : ℕ, 1 ≤ j → j ≤ τ.cP → τ.IsGoodWindow j k →
      ∀ Q, IsPath (τ.D0On (τ.layout.window j k)) Q →
        ∀ v ∈ sweep Lc (τ.slabSubs R2) τ.cH0 Q, v ∈ τ.slab) ∧
    (∀ j k j' k' : ℕ, τ.IsGoodWindow j k → τ.IsGoodWindow j' k' → (j, k) ≠ (j', k') →
      ∀ Q Q', IsPath (τ.D0On (τ.layout.window j k)) Q → IsPath (τ.D0On (τ.layout.window j' k')) Q' →
        Disjoint (sweep Lc (τ.slabSubs R2) τ.cH0 Q).toFinset
          (sweep Lc (τ.slabSubs R2) τ.cH0 Q').toFinset)

/-- Caption of `fig:stage2-sweep` (lines 7693-7697): "A sweep in a good window `W` of a middle stretch
(here `h₀ = 4`). The path of `lem:spaced-path` (in black) passes through `u_p ∈ V(F_p^+)` in the band
`B_p` ... On its way, it may meet paths `a^-` of rows of `𝓡₂` (in red), which are disjoint from the paths
of `𝓛` (in blue). The sweep is the part of this path up to the first vertex at which the path has met
`h₀` paths of one of the two families. The drawn sweep meets all four paths `F_p^+` and at most three
paths `a^-`, and so it is of forward type."

Formalization on the drawn configuration (`figSweep`): the blue and red families are disjoint; the sweep
(with `h₀ = 4`) of the drawn path is the whole drawn path (it ends at `u₄`), meets all four blue paths and
at most three red paths (the caption's bound; with the reading of the drawing recorded at `figSweep.Q`,
where the crossings with the red paths are common vertices, it meets exactly three), and is of forward
type. -/
def fig_stage2_sweep.forward_type : Prop :=
  Disjoint (linkVerts figSweep.L) (linkVerts figSweep.R) ∧
  sweep figSweep.L figSweep.R 4 figSweep.Q = figSweep.Q ∧
  numMet figSweep.L figSweep.Q = 4 ∧ numMet figSweep.R figSweep.Q ≤ 3 ∧
  IsForwardType figSweep.L 4 (sweep figSweep.L figSweep.R 4 figSweep.Q)

/-- Proof of `thm:hole` (lines 7702-7704): "Each of the `P = 4K₂` middle stretches has `4m₁` sweeps, and so
at least `2m₁` of them have the same type. In each middle stretch, we keep `2m₁` sweeps of one such type,
and we call this type the type of the stretch. Since there are two types, at least `2K₂` middle stretches
have the same type, and we keep `2K₂` of them."

Formalization (pigeonhole, for the parameters of the section): for any assignment `typ t i` of a type
(`true` = forward) to the `i`-th sweep (`i < 4m₁`) of the middle stretch `T_t` (`t ∈ [1, P]`), there are a
type `b₀`, a set of `2K₂` middle stretches, and in each of them `2m₁` sweeps of type `b₀`. -/
def thm_hole.step_types : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ∀ typ : ℕ → ℕ → Bool,
    ∃ b₀ : Bool, ∃ T ⊆ Finset.Icc 1 (closingP w ℓ), T.card = 2 * closingK2 w ℓ ∧
      ∀ t ∈ T, ∃ S ⊆ Finset.range (4 * closingM1 w ℓ), S.card = 2 * closingM1 w ℓ ∧
        ∀ i ∈ S, typ t i = b₀

/-- Proof of `thm:hole` (lines 7705-7706): "If this common type is the forward type, then we let
`𝓛' = 𝓛` and `𝓩^* = 𝓡₂^-`, and otherwise we let `𝓛' = 𝓡₂^-` and `𝓩^* = 𝓛`. By the definition of the
sweeps and of their types, every sweep of this common type meets `h₀` paths of `𝓛'` and fewer than `h₀`
paths of `𝓩^*`."

Formalization: for a list `Q` that meets at least `h₀` paths of `𝓛` (so that its sweep `C` ends at the
first vertex at which it has met `h₀` paths of one family, `step_sweep`) and a type `fwd` (`true` is the
forward type), if `C` is of type `fwd` (`IsForwardType 𝓛 h₀ C` holds iff `fwd = true`), then `C` meets
exactly `h₀` paths of `𝓛' = linesOf fwd 𝓛 𝓡₂` and fewer than `h₀` paths of `𝓩^* = missedOf fwd 𝓛 𝓡₂`.
("Meets `h₀` paths" is read as exactly `h₀`, as the sweep stops at the first vertex at which `h₀` paths
are met; the kept sweeps are recorded with this property in `Stage2Slab.IsKeptFamily`.) -/
def thm_hole.step_common_type : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)), τ.IsHole Lc R2 →
    ∀ (Q : List V) (fwd : Bool), τ.cH0 ≤ numMet Lc Q →
      (IsForwardType Lc τ.cH0 (sweep Lc (τ.slabSubs R2) τ.cH0 Q) ↔ fwd = true) →
      numMet (τ.linesOf fwd Lc R2) (sweep Lc (τ.slabSubs R2) τ.cH0 Q) = τ.cH0 ∧
        numMet (τ.missedOf fwd Lc R2) (sweep Lc (τ.slabSubs R2) τ.cH0 Q) < τ.cH0

/-- Proof of `thm:hole` (line 7707): "We partition `𝓩^*` into `4h₀` groups of `w₀` paths, which is
possible since `|𝓩^*| = n₁ = 4w₀h₀`." Formalization: a family of `n₁` paths has a map `grp` to the group
indices `[0, 4h₀)` whose fibres all have `w₀` elements. -/
def thm_hole.step_groups : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (Zs : Finset (List V)),
    Zs.card = closingN1 w ℓ →
    ∃ grp : List V → ℕ, (∀ z ∈ Zs, grp z < 4 * closingH0 w ℓ) ∧
      ∀ i < 4 * closingH0 w ℓ, (Zs.filter (fun z => grp z = i)).card = closingW0 w

/-- Proof of `thm:hole` (lines 7708-7710): "In each kept stretch, fewer than `2h₀` of these groups meet
more than `m₁` of its kept sweeps. Indeed, otherwise there are more than `2m₁h₀` pairs of a kept sweep and
a group that it meets. This is impossible, since there are `2m₁` kept sweeps and each of them meets fewer
than `h₀` paths of `𝓩^*`, and hence fewer than `h₀` groups."

Formalization: for a set `S` of `2m₁` sweeps each meeting fewer than `h₀` paths of `𝓩^*` (common vertex),
and any grouping `grp` of the paths of `𝓩^*` (group `i` meets a sweep `q` if one of its paths does), fewer
than `2h₀` of the group indices `i < 4h₀` meet more than `m₁` sweeps of `S`. -/
def thm_hole.step_few_groups_met : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (S Zs : Finset (List V))
    (grp : List V → ℕ),
    S.card = 2 * closingM1 w ℓ → (∀ q ∈ S, numMet Zs q < closingH0 w ℓ) →
    ((Finset.range (4 * closingH0 w ℓ)).filter (fun i => closingM1 w ℓ <
        (S.filter (fun q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card)).card < 2 * closingH0 w ℓ

/-- Proof of `thm:hole` (line 7711): "Thus, in each kept stretch, more than `2h₀` groups are each avoided
by at least `m₁` of its kept sweeps." (From the conclusion of `step_few_groups_met`, with `2m₁` sweeps.) -/
def thm_hole.step_many_avoided : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ∀ (V : Type) [DecidableEq V] (S Zs : Finset (List V))
    (grp : List V → ℕ),
    S.card = 2 * closingM1 w ℓ →
    ((Finset.range (4 * closingH0 w ℓ)).filter (fun i => closingM1 w ℓ <
        (S.filter (fun q => ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card)).card < 2 * closingH0 w ℓ →
    2 * closingH0 w ℓ < ((Finset.range (4 * closingH0 w ℓ)).filter (fun i => closingM1 w ℓ ≤
        (S.filter (fun q => ¬ ∃ z ∈ Zs, grp z = i ∧ ∃ v ∈ q, v ∈ z)).card)).card

/-- Proof of `thm:hole` (lines 7712-7713): "Since there are `2K₂` kept stretches and `4h₀` groups, by double
counting, one of the groups, which we call `𝓩`, is avoided in this way in more than `K₂` kept stretches.
We keep `K₂` of these stretches, and in each of them, we keep `m₁` sweeps that avoid `𝓩`."

Formalization (double counting): for a set `T` of `2K₂` stretches and a relation `avoid t i` ("group `i` is
avoided by at least `m₁` kept sweeps of `T_t`") holding for more than `2h₀` groups `i < 4h₀` in each
stretch, some group `i < 4h₀` is avoided in more than `K₂` stretches of `T`. (Keeping `K₂` of them and `m₁`
sweeps in each is a choice.) -/
def thm_hole.step_group_Z : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ → ∀ (T : Finset ℕ) (avoid : ℕ → ℕ → Bool),
    T.card = 2 * closingK2 w ℓ →
    (∀ t ∈ T, 2 * closingH0 w ℓ < ((Finset.range (4 * closingH0 w ℓ)).filter (fun i => avoid t i)).card) →
    ∃ i < 4 * closingH0 w ℓ, closingK2 w ℓ < (T.filter (fun t => avoid t i)).card

/-- Proof of `thm:hole` (lines 7716-7719): "We enumerate the kept stretches in increasing order of their
indices if `𝓛' = 𝓛`, and in decreasing order if `𝓛' = 𝓡₂^-`. Let `𝓠_k` be the set of the `m₁` sweeps
kept in the `k`-th kept stretch. Along every line, every vertex at which it meets `𝓠_k` precedes every
vertex at which it meets `𝓠_{k'}`, for `k < k'`. Indeed, this follows from the monotonicity of `f` on
forward paths (eq:stage2-monotone), or from `lem:ordered-middle` (ii) on good rows." -/
def thm_hole.step_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ x ∈ τ.linesOf fwd Lc R2, ∀ k ∈ Finset.Icc 1 τ.cK2, ∀ k' ∈ Finset.Icc 1 τ.cK2, k < k' →
        ∀ u ∈ x, u ∈ linkVerts (Qs k) → ∀ v ∈ x, v ∈ linkVerts (Qs k') → Precedes x u v

/-- Proof of `thm:hole` (lines 7720-7724): "For a line `x`, let `x[k]` be the subpath of `x` from its first
to its last vertex in `V(𝓠_k)`, or the empty subgraph if there is no such vertex, and let
`I_k = V(𝓠_k) ∪ ⋃_{x ∈ 𝓛'} V(x[k])`. By this common order, the non-empty pieces `x[k]` are disjoint and
ordered along `x`, and no piece meets a sweep kept in another stretch."

Formalization: for `k < k'`, every vertex of `x[k]` precedes every vertex of `x[k']` on `x` (hence the
pieces are disjoint), and for `k ≠ k'`, `x[k]` has no vertex in `V(𝓠_{k'})`. -/
def thm_hole.step_pieces : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ x ∈ τ.linesOf fwd Lc R2,
        (∀ k ∈ Finset.Icc 1 τ.cK2, ∀ k' ∈ Finset.Icc 1 τ.cK2, k < k' →
          ∀ u ∈ holePiece x (linkVerts (Qs k)), ∀ v ∈ holePiece x (linkVerts (Qs k')),
            Precedes x u v) ∧
        (∀ k ∈ Finset.Icc 1 τ.cK2, ∀ k' ∈ Finset.Icc 1 τ.cK2, k ≠ k' →
          Disjoint (holePiece x (linkVerts (Qs k))).toFinset (linkVerts (Qs k')))

/-- Proof of `thm:hole` (line 7725): "Since, moreover, the lines are pairwise disjoint, and so are the
sweeps of distinct stretches, the sets `I_k` are pairwise disjoint and `V(x) ∩ I_k = V(x[k])`." -/
def thm_hole.step_windows_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      (∀ k ∈ Finset.Icc 1 τ.cK2, ∀ k' ∈ Finset.Icc 1 τ.cK2, k ≠ k' →
        Disjoint (holeWebWindow (τ.linesOf fwd Lc R2) (Qs k))
          (holeWebWindow (τ.linesOf fwd Lc R2) (Qs k'))) ∧
      ∀ x ∈ τ.linesOf fwd Lc R2, ∀ k ∈ Finset.Icc 1 τ.cK2,
        x.toFinset ∩ holeWebWindow (τ.linesOf fwd Lc R2) (Qs k) =
          (holePiece x (linkVerts (Qs k))).toFinset

/-- Proof of `thm:hole` (line 7726): "Thus, `𝓛'`, the web windows `I_k`, and the sets `𝓠_k` of crossers
form a windowed web (see `def:windowed`, `fig:windowed`)." (A windowed web in `D`, with `K₂` windows.
The remark that follows, that a web window "need not be a window of the layout", asserts no property.) -/
def thm_hole.step_windowed_web : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      IsWindowedWeb τ.D (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs)

/-- Proof of `thm:hole` (lines 7827-7831): "Each `q ∈ 𝓠_k` meets `h₀` lines, and so there are `m₁h₀` pairs
of such a crosser and a line that it meets. By `lem:prune`, applied to the set of all lines, deleting the
first line of each rare pair that a crosser sees removes at most `(w₀-1)n₁²` of these pairs. By
(eq:stage2-hole-reserves), this is less than half of them, and so, by averaging over the crossers, each web
window has a chain `c^{(k)}` with more than `h₀/2` lines." (A chain of the windowed web, `def:chain`, with
window `k` and `|Y| > h₀/2`, written `h₀ < 2|Y|`.) -/
def thm_hole.step_pairs_prune : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ k ∈ Finset.Icc 1 τ.cK2, ∃ c : WebChain V,
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsChain τ.w0 c ∧ c.k = k ∧ τ.cH0 < 2 * c.Y.card

/-- Proof of `thm:hole` (lines 7832-7833): "We choose one such chain in each web window, and so each line
lies in at most one chosen chain of each web window. The sets of these chains are contained in the set of
the `n₁` lines, and the sum `Σ` of their sizes satisfies `Σ > K₂h₀/2`."

Formalization: for chains `c k` (`k ∈ [1,K₂]`) as in `step_pairs_prune`, the set `C` of these chains is an
input of `lem:levels` with `y' = n₁` (`IsLevelsInput`, which includes "each line lies in at most one chain
of each window"), it has `K₂` chains, and `K₂h₀/2 < Σ`. -/
def thm_hole.step_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ c : ℕ → WebChain V, (∀ k ∈ Finset.Icc 1 τ.cK2,
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsChain τ.w0 (c k) ∧ (c k).k = k ∧
          τ.cH0 < 2 * (c k).Y.card) →
      (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsLevelsInput τ.w0 ((Finset.Icc 1 τ.cK2).image c)
          (τ.linesOf fwd Lc R2) (τ.cN1 : ℝ) ∧
        ((Finset.Icc 1 τ.cK2).image c).card = τ.cK2 ∧
        (τ.cK2 : ℝ) * τ.cH0 / 2 < (WindowedWeb.chainSizeSum ((Finset.Icc 1 τ.cK2).image c) : ℝ)

/-- Proof of `thm:hole` (lines 7834-7837): "Moreover, by (eq:stage2-hole-reserves), we have
`K₂h₀/2 > 2Ln₁`, `(K₂h₀/2)² > 2w₀L²n₁K₂²`." (Real arithmetic, for the parameters of the section.) -/
def thm_hole.step_reserve_ineqs : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    2 * (closingL ℓ : ℝ) * closingN1 w ℓ < (closingK2 w ℓ : ℝ) * closingH0 w ℓ / 2 ∧
    2 * (closingW0 w : ℝ) * (closingL ℓ : ℝ) ^ 2 * closingN1 w ℓ * (closingK2 w ℓ : ℝ) ^ 2 <
      ((closingK2 w ℓ : ℝ) * closingH0 w ℓ / 2) ^ 2

/-- Proof of `thm:hole` (line 7838): "Hence, `Σ` satisfies both inequalities of `lem:levels` with `M = K₂`
and `y' = n₁`, and this lemma gives us a sequence of `L+1` states whose chains are among the chosen
ones." -/
def thm_hole.step_levels : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ C : Finset (WebChain V),
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsLevelsInput τ.w0 C (τ.linesOf fwd Lc R2)
          (τ.cN1 : ℝ) →
        C.card = τ.cK2 → (τ.cK2 : ℝ) * τ.cH0 / 2 < (WindowedWeb.chainSizeSum C : ℝ) →
        ∃ l : List (WebState V), l.length = τ.cL + 1 ∧
          (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSequence τ.w0 l ∧ ∀ st ∈ l, st.c ∈ C

/-- Proof of `thm:hole` (lines 7839-7840): "We apply the construction of `lem:seqpath` to this sequence and
obtain a path of well-linked sets `(𝓢'',𝓟'')` of width `w₀` and length `L-2 = ℓ-1`. By this lemma, the
union `D''` of this path lies in the union of the lines and the crossers, and hence in `D̄` and within
`Slab`."

Formalization: for every sequence `s 0, …, s L` and choice `U` as in the construction before
`lem:seqpath` (`IsSeqConstruction`), the path `seqPathData s U` (clusters `S''_1, …, S''_{L-1}`, and
`L - 1 = ℓ`) is a path of well-linked sets of width `w₀` in `D̄`, and its union lies in `Slab`. -/
def thm_hole.step_seqpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSeqConstruction τ.w0 τ.cL s U →
        IsWLPath τ.Dbar ((holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).seqPathData s U) τ.w0 1 τ.ℓ ∧
        (((holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).seqPathData s U).part 1 τ.ℓ).verts ⊆ τ.slab

/-- Proof of `thm:hole` (line 7841): "By `lem:seqpath` (ii), properties (D1) and (D2) hold for `𝓛'`." -/
def thm_hole.step_D1D2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSeqConstruction τ.w0 τ.cL s U →
        EnteredD1 ((holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).seqPathData s U) τ.w0 1 τ.ℓ
            (τ.linesOf fwd Lc R2) ∧
          EnteredD2 ((holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).seqPathData s U) 1 τ.ℓ
            (τ.linesOf fwd Lc R2)

/-- Proof of `thm:hole` (lines 7842-7843): "Every path of `𝓩` misses every crosser by construction, and it
misses every line because the two families of the hole are disjoint. Thus, these `w₀` paths miss `D''`,
and so (D3) holds for `𝓩^*`." -/
def thm_hole.step_D3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (Lc R2 : Finset (List V)) (fwd : Bool)
    (Z : Finset (List V)) (ts : ℕ → ℕ) (Qs : ℕ → Finset (List V)),
    τ.IsHole Lc R2 → τ.IsKeptFamily Lc R2 fwd Z ts Qs →
      ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
        (holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).IsSeqConstruction τ.w0 τ.cL s U →
        MissedD3 ((holeWeb (τ.linesOf fwd Lc R2) τ.cK2 Qs).seqPathData s U) τ.w0 1 τ.ℓ
          (τ.missedOf fwd Lc R2)

/-! ### The configuration of `fig:stage2-hole-web` (caption, lines 7811-7823) -/

/-- Caption of `fig:stage2-hole-web` (lines 7814-7815): "In the `k`-th kept stretch, the `m₁` kept sweeps
(black) form `𝓠_k`, and each of them ends, at its arrowhead, at the first vertex at which it has met `h₀`
lines (common vertices are dots)", with the sample values `m₁ = 2`, `h₀ = 3`, `K₂ = 3`. On the drawn
configuration (`figHoleWeb`): each `𝓠_k` has two sweeps, each meets exactly `3` drawn lines, and each is its
own sweep (with `h₀ = 3`, lines `𝓛'` and the drawn paths `𝓩`), that is, it ends at its third common vertex
with the lines. -/
def fig_stage2_hole_web.sweeps : Prop :=
  ∀ k ∈ Finset.Icc (1 : ℕ) 3, (figHoleWeb.Q k).card = 2 ∧ ∀ q ∈ figHoleWeb.Q k,
    numMet figHoleWeb.lines q = 3 ∧ sweep figHoleWeb.lines figHoleWeb.Z 3 q = q

/-- Caption of `fig:stage2-hole-web` (line 7816): "The kept stretches are enumerated in decreasing
order of their indices, and so, along every line, the meetings with `𝓠₁` precede those with `𝓠₂`, which
precede those with `𝓠₃`". On the drawn configuration. -/
def fig_stage2_hole_web.order : Prop :=
  ∀ x ∈ figHoleWeb.lines, ∀ k ∈ Finset.Icc (1 : ℕ) 3, ∀ k' ∈ Finset.Icc (1 : ℕ) 3, k < k' →
    ∀ u ∈ x, u ∈ linkVerts (figHoleWeb.Q k) → ∀ v ∈ x, v ∈ linkVerts (figHoleWeb.Q k') →
      Precedes x u v

/-- Caption of `fig:stage2-hole-web` (line 7817): "A piece may be empty, as `x[3]` is for the top line `x`,
and it may leave its stretch, as `x[2]` does." On the drawn configuration: `x[3]` is empty, and `x[2]` has
a vertex outside the box of the second kept stretch. -/
def fig_stage2_hole_web.pieces : Prop :=
  holePiece figHoleWeb.lineTop (linkVerts (figHoleWeb.Q 3)) = [] ∧
    ∃ v ∈ holePiece figHoleWeb.lineTop (linkVerts (figHoleWeb.Q 2)), ¬ figHoleWeb.inStretch2 v

/-- Caption of `fig:stage2-hole-web` (lines 7818-7822): "A path that is interrupted where it crosses a sweep
has no common vertex with it. Hence, the second line from the top misses the right sweep of `𝓠₂`, and the
paths of `𝓩` miss every kept sweep. As the paths of `𝓩` also miss the lines, they miss every web window
... Thus, (D3) holds for `𝓩^*`. The thin gray sweep, which meets a path of `𝓩`, is not kept." On the drawn
configuration: the second line has no vertex on the right sweep of `𝓠₂`; the drawn paths of `𝓩` have no
vertex on a kept sweep, on a line, or in a web window `I_k`; the gray sweep meets a path of `𝓩` and is not
a kept sweep. -/
def fig_stage2_hole_web.misses : Prop :=
  Disjoint figHoleWeb.line2.toFinset [(727, 320), (738, 300), (785, 100), (805, 0)].toFinset ∧
  (∀ z ∈ figHoleWeb.Z, ∀ k ∈ Finset.Icc (1 : ℕ) 3, Disjoint z.toFinset (linkVerts (figHoleWeb.Q k))) ∧
  (∀ z ∈ figHoleWeb.Z, Disjoint z.toFinset (linkVerts figHoleWeb.lines)) ∧
  (∀ z ∈ figHoleWeb.Z, ∀ k ∈ Finset.Icc (1 : ℕ) 3,
    Disjoint z.toFinset (holeWebWindow figHoleWeb.lines (figHoleWeb.Q k))) ∧
  (∃ z ∈ figHoleWeb.Z, ∃ v ∈ figHoleWeb.graySweep, v ∈ z) ∧
  ∀ k ∈ Finset.Icc (1 : ℕ) 3, figHoleWeb.graySweep ∉ figHoleWeb.Q k

/-! ## Proof of `thm:closing` (lines 7910-7995) -/

/-- Proof of `thm:closing` (lines 7911-7913): "We work in the setting of `sec:stage2-params`, with the
constructions of the subsequent subsections. We may assume that no earlier lemma has provided a cycle,
since otherwise `thm:closing` is proved. In particular, the slices are fixed".

Formalization: every setting (`Stage2Setting`) has a cycle or extends to the full setting of the slab
(normalized base path, forward paths, rows, chain of cuts, nested slices and the good windows `W₀`, `W^∘`;
`Stage2Slab`). The constructions are those of `sec:stage2-base`, `sec:stage2-linkages`,
`sec:stage2-cuts` (with `lem:normalize`, `lem:reroute-exists`, `lem:chain-of-cuts`), `eq:stage2-nested`
and line 7508. -/
def thm_closing.step_setting : Prop :=
  ∀ (V : Type) [DecidableEq V] (σ : Stage2Setting V),
    σ.HasCycle ∨ ∃ τ : Stage2Slab V, τ.toStage2Setting = σ

open Classical in
/-- `clm:stage2-step1` (lines 7916-7918): "`D̄` contains a path of well-linked sets `(𝓢'',𝓟'')` of width `w₀`
and length `ℓ-1`, with clusters `S''₁, …, S''_ℓ`, whose vertices all lie in `Slab`, and that is entered
along `𝓒` and missed by `𝓕_ret`, or entered along `𝓕_ret` and missed by `𝓒`."

Reading: the claim is made under the assumption of line 7911 ("no earlier lemma has provided a cycle"),
which the proof uses through "the bound on the number of rows that are not good" (line 7921), the second
alternative of `lem:ordered-middle` (i); that bound is the hypothesis. -/
def clm_stage2_step1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card < 3 * τ.w * (τ.cP + 2) + 36 * τ.w ^ 2 →
    ∃ p : WLData V, IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧ (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
      (IsEnteredMissed p τ.w0 1 τ.ℓ τ.goodRows τ.Fret ∨
        IsEnteredMissed p τ.w0 1 τ.ℓ τ.Fret τ.goodRows)

open Classical in
/-- Proof of `clm:stage2-step1` (lines 7921-7925): "By (eq:stage2-reserves), the identity `r = 2n_*`, the
bound on the number of rows that are not good, and `lem:ordered-middle` (vi), we have
`|𝓒| > r - (3w(P+2)+36w²) ≥ n_* + n₁`, `|𝓥| ≥ γr ≥ 2n₁`." (Real arithmetic; `r = |𝓡₀| = r₂`.) -/
def clm_stage2_step1.step_counts : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (τ.R.filter (fun a => ¬ τ.IsGoodRow a)).card < 3 * τ.w * (τ.cP + 2) + 36 * τ.w ^ 2 →
    (τ.r : ℝ) - (3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2) < τ.goodRows.card ∧
    closingNStar τ.w τ.ℓ + τ.cN1 ≤ (τ.r : ℝ) - (3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2) ∧
    closingGamma τ.w τ.ℓ * τ.r ≤ (τ.Vcal.card : ℝ) ∧ 2 * (τ.cN1 : ℝ) ≤ closingGamma τ.w τ.ℓ * τ.r

/-- Proof of `clm:stage2-step1` (lines 7926-7929): "We first consider the case in which there are `n₁` good
rows whose slab subpaths each meet fewer than `δ|𝓥|` paths of `𝓥`. Then these `n₁` subpaths together meet
fewer than `n₁δ|𝓥| = |𝓥|/4` paths of `𝓥`. Since `|𝓥| ≥ 2n₁`, we can choose `n₁` paths of `𝓥` that avoid
these subpaths. These paths and the `n₁` good rows form a hole".

Formalization: for `n₁` good rows `𝓡₂` whose slab subpaths each meet fewer than `δ|𝓥|` paths of `𝓥` (real
comparison), the number of paths of `𝓥` meeting some of these subpaths is less than `n₁δ|𝓥|`, which equals
`|𝓥|/4`, and some `𝓛 ⊆ 𝓥` forms a hole with `𝓡₂`. (Applying `thm:hole` to it is part of the proof of
the claim.) -/
def clm_stage2_step1.step_hole_case : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V), 2 * (τ.cN1 : ℝ) ≤ (τ.Vcal.card : ℝ) →
    ∀ R2 ⊆ τ.goodRows, R2.card = τ.cN1 →
    (∀ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) < closingDelta τ.w τ.ℓ * τ.Vcal.card) →
    ((τ.Vcal.filter (fun x => ∃ a ∈ R2, ∃ v ∈ τ.slabSub a, v ∈ x)).card : ℝ) <
        τ.cN1 * closingDelta τ.w τ.ℓ * τ.Vcal.card ∧
      (τ.cN1 : ℝ) * closingDelta τ.w τ.ℓ * τ.Vcal.card = (τ.Vcal.card : ℝ) / 4 ∧
      ∃ Lc, τ.IsHole Lc R2

/-- Proof of `clm:stage2-step1` (lines 7931-7932): "Otherwise, fewer than `n₁` good rows have this property,
and so, by the first inequality above, we can choose `n_*` good rows whose slab subpaths each meet at least
`δ|𝓥|` paths of `𝓥`. Let `𝓣 ⊆ 𝓒^-` consist of these slab subpaths." (`|𝓣| = n_*` compared in `ℝ`.) -/
def clm_stage2_step1.step_dense_choose : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    (τ.r : ℝ) - (3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2) < τ.goodRows.card →
    closingNStar τ.w τ.ℓ + τ.cN1 ≤ (τ.r : ℝ) - (3 * τ.w * ((τ.cP : ℝ) + 2) + 36 * (τ.w : ℝ) ^ 2) →
    (¬ ∃ R2 ⊆ τ.goodRows, R2.card = τ.cN1 ∧
      ∀ a ∈ R2, (numMet τ.Vcal (τ.slabSub a) : ℝ) < closingDelta τ.w τ.ℓ * τ.Vcal.card) →
    ∃ T ⊆ τ.Cminus, (T.card : ℝ) = closingNStar τ.w τ.ℓ ∧
      ∀ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal x : ℝ)

/-- Proof of `clm:stage2-step1` (lines 7933-7937): "We recall that the linkage `𝓡` of all rows is
`𝓕`-minimal, by its choice in `sec:stage2-linkages`. By `lem:ordered-middle`, the paths of `𝓣` and of `𝓥`
are subpaths of distinct members of `𝓡` and of `𝓕`, respectively. Thus, the hypotheses of
`cor:timed-dense` hold with `c = r`. Indeed, we have `|𝓣| = n_*` and `|𝓥| ≥ γr`. Moreover, at least
`δ|𝓣||𝓥|` pairs meet, since each path of `𝓣` meets at least `δ|𝓥|` paths of `𝓥`."

Formalization: the hypotheses of `cor_timed_dense` with `𝓠 = 𝓕`, its `𝓡` the rows, `c = r`, and the
parameters at `(w₀, L, δ)` of `def:closing-params` (`IsMinimalPair`, `SubpathsOfDistinct`, `meetPairs`). -/
def clm_stage2_step1.step_dense_hyp : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (T : Finset (List V)), T ⊆ τ.Cminus →
    (T.card : ℝ) = closingNStar τ.w τ.ℓ →
    (∀ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal x : ℝ)) →
    IsMinimalPair τ.D τ.R τ.F ∧ τ.R.card = τ.r ∧ SubpathsOfDistinct T τ.R ∧
    SubpathsOfDistinct τ.Vcal τ.F ∧
    densNStar (closingW0 τ.w) (closingL τ.ℓ) (closingDelta τ.w τ.ℓ) ≤ (T.card : ℝ) ∧
    densGamma (closingW0 τ.w) (closingL τ.ℓ) (closingDelta τ.w τ.ℓ) * τ.r ≤ (τ.Vcal.card : ℝ) ∧
    closingDelta τ.w τ.ℓ * T.card * τ.Vcal.card ≤ ((meetPairs T τ.Vcal).card : ℝ)

/-- Proof of `clm:stage2-step1` (line 7938): "By `cor:timed-dense`, `D(𝓣 ∪ 𝓥)` contains a path of
well-linked sets of width `w₀` and length `L-2 = ℓ-1` that is entered along one of `𝓣` and `𝓥` and missed
by the other." (`HasEnteredEither`, with clusters `S₁, …, S_ℓ`.) -/
def clm_stage2_step1.step_dense_apply : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (T : Finset (List V)), T ⊆ τ.Cminus →
    (T.card : ℝ) = closingNStar τ.w τ.ℓ →
    (∀ x ∈ T, closingDelta τ.w τ.ℓ * τ.Vcal.card ≤ (numMet τ.Vcal x : ℝ)) →
    HasEnteredEither (linkGraph (T ∪ τ.Vcal)) τ.w0 (τ.ℓ - 1) T τ.Vcal

/-- Proof of `clm:stage2-step1` (line 7940): "In both cases, the path of well-linked sets that we obtain
lies in `D̄`, all its vertices lie in `Slab`, and, by `rem:dense-D` (a), it is entered along one of `𝓒^-`
and `𝓥` and missed by the other."

Formalization: a path `p` obtained in the first case (from a hole, as in `thm:hole`) or in the second case
(a path of `D(𝓣 ∪ 𝓥)` with `𝓣 ⊆ 𝓒^-`, as in `step_dense_apply`) is a path of well-linked sets of width `w₀`
in `D̄` with clusters `S''₁, …, S''_ℓ`, its vertices lie in `Slab`, and it is entered along one of `𝓒^-` and
`𝓥` and missed by the other. -/
def clm_stage2_step1.step_superset : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V),
    ((∃ Lc R2, τ.IsHole Lc R2 ∧ IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧ (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
        (IsEnteredMissed p τ.w0 1 τ.ℓ Lc (τ.slabSubs R2) ∨
          IsEnteredMissed p τ.w0 1 τ.ℓ (τ.slabSubs R2) Lc)) ∨
      (∃ T ⊆ τ.Cminus, IsWLPath (linkGraph (T ∪ τ.Vcal)) p τ.w0 1 τ.ℓ ∧
        (IsEnteredMissed p τ.w0 1 τ.ℓ T τ.Vcal ∨ IsEnteredMissed p τ.w0 1 τ.ℓ τ.Vcal T))) →
    IsWLPath τ.Dbar p τ.w0 1 τ.ℓ ∧ (p.part 1 τ.ℓ).verts ⊆ τ.slab ∧
      (IsEnteredMissed p τ.w0 1 τ.ℓ τ.Cminus τ.Vcal ∨ IsEnteredMissed p τ.w0 1 τ.ℓ τ.Vcal τ.Cminus)

/-- Proof of `clm:stage2-step1` (lines 7941-7943): "By `lem:ordered-middle`, each path of `𝓒^-` or of `𝓥` is
the subpath of the corresponding path of `𝓒` or of `𝓕_ret` formed by all the vertices of that path in
`Slab`. Hence, when we extend each of these paths to its corresponding path, we add only vertices outside
`Slab`, and so outside the path of well-linked sets. Therefore, by `rem:dense-D` (b), the path is entered
along `𝓒` and missed by `𝓕_ret`, or entered along `𝓕_ret` and missed by `𝓒`, and the claim follows." -/
def clm_stage2_step1.step_extension : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V),
    IsWLPath τ.Dbar p τ.w0 1 τ.ℓ → (p.part 1 τ.ℓ).verts ⊆ τ.slab →
    (IsEnteredMissed p τ.w0 1 τ.ℓ τ.Cminus τ.Vcal ∨ IsEnteredMissed p τ.w0 1 τ.ℓ τ.Vcal τ.Cminus) →
    (IsEnteredMissed p τ.w0 1 τ.ℓ τ.goodRows τ.Fret ∨ IsEnteredMissed p τ.w0 1 τ.ℓ τ.Fret τ.goodRows)

/-! ### Part 2 of the proof of `thm:closing`: the return walks -/

/-- Proof of `thm:closing` (lines 7949-7954): "We choose an alternative of `clm:stage2-step1` that holds
for `(𝓢'',𝓟'')` ... We label the outer interfaces of `(𝓢'',𝓟'')` as `B(S''_ℓ) = {b₁, …, b_{w₀}}`,
`A(S''₁) = {c₁, …, c_{w₀}}`. By (D1) and (D3), we can choose distinct `X_j ∈ 𝓧` containing `b_j`, distinct
`X'_j ∈ 𝓧` containing `c_j`, and distinct `Y_j ∈ 𝓨` missing `D''`." (`IsReturnChoice`.) -/
def thm_closing.step_choose_paths : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool),
    τ.IsStep1Path p side → ∃ c : ReturnChoice V, τ.IsReturnChoice p side c

/-- Proof of `thm:closing` (lines 7957-7959): "Let `(U,U') = (W₀,W^∘)` if `𝓧 = 𝓒`, and let
`(U,U') = (W^∘,W₀)` otherwise. By `lem:ordered-middle`, all vertices in `U` of a path of `𝓧` come after its
slab subpath, and all its vertices in `U'` precede this subpath. For the paths of `𝓨`, these two orders
are reversed." ("Vertices in `U`": vertices that lie in `U`, `LiesIn`.) -/
def thm_closing.step_orders : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (side : Bool),
    (∀ Q ∈ τ.Xfam side,
      (∀ u ∈ Q, τ.LiesIn u (τ.U side) → ∀ v ∈ τ.slabSub Q, Precedes Q v u) ∧
      (∀ u ∈ Q, τ.LiesIn u (τ.U' side) → ∀ v ∈ τ.slabSub Q, Precedes Q u v)) ∧
    (∀ Q ∈ τ.Yfam side,
      (∀ u ∈ Q, τ.LiesIn u (τ.U side) → ∀ v ∈ τ.slabSub Q, Precedes Q u v) ∧
      (∀ u ∈ Q, τ.LiesIn u (τ.U' side) → ∀ v ∈ τ.slabSub Q, Precedes Q v u))

/-- Proof of `thm:closing` (line 7960): "Every chosen path meets the first `2w₀ = 6w` bands of both windows,
by `def:slab` and (eq:stage2-forward)." Formalization: `2w₀ = 6w`, and every good row and every retained
forward path meets the bands `B^0_p` and `B^∘_p` for `p ∈ [1, 2w₀]`. -/
def thm_closing.step_bands_met : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V),
    2 * τ.w0 = 6 * τ.w ∧
    ∀ Q ∈ τ.goodRows ∪ τ.Fret, ∀ p ∈ Finset.Icc 1 (2 * τ.w0),
      τ.MeetsIv Q (τ.B0 p) ∧ τ.MeetsIv Q (τ.Bc p)

/-- Proof of `thm:closing` (lines 7961-7969): "We denote by `B_p` and `B'_p` the `p`-th bands of `U` and
`U'`, respectively, and we choose `x_j ∈ V(X_j)` in `B_j`, `y_j ∈ V(Y_j)` in `B_{w₀+j}`, `y'_j ∈ V(Y_j)` in
`B'_j`, `x'_j ∈ V(X'_j)` in `B'_{w₀+j}` (`j ∈ [w₀]`). By (eq:stage2-bands), each of the four sets of
terminals is spaced, and we have `f(x_j) ≤ f(y_k)-2` and `f(y'_j) ≤ f(x'_k)-2` for all `j,k ∈ [w₀]`."

Formalization: for every such choice (`IsTerminals`), the four sets of terminals are spaced and have `w₀`
elements each (tacit; distinct bands give distinct vertices), and the index inequalities hold (written
`f(x)+2 ≤ f(y)`). -/
def thm_closing.step_terminals : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (c : ReturnChoice V) (tm : Terminals V),
    τ.IsStep1Path p side → τ.IsReturnChoice p side c → τ.IsTerminals side c tm →
      τ.Spaced ((Finset.Icc 1 τ.w0).image tm.x) ∧ τ.Spaced ((Finset.Icc 1 τ.w0).image tm.y) ∧
      τ.Spaced ((Finset.Icc 1 τ.w0).image tm.y') ∧ τ.Spaced ((Finset.Icc 1 τ.w0).image tm.x') ∧
      ((Finset.Icc 1 τ.w0).image tm.x).card = τ.w0 ∧ ((Finset.Icc 1 τ.w0).image tm.y).card = τ.w0 ∧
      ((Finset.Icc 1 τ.w0).image tm.y').card = τ.w0 ∧ ((Finset.Icc 1 τ.w0).image tm.x').card = τ.w0 ∧
      ∀ j ∈ Finset.Icc 1 τ.w0, ∀ k ∈ Finset.Icc 1 τ.w0,
        τ.f (tm.x j) + 2 ≤ τ.f (tm.y k) ∧ τ.f (tm.y' j) + 2 ≤ τ.f (tm.x' k)

/-- Proof of `thm:closing` (lines 7970-7972): "Since `w₀ ≤ w'` by (eq:stage2-reserves), we can apply
`lem:spaced-routing` in both windows. We obtain a linkage `𝓜` from `{x_j}` to `{y_j}` inside `D₀[U]` and a
linkage `𝓜'` from `{y'_j}` to `{x'_j}` inside `D₀[U']`, both of order `w₀`." ("Inside `D₀[U]`": a linkage of
the digraph `D₀[U]`.) -/
def thm_closing.step_routing : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (c : ReturnChoice V) (tm : Terminals V),
    τ.IsStep1Path p side → τ.IsReturnChoice p side c → τ.IsTerminals side c tm →
      (τ.w0 : ℝ) ≤ τ.w' ∧
      ∃ M M' : Finset (List V),
        IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
          ((Finset.Icc 1 τ.w0).image tm.y) M ∧ M.card = τ.w0 ∧
        IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
          ((Finset.Icc 1 τ.w0).image tm.x') M' ∧ M'.card = τ.w0

/-- Proof of `thm:closing` (lines 7973-7981): "We concatenate the paths of the following five families,
where each family after the first starts at the set of ends of the previous one:
`{X_j[b_j,x_j]}`, `𝓜`, `{Y_j[y_j,y'_j]}`, `𝓜'`, `{X'_j[x'_j,c_j]}`. By the above orders along the paths of
`𝓧` and of `𝓨`, the first vertex named in each displayed subpath precedes the second one on its path. We
denote by `Λ_j` the resulting walk that starts at `b_j`. These walks have distinct ends in
`{c₁, …, c_{w₀}}`".

Formalization: with `𝓜`, `𝓜'` as in `step_routing`: the precedences; each family after the first starts at
the set of ends of the previous one (`starts`/`ends`); the resulting family `returnWalks` consists of `w₀`
walks of `D`, which start at distinct vertices of `B(S''_ℓ)` (the walk `Λ_j` starts at `b_j`) and end at
distinct vertices of `A(S''₁) = {c₁, …, c_{w₀}}`. -/
def thm_closing.step_walks : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (c : ReturnChoice V) (tm : Terminals V) (M M' : Finset (List V)),
    τ.IsStep1Path p side → τ.IsReturnChoice p side c → τ.IsTerminals side c tm →
    IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
      ((Finset.Icc 1 τ.w0).image tm.y) M → M.card = τ.w0 →
    IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
      ((Finset.Icc 1 τ.w0).image tm.x') M' → M'.card = τ.w0 →
      (∀ j ∈ Finset.Icc 1 τ.w0, Precedes (c.X j) (c.bv j) (tm.x j) ∧
        Precedes (c.Y j) (tm.y j) (tm.y' j) ∧ Precedes (c.X' j) (tm.x' j) (c.cv j)) ∧
      starts M = ends (τ.firstPieces c tm) ∧ starts (τ.middlePieces c tm) = ends M ∧
      starts M' = ends (τ.middlePieces c tm) ∧ starts (τ.lastPieces c tm) = ends M' ∧
      (τ.returnWalks c tm M M').card = τ.w0 ∧ (∀ Λ ∈ τ.returnWalks c tm M M', IsWalk τ.D Λ) ∧
      (∀ Λ ∈ τ.returnWalks c tm M M', ∃ b ∈ p.B τ.ℓ, StartsAt Λ b) ∧
      Set.InjOn List.head? (τ.returnWalks c tm M M' : Set (List V)) ∧
      (∀ Λ ∈ τ.returnWalks c tm M M', ∃ a ∈ p.A 1, EndsAt Λ a) ∧
      Set.InjOn List.getLast? (τ.returnWalks c tm M M' : Set (List V))

/-- Proof of `thm:closing` (lines 7983-7987): "By (D2), the first pieces `X_j[b_j,x_j]` and the last pieces
`X'_j[x'_j,c_j]` visit `D''` only at `b_j` and at `c_j`, respectively. The middle pieces miss `D''` by (D3).
Moreover, the joining linkages `𝓜` and `𝓜'` lie outside `Slab` by `lem:ordered-middle` (iii), and hence
they miss `D''`. Thus, every walk visits `D''` only at its first and its last position." (`V(D'')` is
`(p.part 1 ℓ).verts`; "visits only at its first and its last position" is `VisitsOnlyAtEnds`.) -/
def thm_closing.step_visit_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (c : ReturnChoice V) (tm : Terminals V) (M M' : Finset (List V)),
    τ.IsStep1Path p side → τ.IsReturnChoice p side c → τ.IsTerminals side c tm →
    IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
      ((Finset.Icc 1 τ.w0).image tm.y) M → M.card = τ.w0 →
    IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
      ((Finset.Icc 1 τ.w0).image tm.x') M' → M'.card = τ.w0 →
      (∀ j ∈ Finset.Icc 1 τ.w0, ∀ v ∈ subpath (c.X j) (c.bv j) (tm.x j),
        v ∈ (p.part 1 τ.ℓ).verts → v = c.bv j) ∧
      (∀ j ∈ Finset.Icc 1 τ.w0, ∀ v ∈ subpath (c.X' j) (tm.x' j) (c.cv j),
        v ∈ (p.part 1 τ.ℓ).verts → v = c.cv j) ∧
      (∀ Q ∈ τ.middlePieces c tm, Disjoint Q.toFinset (p.part 1 τ.ℓ).verts) ∧
      (∀ Q ∈ M ∪ M', Disjoint Q.toFinset τ.slab ∧ Disjoint Q.toFinset (p.part 1 τ.ℓ).verts) ∧
      ∀ Λ ∈ τ.returnWalks c tm M M', VisitsOnlyAtEnds Λ (p.part 1 τ.ℓ).verts

/-- Proof of `thm:closing` (lines 7989-7991): "The pieces of the walks fall into three classes, and each
class is a linkage. Namely, the first and the last pieces together form a linkage by `rem:dense-D` (c), the
middle pieces form a linkage since the paths `Y_j` are disjoint, and `𝓜 ∪ 𝓜'` is a linkage since the two
windows are disjoint. Since each piece is used by exactly one walk, every vertex lies on at most three
walks." (Linkages of `D`; `CongestionAtMost`.) -/
def thm_closing.step_congestion : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (c : ReturnChoice V) (tm : Terminals V) (M M' : Finset (List V)),
    τ.IsStep1Path p side → τ.IsReturnChoice p side c → τ.IsTerminals side c tm →
    IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
      ((Finset.Icc 1 τ.w0).image tm.y) M → M.card = τ.w0 →
    IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
      ((Finset.Icc 1 τ.w0).image tm.x') M' → M'.card = τ.w0 →
      IsLinkage τ.D (τ.firstPieces c tm ∪ τ.lastPieces c tm) ∧ IsLinkage τ.D (τ.middlePieces c tm) ∧
      IsLinkage τ.D (M ∪ M') ∧ CongestionAtMost (τ.returnWalks c tm M M') 3

/-- Proof of `thm:closing` (line 7992): "Moreover, all walks lie in `D(𝓡 ∪ D₀) ⊆ D̄`, by (eq:stage2-rows)."
(Walks of the digraph `D(𝓡 ∪ D₀) = linkUnion 𝓡 D₀`, hence of `D̄`.) -/
def thm_closing.step_in_barD : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (c : ReturnChoice V) (tm : Terminals V) (M M' : Finset (List V)),
    τ.IsStep1Path p side → τ.IsReturnChoice p side c → τ.IsTerminals side c tm →
    IsXYLinkage (τ.D0On (τ.U side)) ((Finset.Icc 1 τ.w0).image tm.x)
      ((Finset.Icc 1 τ.w0).image tm.y) M → M.card = τ.w0 →
    IsXYLinkage (τ.D0On (τ.U' side)) ((Finset.Icc 1 τ.w0).image tm.y')
      ((Finset.Icc 1 τ.w0).image tm.x') M' → M'.card = τ.w0 →
      ∀ Λ ∈ τ.returnWalks c tm M M', IsWalk (linkUnion τ.R τ.D0) Λ ∧ IsWalk τ.Dbar Λ

/-- Proof of `thm:closing` (lines 7993-7994): "We apply `lem:close-congestion` to `(𝓢'',𝓟'')` and these
`w₀ = 3w` walks, and we obtain a cycle of well-linked sets of width `w` and length `ℓ` in `D̄`."

Formalization: for the path `p` of `clm:stage2-step1` and a family of `w₀` walks of `D̄` with the
properties established in `step_walks`, `step_visit_ends`, `step_congestion` and `step_in_barD`, there is
a cycle (`HasCycle`, a cycle of well-linked sets of width `w` and length `ℓ` in `D̄`). The rest of the
sentence ("Since `D̄ ⊆ D((𝓢,𝓟) ∪ 𝓚)` ... this is a cycle ... in `D((𝓢,𝓟) ∪ 𝓚)`") is
`sec_stage2_params.reduction`. -/
def thm_closing.step_close : Prop :=
  ∀ (V : Type) [DecidableEq V] (τ : Stage2Slab V) (p : WLData V) (side : Bool)
    (W : Finset (List V)), τ.IsStep1Path p side →
    W.card = τ.w0 → (∀ Λ ∈ W, IsWalk τ.Dbar Λ) →
    (∀ Λ ∈ W, ∃ b ∈ p.B τ.ℓ, StartsAt Λ b) → Set.InjOn List.head? (W : Set (List V)) →
    (∀ Λ ∈ W, ∃ a ∈ p.A 1, EndsAt Λ a) → Set.InjOn List.getLast? (W : Set (List V)) →
    CongestionAtMost W 3 → (∀ Λ ∈ W, VisitsOnlyAtEnds Λ (p.part 1 τ.ℓ).verts) →
    τ.HasCycle

/-! ## Verification of the parameters (`sec:stage2-check`, lines 7996-8061) -/

/-- Lines 8001-8003: "We first note that `(w₀,L,δ)` satisfies the assumptions under which the parameters of
(eq:dense-params) and (eq:gamma) are defined. Indeed, `w₀ ≥ 1` and `L ≥ 3` are integers, since `w ≥ 1` and
`ℓ ≥ 2`. Moreover, `δ > 0`, and `1/δ = 4n₁` is an integer." -/
def sec_stage2_check.dense_params_valid : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    1 ≤ closingW0 w ∧ 3 ≤ closingL ℓ ∧ 0 < closingDelta w ℓ ∧
    1 / closingDelta w ℓ = ((4 * closingN1 w ℓ : ℕ) : ℝ) ∧ IsDensDelta (closingDelta w ℓ)

/-- Line 8004: "Since `4/δ = 16n₁ = 3·2^{16}w³L² ≥ 3·2^{11}wL = 2^{11}w₀L`, we have
`a(w₀,δ) = 3·2^{16}w³L²` by the definition of `a`." (Real arithmetic; the letter `a` is the density
parameter here, not a row.) -/
def sec_stage2_check.a_value : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    4 / closingDelta w ℓ = 16 * (closingN1 w ℓ : ℝ) ∧
    16 * (closingN1 w ℓ : ℝ) = 3 * 2 ^ 16 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 ∧
    3 * 2 ^ 11 * (w : ℝ) * closingL ℓ ≤ 3 * 2 ^ 16 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 ∧
    3 * 2 ^ 11 * (w : ℝ) * closingL ℓ = 2 ^ 11 * (closingW0 w : ℝ) * closingL ℓ ∧
    closingA w ℓ = 3 * 2 ^ 16 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2

/-- Lines 8005-8009: "Substituting this value into the closed forms in (eq:dense-params) and (eq:gamma), we
obtain `n_* = 2^{42}·3²w²·L⁸·3⁶2^{96}w^{18}L^{12} = 2^{138}3⁸w^{20}L^{20}`,
`γ = 2^{23}L⁴·3³2^{48}w⁹L⁶ = 2^{71}3³w⁹L^{10}`." -/
def sec_stage2_check.nstar_gamma_closed : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingNStar w ℓ = 2 ^ 42 * 3 ^ 2 * (w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 8 *
        (3 ^ 6 * 2 ^ 96 * (w : ℝ) ^ 18 * (closingL ℓ : ℝ) ^ 12) ∧
    closingNStar w ℓ = 2 ^ 138 * 3 ^ 8 * (w : ℝ) ^ 20 * (closingL ℓ : ℝ) ^ 20 ∧
    closingGamma w ℓ = 2 ^ 23 * (closingL ℓ : ℝ) ^ 4 * (3 ^ 3 * 2 ^ 48 * (w : ℝ) ^ 9 * (closingL ℓ : ℝ) ^ 6) ∧
    closingGamma w ℓ = 2 ^ 71 * 3 ^ 3 * (w : ℝ) ^ 9 * (closingL ℓ : ℝ) ^ 10

/-- `eq:stage2-closed` (lines 8010-8013): "Consequently, by the definitions of the closing thresholds, we
have `r₂ = 2^{139}3⁸w^{20}L^{20}`, `w₂' = 2γr₂ = 2^{211}3^{11}w^{29}L^{30}`." -/
def eq_stage2_closed : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingR2 w ℓ = 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * (closingL ℓ : ℝ) ^ 20 ∧
    closingW2 w ℓ = 2 * closingGamma w ℓ * closingR2 w ℓ ∧
    closingW2 w ℓ = 2 ^ 211 * 3 ^ 11 * (w : ℝ) ^ 29 * (closingL ℓ : ℝ) ^ 30

/-- Line 8014: "We also have `P = 2⁸wL` and `g = 2^{10}w²L³`." -/
def sec_stage2_check.P_g_closed : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingP w ℓ = 2 ^ 8 * w * closingL ℓ ∧ closingG w ℓ = 2 ^ 10 * w ^ 2 * closingL ℓ ^ 3

/-- Lines 8015-8016: "By these formulas and by `def:closing-params`, each of `r₂`, `w₂'`, `ℓ₂'`, `s`, `h₀`,
`K₂`, `m₁`, `P`, `b`, and `g` is obtained from `w`, `ℓ` (with `L = ℓ+1`), and positive integer constants by
sums and products. Hence, all of them are polynomials in `w` and `ℓ` whose values at integers `w ≥ 1` and
`ℓ ≥ 2` are positive integers." (`IsPosIntPoly`: a polynomial with natural-number coefficients whose
values are the parameter and are at least `1`.) -/
def sec_stage2_check.polynomial_positive : Prop :=
  IsPosIntPoly closingR2 ∧ IsPosIntPoly closingW2 ∧ IsPosIntPoly closingEll2 ∧
  IsPosIntPoly closingS ∧ IsPosIntPoly (fun w ℓ => (closingH0 w ℓ : ℝ)) ∧
  IsPosIntPoly (fun w ℓ => (closingK2 w ℓ : ℝ)) ∧ IsPosIntPoly (fun w ℓ => (closingM1 w ℓ : ℝ)) ∧
  IsPosIntPoly (fun w ℓ => (closingP w ℓ : ℝ)) ∧ IsPosIntPoly closingB ∧
  IsPosIntPoly (fun w ℓ => (closingG w ℓ : ℝ))

/-- Line 8017: "Moreover, `r₂ ≤ w₂'`, since `w₂' = 2γr₂` and `γ ≥ 1`." -/
def sec_stage2_check.r2_le_w2 : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingW2 w ℓ = 2 * closingGamma w ℓ * closingR2 w ℓ ∧ 1 ≤ closingGamma w ℓ ∧
    closingR2 w ℓ ≤ closingW2 w ℓ

/-- `rem:closing-size` (lines 8019-8038): "Let `w ≥ 1` and `ℓ ≥ 2` be integers. By (eq:stage2-closed), we
have `r₂ = 2^{139}3⁸w^{20}(ℓ+1)^{20}` and `w₂' = 2^{211}3^{11}w^{29}(ℓ+1)^{30}`. Since `ℓ < L = ℓ+1 ≤ 2ℓ`,
it follows that `r₂ = Θ(w^{20}ℓ^{20})` and `w₂' = Θ(w^{29}ℓ^{30})`. ... Thus, `ℓ₂' = Θ(w^{23}ℓ^{24})`."

Readings: `Θ` with absolute constants, as in `thm:closing` ("with absolute constants, for all integers
`w ≥ 1` and `ℓ ≥ 2`"): reals `c, C > 0` with `c·w^a ℓ^b ≤ value ≤ C·w^a ℓ^b` for all such `w`, `ℓ`. The
remark consists of the two closed forms and the three `Θ` statements; its intermediate bounds are the
steps. -/
def rem_closing_size : Prop :=
  (∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingR2 w ℓ = 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * ((ℓ : ℝ) + 1) ^ 20 ∧
    closingW2 w ℓ = 2 ^ 211 * 3 ^ 11 * (w : ℝ) ^ 29 * ((ℓ : ℝ) + 1) ^ 30) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      c * (w : ℝ) ^ 20 * (ℓ : ℝ) ^ 20 ≤ closingR2 w ℓ ∧
        closingR2 w ℓ ≤ C * (w : ℝ) ^ 20 * (ℓ : ℝ) ^ 20) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      c * (w : ℝ) ^ 29 * (ℓ : ℝ) ^ 30 ≤ closingW2 w ℓ ∧
        closingW2 w ℓ ≤ C * (w : ℝ) ^ 29 * (ℓ : ℝ) ^ 30) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
      c * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24 ≤ closingEll2 w ℓ ∧
        closingEll2 w ℓ ≤ C * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24)

/-- `rem:closing-size` (lines 8022-8024): "By (eq:stage2-closed), we have `r₂ = 2^{139}3⁸w^{20}(ℓ+1)^{20}`
and `w₂' = 2^{211}3^{11}w^{29}(ℓ+1)^{30}`. Since `ℓ < L = ℓ+1 ≤ 2ℓ`, it follows that
`r₂ = Θ(w^{20}ℓ^{20})` and `w₂' = Θ(w^{29}ℓ^{30})`." The closed forms and the bounds on `L`; the `Θ`
statements are those of `rem_closing_size`. -/
def rem_closing_size.step_r2_w2 : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingR2 w ℓ = 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * ((ℓ : ℝ) + 1) ^ 20 ∧
    closingW2 w ℓ = 2 ^ 211 * 3 ^ 11 * (w : ℝ) ^ 29 * ((ℓ : ℝ) + 1) ^ 30 ∧
    (ℓ : ℝ) < closingL ℓ ∧ (closingL ℓ : ℝ) = ℓ + 1 ∧ (closingL ℓ : ℝ) ≤ 2 * ℓ

/-- `rem:closing-size` (line 8025): "To bound `ℓ₂'`, we first note that `4r₂ ≤ b ≤ 5r₂ ≤ 8r₂`, since
`b = 4r₂+4m₁` and `4m₁ ≤ r₂`." -/
def rem_closing_size.step_b : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingB w ℓ = 4 * closingR2 w ℓ + 4 * closingM1 w ℓ ∧ 4 * (closingM1 w ℓ : ℝ) ≤ closingR2 w ℓ ∧
    4 * closingR2 w ℓ ≤ closingB w ℓ ∧ closingB w ℓ ≤ 5 * closingR2 w ℓ ∧
    5 * closingR2 w ℓ ≤ 8 * closingR2 w ℓ

/-- `rem:closing-size` (line 8026): "We also have `P = 2⁸wL`, `g = 2^{10}w²L³`, `P+2 ≤ 2⁹wL`, and
`s ≤ 4r₂L ≤ bg`." -/
def rem_closing_size.step_P_g_s : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingP w ℓ = 2 ^ 8 * w * closingL ℓ ∧ closingG w ℓ = 2 ^ 10 * w ^ 2 * closingL ℓ ^ 3 ∧
    closingP w ℓ + 2 ≤ 2 ^ 9 * w * closingL ℓ ∧
    closingS w ℓ ≤ 4 * closingR2 w ℓ * closingL ℓ ∧
    4 * closingR2 w ℓ * closingL ℓ ≤ closingB w ℓ * closingG w ℓ

/-- `rem:closing-size` (lines 8027-8030): "Hence, `ℓ₂' ≥ Pbg ≥ 2^{20}w³L⁴r₂`". -/
def rem_closing_size.step_lower : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    (closingP w ℓ : ℝ) * closingB w ℓ * closingG w ℓ ≤ closingEll2 w ℓ ∧
    2 ^ 20 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 * closingR2 w ℓ ≤
      (closingP w ℓ : ℝ) * closingB w ℓ * closingG w ℓ

/-- `eq:stage2-ell2bound` (lines 8031-8036): "and `ℓ₂' = (P+2)(bg+s) ≤ 2^{23}w³L⁴r₂ = 2^{162}3⁸w^{23}L^{24}`." -/
def eq_stage2_ell2bound : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingEll2 w ℓ = ((closingP w ℓ : ℝ) + 2) * (closingB w ℓ * closingG w ℓ + closingS w ℓ) ∧
    closingEll2 w ℓ ≤ 2 ^ 23 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 * closingR2 w ℓ ∧
    2 ^ 23 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 4 * closingR2 w ℓ =
      2 ^ 162 * 3 ^ 8 * (w : ℝ) ^ 23 * (closingL ℓ : ℝ) ^ 24

/-- `rem:closing-size` (line 8037): "Thus, `ℓ₂' = Θ(w^{23}ℓ^{24})`." (Reading of `Θ` as in
`rem_closing_size`.) -/
def rem_closing_size.step_ell2_theta : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    c * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24 ≤ closingEll2 w ℓ ∧
      closingEll2 w ℓ ≤ C * (w : ℝ) ^ 23 * (ℓ : ℝ) ^ 24

/-- Line 8042: "First, we have `r = 2^{139}3⁸w^{20}L^{20} ≥ 3w` and `h = 2γr > r`." (`r = r₂`, `h = w₂'`.) -/
def sec_stage2_check.r_h : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingR2 w ℓ = 2 ^ 139 * 3 ^ 8 * (w : ℝ) ^ 20 * (closingL ℓ : ℝ) ^ 20 ∧
    3 * (w : ℝ) ≤ closingR2 w ℓ ∧ closingW2 w ℓ = 2 * closingGamma w ℓ * closingR2 w ℓ ∧
    closingR2 w ℓ < closingW2 w ℓ

/-- Line 8043: "Each of `n₁ = 3·2^{12}w³L²`, `3w(P+2) ≤ 3·2⁹w²L`, and `36w²` is less than
`n_*/3 = 2^{138}3⁷w^{20}L^{20}`, and so their sum is less than `n_*`." -/
def sec_stage2_check.nstar_reserve : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingNStar w ℓ / 3 = 2 ^ 138 * 3 ^ 7 * (w : ℝ) ^ 20 * (closingL ℓ : ℝ) ^ 20 ∧
    (closingN1 w ℓ : ℝ) = 3 * 2 ^ 12 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 ∧
    (closingN1 w ℓ : ℝ) < closingNStar w ℓ / 3 ∧
    3 * (w : ℝ) * ((closingP w ℓ : ℝ) + 2) ≤ 3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ ∧
    3 * 2 ^ 9 * (w : ℝ) ^ 2 * closingL ℓ < closingNStar w ℓ / 3 ∧
    36 * (w : ℝ) ^ 2 < closingNStar w ℓ / 3 ∧
    (closingN1 w ℓ : ℝ) + 3 * w * ((closingP w ℓ : ℝ) + 2) + 36 * (w : ℝ) ^ 2 < closingNStar w ℓ

/-- Line 8044: "Moreover, `γ = 2^{71}3³w⁹L^{10} ≥ 3·2^{13}w³L² = 2n₁ ≥ 4`, and so
`h-4r = (2γ-4)r ≥ γr`." (Real arithmetic, `h = w₂'`, `r = r₂`.) -/
def sec_stage2_check.gamma_reserve : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingGamma w ℓ = 2 ^ 71 * 3 ^ 3 * (w : ℝ) ^ 9 * (closingL ℓ : ℝ) ^ 10 ∧
    3 * 2 ^ 13 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 ≤ closingGamma w ℓ ∧
    3 * 2 ^ 13 * (w : ℝ) ^ 3 * (closingL ℓ : ℝ) ^ 2 = 2 * (closingN1 w ℓ : ℝ) ∧
    4 ≤ 2 * (closingN1 w ℓ : ℝ) ∧
    closingW2 w ℓ - 4 * closingR2 w ℓ = (2 * closingGamma w ℓ - 4) * closingR2 w ℓ ∧
    closingGamma w ℓ * closingR2 w ℓ ≤ closingW2 w ℓ - 4 * closingR2 w ℓ

/-- Line 8045: "Finally, we have `P = 2⁸wL ≥ 1`, `h₀ = 2^{10}w²L² ≥ 6w`, and `bg ≥ b ≥ 4r ≥ 2r`." -/
def sec_stage2_check.more_small : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingP w ℓ = 2 ^ 8 * w * closingL ℓ ∧ 1 ≤ closingP w ℓ ∧
    closingH0 w ℓ = 2 ^ 10 * w ^ 2 * closingL ℓ ^ 2 ∧ 6 * w ≤ closingH0 w ℓ ∧
    closingB w ℓ ≤ closingB w ℓ * closingG w ℓ ∧ 4 * closingR2 w ℓ ≤ closingB w ℓ ∧
    2 * closingR2 w ℓ ≤ 4 * closingR2 w ℓ

/-- Line 8046: "Since `ℓ₂' = (P+2)bg+(P+1)s+s` and `s > 0`, we have `ℓ₂' > (P+2)bg+(P+1)s`." -/
def sec_stage2_check.ell2_strict : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingEll2 w ℓ = ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ +
      ((closingP w ℓ : ℝ) + 1) * closingS w ℓ + closingS w ℓ ∧
    0 < closingS w ℓ ∧
    ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ + ((closingP w ℓ : ℝ) + 1) * closingS w ℓ <
      closingEll2 w ℓ

/-- Line 8047: "Hence, as `ℓ' ≥ ℓ₂'`, we also have `ℓ' > (P+2)bg ≥ 2r`." (For every integer `ℓ' ≥ ℓ₂'`.) -/
def sec_stage2_check.ell_gt_2r : Prop :=
  ∀ w ℓ ℓ' : ℕ, 1 ≤ w → 2 ≤ ℓ → closingEll2 w ℓ ≤ (ℓ' : ℝ) →
    ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ < ℓ' ∧
    2 * closingR2 w ℓ ≤ ((closingP w ℓ : ℝ) + 2) * closingB w ℓ * closingG w ℓ

/-- Lines 8049-8056: "It remains to verify (eq:stage2-hole-reserves). Its first identity is the definition
of `h₀`, and its three inequalities follow from the bounds `(w₀-1)n₁²/(m₁h₀) < 27/64 < 1/2`,
`16w₀L/K₂ = 3/4 < 1`, `32w₀²L²/h₀ = 9/32 < 1`, which hold by `w₀ = 3w` and by the closed forms of `n₁`,
`m₁`, `h₀`, and `K₂`." (Real arithmetic; the first identity `n₁ = 4w₀h₀` in `ℕ`.) -/
def sec_stage2_check.hole_reserves : Prop :=
  ∀ w ℓ : ℕ, 1 ≤ w → 2 ≤ ℓ →
    closingN1 w ℓ = 4 * closingW0 w * closingH0 w ℓ ∧
    ((closingW0 w : ℝ) - 1) * (closingN1 w ℓ : ℝ) ^ 2 / ((closingM1 w ℓ : ℝ) * closingH0 w ℓ) <
      27 / 64 ∧ (27 / 64 : ℝ) < 1 / 2 ∧
    16 * (closingW0 w : ℝ) * closingL ℓ / closingK2 w ℓ = 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧
    32 * (closingW0 w : ℝ) ^ 2 * (closingL ℓ : ℝ) ^ 2 / closingH0 w ℓ = 9 / 32 ∧ (9 / 32 : ℝ) < 1

end Paper.Statements
