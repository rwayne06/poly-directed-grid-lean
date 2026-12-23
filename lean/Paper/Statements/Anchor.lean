import Paper.Defs.Anchor
import Paper.Defs.Density
import Paper.Defs.Time

/-!
# Statements of Section 7 (`sec:anchor`): anchored linkages, the return lemma and the dense step
(main.tex lines 5317-5434)

Standing assumption (lines 5325-5327): "Throughout, let `A` be a fixed linked set of `D` (see
`def:linked`). Anchoring, which we define in `def:anchored`, always refers to `A`." Every statement of
this file therefore has the hypotheses `A ⊆ V(D)` (from `def:linked`: "Let `X, Y ⊆ V(D)`") and
`IsLinkedSet D A`, also where the claim does not need them.
-/

namespace Paper.Statements

open Paper.Defs

/-! ### Properties of anchored linkages (lines 5335-5346) -/

/-- Line 5335 (after `def:anchored`): "In other words, `𝓡` is anchored if and only if `D` contains an
`A`-`st(𝓡)`-linkage and an `en(𝓡)`-`A`-linkage, both of order `|𝓡|`, whose paths can serve as the heads
and the tails, respectively."

Formalization: for a linkage `R` of `D`, (1) `R` is anchored iff `D` has an `A`-`st(𝓡)`-linkage of order
`|𝓡|` and an `en(𝓡)`-`A`-linkage of order `|𝓡|`; (2) "whose paths can serve as the heads": for every
`A`-`st(𝓡)`-linkage `H` of order `|𝓡|` there is a family of heads (`IsHeadFamily`) all of whose paths
belong to `H`; (3) likewise for the tails.

Reading of "whose paths can serve as the heads and the tails": the text admits two readings, (a) the
restrictive one, "`𝓡` is anchored iff there are such linkages whose paths can serve as the heads and the
tails", and (b) the plain equivalence (1), with the relative clause as a comment. The statement formalized
here, (1) together with "the paths of every such linkage can serve as the heads (tails)" ((2), (3)), implies
both: (b) is (1), and (a) follows from (1)-(3) (if `𝓡` is anchored, (1) gives the linkages and (2), (3) make
their paths heads and tails; conversely heads and tails taken from such linkages are families of heads and
tails, so `𝓡` is anchored). (2) and (3) are true: the `|𝓡|` distinct ends of an `A`-`st(𝓡)`-linkage of order
`|𝓡|` lie in `st(𝓡)`, which has `|𝓡|` elements, so every start is the end of exactly one of its paths, and
likewise for the tails. So every plausible reading is covered, and all of them are true. -/
def sec_anchor.anchored_iff_linkages : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ R : Finset (List V), IsLinkage D R →
      (IsAnchored D A R ↔
        (∃ H, IsXYLinkage D A (starts R) H ∧ H.card = R.card) ∧
        (∃ T, IsXYLinkage D (ends R) A T ∧ T.card = R.card)) ∧
      (∀ H, IsXYLinkage D A (starts R) H → H.card = R.card →
        ∃ head, IsHeadFamily D A R head ∧ ∀ v ∈ starts R, head v ∈ H) ∧
      (∀ T, IsXYLinkage D (ends R) A T → T.card = R.card →
        ∃ tail, IsTailFamily D A R tail ∧ ∀ v ∈ ends R, tail v ∈ T)

/-- Line 5336: "In particular, the heads start at distinct vertices of `A`, and the tails end at distinct
vertices of `A`." Formalization: for a linkage `R` with heads `head` and tails `tail`, the heads at
distinct starts have distinct first vertices, and the tails at distinct ends have distinct last vertices
(these vertices lie in `A` by `IsHeadFamily`, `IsTailFamily`). -/
def sec_anchor.heads_tails_distinct : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ (R : Finset (List V)) (head tail : V → List V), IsLinkage D R →
      IsHeadFamily D A R head → IsTailFamily D A R tail →
      (∀ u ∈ starts R, ∀ v ∈ starts R, u ≠ v → ∀ a b, StartsAt (head u) a → StartsAt (head v) b →
        a ≠ b) ∧
      (∀ u ∈ ends R, ∀ v ∈ ends R, u ≠ v → ∀ a b, EndsAt (tail u) a → EndsAt (tail v) b → a ≠ b)

/-- Property (H1) after `def:anchored` (line 5341): "If `𝓡` is anchored, then so is every linkage `𝓡'`
with `st(𝓡') ⊆ st(𝓡)` and `en(𝓡') ⊆ en(𝓡)` (for instance, every sublinkage of `𝓡`), with the heads of
`𝓡` at the starts of `𝓡'` and the tails of `𝓡` at the ends of `𝓡'`."

Formalization: for a finite family `R` of lists and a linkage `R'` of `D` with `st(𝓡') ⊆ st(𝓡)` and
`en(𝓡') ⊆ en(𝓡)`: (1) if `R` is anchored (which includes that `R` is a linkage of `D`), then `R'` is
anchored; (2) every family of heads of `R` is a family of heads of `R'`; (3) every family of tails of `R`
is a family of tails of `R'`. In (2) and (3) neither that `R` is a linkage nor that `R` is anchored is
assumed, whereas in the paper both transfers sit under "If `𝓡` is anchored". This is a slight
generalization of the paper's wording, which it implies; it is true because restricting a family of
pairwise disjoint heads (tails) to a subset of the starts (ends) keeps it such a family. The
parenthetical example is not a separate claim. -/
def item_H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ R R' : Finset (List V), IsLinkage D R' → starts R' ⊆ starts R → ends R' ⊆ ends R →
      (IsAnchored D A R → IsAnchored D A R') ∧
      (∀ head, IsHeadFamily D A R head → IsHeadFamily D A R' head) ∧
      (∀ tail, IsTailFamily D A R tail → IsTailFamily D A R' tail)

/-- Property (H2) after `def:anchored` (line 5342): "A linkage with all starts and ends in `A` is
anchored, since we may take the trivial path `v` as the head at a start `v` and as the tail at an end
`v`, and trivial paths at distinct vertices are disjoint."

Formalization: a linkage `R` of `D` with `st(𝓡) ⊆ A` and `en(𝓡) ⊆ A` is anchored, and the trivial paths
`[v]` form a family of heads and a family of tails. -/
def item_H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ R : Finset (List V), IsLinkage D R → starts R ⊆ A → ends R ⊆ A →
      IsAnchored D A R ∧ IsHeadFamily D A R (fun v => [v]) ∧ IsTailFamily D A R (fun v => [v])

/-- Property (H3) after `def:anchored` (lines 5343-5345): "Let `𝓠₁` be a linkage whose paths start in
`A`, and let `𝓠₂` be a linkage whose paths end in `A`. If the starts of a linkage `𝓡` lie on pairwise
distinct paths of `𝓠₁` and the ends of `𝓡` lie on pairwise distinct paths of `𝓠₂`, then `𝓡` is anchored.
Indeed, we may take `Q[st(Q),v]` as the head at a start `v` on `Q ∈ 𝓠₁` and `Q[v,en(Q)]` as the tail at
an end `v` on `Q ∈ 𝓠₂`, since subpaths of distinct paths of a linkage are disjoint."

Formalization: `Q₁`, `Q₂`, `R` are linkages of `D` (`Q₁ = Q₂` is allowed); "the starts of `𝓡` lie on
pairwise distinct paths of `𝓠₁`": every start of `R` lies on a path of `Q₁`, and no path of `Q₁` contains
two distinct starts of `R`; likewise for the ends and `Q₂`. Conclusion: `R` is anchored, and for every
choice `q v ∈ Q₁` of the path through the start `v`, the paths `Q[st(Q), v] = densPrefixTo (q v) v` form a
family of heads; likewise `Q[v, en(Q)] = densSuffixFrom (q v) v` for the tails. -/
def item_H3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ Q₁ Q₂ R : Finset (List V),
      IsLinkage D Q₁ → (∀ Q ∈ Q₁, ∃ a ∈ A, StartsAt Q a) →
      IsLinkage D Q₂ → (∀ Q ∈ Q₂, ∃ a ∈ A, EndsAt Q a) → IsLinkage D R →
      (∀ v ∈ starts R, ∃ Q ∈ Q₁, v ∈ Q) →
      (∀ Q ∈ Q₁, ∀ u ∈ starts R, ∀ v ∈ starts R, u ∈ Q → v ∈ Q → u = v) →
      (∀ v ∈ ends R, ∃ Q ∈ Q₂, v ∈ Q) →
      (∀ Q ∈ Q₂, ∀ u ∈ ends R, ∀ v ∈ ends R, u ∈ Q → v ∈ Q → u = v) →
      IsAnchored D A R ∧
      (∀ q : V → List V, (∀ v ∈ starts R, q v ∈ Q₁ ∧ v ∈ q v) →
        IsHeadFamily D A R (fun v => densPrefixTo (q v) v)) ∧
      (∀ q : V → List V, (∀ v ∈ ends R, q v ∈ Q₂ ∧ v ∈ q v) →
        IsTailFamily D A R (fun v => densSuffixFrom (q v) v))

/-! ### The return lemma (`lem:return`, lines 5352-5391) -/

/-- `lem:return` (lines 5352-5360): "Let `w ≥ 1` be an integer, and let `W = 4w`. Let `S₁,…,S_m`, with
`m ≥ 3`, be the clusters and `𝓟₁,…,𝓟_{m-1}` the linkages of a path of well-linked sets of width `W` in
`D`. Let `𝓨` be an anchored linkage (see `def:anchored`) such that at least `W` paths of `𝓨` meet `A(S₁)`
and at least `W` paths of `𝓨` meet `B(S_m)`. ... Then every consistent restriction (see `rem:restrict`)
of the clusters `S₂,…,S_{m-1}` with the linkages `𝓟₂,…,𝓟_{m-2}` to width `w` is a good path of
well-linked sets of width `w` and length `m-3`. In particular, `D` contains a good path of this width and
length."

Formalization: the hypotheses are `IsReturnSetting` (with the standing assumption on `A`). Conclusion:
(1) every `q` that is a consistent restriction to width `w` of the clusters `S₂, …, S_{m-1}` of `p` with
the linkages `𝓟₂, …, 𝓟_{m-2}` (`IsConsistentRestriction p q (4w) w 2 (m-1)`, from `Paper.Defs.PrelimWL`) is a good path of well-linked sets
of width `w` in `D` with clusters `S₂, …, S_{m-1}`, that is, of length `(m-1) - 2 = m - 3`
(`IsGoodWLPath D q w 2 (m-1)`); (2) `HasGoodWLPath D w (m-3)`. As `m ≥ 3`, the subtractions are exact.
The sentence "For instance, this is the case if (D1) ... holds" is `lem_return.D1_suffices`. -/
def lem_return : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    (∀ q : WLData V, IsConsistentRestriction p q (4 * w) w 2 (m - 1) → IsGoodWLPath D q w 2 (m - 1)) ∧
    HasGoodWLPath D w (m - 3)

/-- `lem:return`, line 5356: "For instance, this is the case if (D1) of `def:entered` holds for `𝓨` and
this path of well-linked sets." Formalization: in the setting of the lemma without the two counting
hypotheses (the standing assumption on `A`, `w ≥ 1`, `m ≥ 3`, a path of well-linked sets `p` of width
`W = 4w` with clusters `S₁, …, S_m`, an anchored linkage `Y`), if (D1) holds for `Y` and `p`
(`EnteredD1 p (4w) 1 m Y`), then at least `4w` paths of `Y` meet `A(S₁)` and at least `4w` paths of `Y`
meet `B(S_m)`. -/
def lem_return.D1_suffices : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), A ⊆ D.verts → IsLinkedSet D A → 1 ≤ w → 3 ≤ m →
    IsWLPath D p (4 * w) 1 m → IsAnchored D A Y → EnteredD1 p (4 * w) 1 m Y →
    4 * w ≤ meetSetCount (p.A 1) Y ∧ 4 * w ≤ meetSetCount (p.B m) Y

/-- Proof of `lem:return`, line 5363: "Consistent restrictions exist by `rem:restrict`." Formalization:
in the setting of the lemma there is a consistent restriction of the clusters `S₂, …, S_{m-1}` with the
linkages `𝓟₂, …, 𝓟_{m-2}` to width `w`. -/
def lem_return.step_1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    ∃ q : WLData V, IsConsistentRestriction p q (4 * w) w 2 (m - 1)

/-- Proof of `lem:return`, lines 5364-5366 (the reduction): "To prove that each of them is good (see
`def:wl-path`), we consider sets `U ⊆ B(S_{m-1})` and `V ⊆ A(S₂)` with `|U| = |V| = s ≤ w`, and we show
that `D` contains a `U`-`V`-linkage of order `s`. The case `s = 0` is immediate. By Menger's Theorem
(`prop:menger`), it suffices to find a `U`-`V`-path in `D-Z` for every set `Z` of `z < s` vertices".

Formalization: in the setting of the lemma, if for all `U ⊆ B(S_{m-1})` and `X ⊆ A(S₂)` (the paper's `V`)
with `|U| = |X| ≤ w` and every vertex set `Z` with `|Z| < |U|`, the digraph `D - Z` contains a path from
`U` to `X`, then every consistent restriction of `S₂, …, S_{m-1}` to width `w` is a good path. The
sentence "The case `s = 0` is immediate" (line 5365) is folded into this step: for `|U| = 0` the hypothesis
on `D - Z` is vacuous (there is no `Z` with `|Z| < 0`), and the empty linkage is a `U`-`V`-linkage of
order `0`. -/
def lem_return.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    (∀ U ⊆ p.B (m - 1), ∀ X ⊆ p.A 2, U.card = X.card → U.card ≤ w →
      ∀ Z : Finset V, Z.card < U.card →
        ∃ Q, IsPath (D.deleteVerts Z) Q ∧ IsXYPath U X Q) →
    ∀ q : WLData V, IsConsistentRestriction p q (4 * w) w 2 (m - 1) → IsGoodWLPath D q w 2 (m - 1)

/-- Proof of `lem:return`, lines 5369-5374: "We first show that at most `z` vertices of `B(S_m)` are
unreachable from `U` in `D-Z`. ..."

Formalization: in the setting of the lemma, for `U ⊆ B(S_{m-1})` with `|U| ≤ w` and a vertex set `Z`
with `|Z| < |U|`, every set `B' ⊆ B(S_m)` of vertices none of which is reachable from `U` in `D - Z`
(no path of `D - Z` from a vertex of `U` to it; a vertex of `Z` is unreachable) has at most `|Z|`
elements. -/
def lem_return.step_3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    ∀ U ⊆ p.B (m - 1), U.card ≤ w → ∀ Z : Finset V, Z.card < U.card →
      ∀ B' ⊆ p.B m, (∀ b ∈ B', ¬ ∃ u ∈ U, Reachable (D.deleteVerts Z) u b) → B'.card ≤ Z.card

/-- Proof of `lem:return`, lines 5376-5382: "We now choose `W` distinct paths of `𝓨` that meet `B(S_m)`
... Thus, the set `A₁` of the vertices of `A` that are reachable from `U` in `D-Z` has size at least
`W-3z > z`, since `W = 4w` and `z < w`."

Formalization: in the setting of the lemma, for `U ⊆ B(S_{m-1})` with `|U| ≤ w` and `|Z| < |U|`, the set
`A₁ = reachableFromIn D Z U A` satisfies `|A₁| ≥ 4w - 3|Z|` (written `4w ≤ |A₁| + 3|Z|`, no truncated
subtraction) and `|A₁| > |Z|`. -/
def lem_return.step_4 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    ∀ U ⊆ p.B (m - 1), U.card ≤ w → ∀ Z : Finset V, Z.card < U.card →
      4 * w ≤ (reachableFromIn D Z U A).card + 3 * Z.card ∧
      Z.card < (reachableFromIn D Z U A).card

/-- Proof of `lem:return`, lines 5383-5384: "We apply the same argument in `D^rev` to the reverse of the
path of well-linked sets (see `lem:reverse`), with `V`, `S₁`, and the reversed heads in place of `U`,
`S_m`, and the tails. In this way, we obtain a set `A₂` of more than `z` vertices of `A` from which `V` is
reachable in `D-Z`."

Formalization: in the setting of the lemma, for `X ⊆ A(S₂)` (the paper's `V`) with `|X| ≤ w` and
`|Z| < |X|`, the set `A₂ = reachingIn D Z X A` of the vertices of `A` from which `X` is reachable in
`D - Z` has more than `|Z|` elements. -/
def lem_return.step_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    ∀ X ⊆ p.A 2, X.card ≤ w → ∀ Z : Finset V, Z.card < X.card →
      Z.card < (reachingIn D Z X A).card

/-- Proof of `lem:return`, lines 5386-5389: "If `A₁ ∩ A₂ ≠ ∅`, then we concatenate a path in `D-Z` from
`U` to a common vertex of `A₁` and `A₂` with a path in `D-Z` from this vertex to `V`. Otherwise, since `A`
is a linked set (`def:linked`), there are `z+1` disjoint paths from `z+1` vertices of `A₁` to `z+1`
vertices of `A₂`, and one of them avoids `Z`. We concatenate it with paths in `D-Z` from `U` to its start
and from its end to `V`. In both cases, we obtain a walk from `U` to `V` in `D-Z`, and hence a `U`-`V`-path
in `D-Z` by `obs:walk-path`."

Formalization: in the setting of the lemma, for `U ⊆ B(S_{m-1})` and `X ⊆ A(S₂)` (the paper's `V`) with
`|U| = |X| ≤ w` and a vertex set `Z` with `|Z| < |U|`, if `|A₁| > |Z|` and `|A₂| > |Z|` (with
`A₁ = reachableFromIn D Z U A`, `A₂ = reachingIn D Z X A`), then `D - Z` contains a path from `U` to `X`. -/
def lem_return.step_6 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)), IsReturnSetting D A w m p Y →
    ∀ U ⊆ p.B (m - 1), ∀ X ⊆ p.A 2, U.card = X.card → U.card ≤ w →
      ∀ Z : Finset V, Z.card < U.card →
        Z.card < (reachableFromIn D Z U A).card → Z.card < (reachingIn D Z X A).card →
        ∃ Q, IsPath (D.deleteVerts Z) Q ∧ IsXYPath U X Q

/-! ### The dense step (`lem:dense-anchored`, lines 5408-5427) -/

/-- `lem:dense-anchored` (lines 5408-5413): "Let `w,ℓ ≥ 1` be integers, and let `δ > 0` be such that
`1/δ` is an integer. Let `n_*(4w,δ)` and `γ(4w,δ)` be the values of `n_*` and `γ` in (eq:dense-params)
and (eq:gamma) at `(4w,ℓ+4,δ)`. Let `𝓠*` be an anchored linkage, and let `𝓡` be a `𝓠*`-minimal linkage of
order `c ≥ n_*(4w,δ)` with all starts and ends in `A` (see `def:anchored,def:minimal`). If at least
`γ(4w,δ)c` paths of `𝓠*` each meet at least `δc` paths of `𝓡`, then `D` contains a good path of
well-linked sets of width `w` and length `ℓ`."

Formalization: `δ` is real with `IsDensDelta δ` (`δ > 0`, `1/δ` an integer); `n_*(4w,δ)` and `γ(4w,δ)`
are `densNStar (4w) (ℓ+4) δ` and `densGamma (4w) (ℓ+4) δ`; `Qs` (the paper's `𝓠*`) is anchored (hence a
linkage of `D`); `R` is a linkage of `D` that is `𝓠*`-minimal (`IsLinkMinimal Qs R`, `def:minimal`), of
order `c`, with `st(𝓡), en(𝓡) ⊆ A`; the number of paths `Q ∈ Qs` with `meetCount Q R ≥ δc` is at least
`γ(4w,δ)c` (real comparisons). Conclusion: `HasGoodWLPath D w ℓ`. -/
def lem_dense_anchored : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w → 1 ≤ ℓ → IsDensDelta δ →
    ∀ (Qs R : Finset (List V)) (c : ℕ), IsAnchored D A Qs → IsLinkage D R → IsLinkMinimal Qs R →
      R.card = c → densNStar (4 * w) (ℓ + 4) δ ≤ c → starts R ⊆ A → ends R ⊆ A →
      densGamma (4 * w) (ℓ + 4) δ * c ≤ ((Qs.filter (fun Q => δ * c ≤ meetCount Q R)).card : ℝ) →
      HasGoodWLPath D w ℓ

/-- Proof of `lem:dense-anchored`, lines 5416-5420 (with step 1, lines 5416-5417, the definition of `𝓗`):
"Let `𝓗 ⊆ 𝓠*` consist of the paths of `𝓠*` that meet at least `δc` paths of `𝓡`. By hypothesis, we have
`|𝓗| ≥ γ(4w,δ)c`. We apply `cor:timed-dense` with `w₀ = 4w` and `L = ℓ+4` to the minimal pair `𝓡,𝓠*`,
with `𝓡` and `𝓗` in the roles of `𝓣` and `𝓥`. ... Hence, we obtain a path of well-linked sets of width
`4w` and length `ℓ+2` in `D(𝓡 ∪ 𝓗)`, with clusters `S₁,…,S_{ℓ+3}` and linkages `𝓟₁,…,𝓟_{ℓ+2}`, such
that (D1) of `def:entered` holds for some `𝓨 ∈ {𝓡,𝓗}`."

Formalization: in the setting of the lemma, with `H` the set of the paths of `Qs` that meet at least `δc`
paths of `R`, there is a path of well-linked sets `p` of width `4w` in the digraph `D(𝓡 ∪ 𝓗)`
(`linkGraph (R ∪ H)`, the union of the paths, Section 3.1) with clusters `p.S 1, …, p.S (ℓ+3)`, such that
(D1) (`EnteredD1`) holds for `R` or for `H`. The last hypothesis of the corollary checked at line 5419, "by
the choice of `𝓗`, at least `δc|𝓗|` pairs in `𝓡 × 𝓗` meet", is the separate step
`lem_dense_anchored.step_pairs`. -/
def lem_dense_anchored.step_2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w → 1 ≤ ℓ → IsDensDelta δ →
    ∀ (Qs R : Finset (List V)) (c : ℕ), IsAnchored D A Qs → IsLinkage D R → IsLinkMinimal Qs R →
      R.card = c → densNStar (4 * w) (ℓ + 4) δ ≤ c → starts R ⊆ A → ends R ⊆ A →
      ∀ H : Finset (List V), H = Qs.filter (fun Q => δ * c ≤ meetCount Q R) →
      densGamma (4 * w) (ℓ + 4) δ * c ≤ (H.card : ℝ) →
      ∃ p : WLData V, IsWLPath (linkGraph (R ∪ H)) p (4 * w) 1 (ℓ + 3) ∧
        (EnteredD1 p (4 * w) 1 (ℓ + 3) R ∨ EnteredD1 p (4 * w) 1 (ℓ + 3) H)

/-- Proof of `lem:dense-anchored`, line 5419: "The hypotheses of the corollary hold, since
`c ≥ n_*(4w,δ)`, `|𝓗| ≥ γ(4w,δ)c`, and, by the choice of `𝓗`, at least `δc|𝓗|` pairs in `𝓡 × 𝓗` meet."
The first two clauses are hypotheses of the lemma (and of `lem_dense_anchored.step_2`); the step formalized
is the third clause. Formalization: in the setting of the lemma, with `H` the set of the paths of `Qs` that
meet at least `δc` paths of `R` (`δ · c ≤ meetCount Q R`, reals), the number of pairs `(P, Q) ∈ R × H` with a
common vertex (`meetPairs R H`, as in `cor_timed_dense`) is at least `δ · c · |H|` (reals). The hypothesis
`|𝓗| ≥ γ(4w,δ)c` is not needed and not assumed. -/
def lem_dense_anchored.step_pairs : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w → 1 ≤ ℓ → IsDensDelta δ →
    ∀ (Qs R : Finset (List V)) (c : ℕ), IsAnchored D A Qs → IsLinkage D R → IsLinkMinimal Qs R →
      R.card = c → densNStar (4 * w) (ℓ + 4) δ ≤ c → starts R ⊆ A → ends R ⊆ A →
      ∀ H : Finset (List V), H = Qs.filter (fun Q => δ * c ≤ meetCount Q R) →
      δ * c * H.card ≤ ((meetPairs R H).card : ℝ)

/-- Proof of `lem:dense-anchored`, lines 5423-5424: "Moreover, `𝓨` is anchored. Indeed, `𝓡` is anchored
by property (H2) after `def:anchored`, as its starts and ends lie in `A`, and `𝓗` is anchored by property
(H1), as a sublinkage of the anchored linkage `𝓠*`." Formalization: in the setting of the lemma, with `H`
as in `lem_dense_anchored.step_2`, both `R` and `H` are anchored. -/
def lem_dense_anchored.step_5 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (A : Finset V), A ⊆ D.verts → IsLinkedSet D A →
    ∀ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w → 1 ≤ ℓ → IsDensDelta δ →
    ∀ (Qs R : Finset (List V)) (c : ℕ), IsAnchored D A Qs → IsLinkage D R → IsLinkMinimal Qs R →
      R.card = c → densNStar (4 * w) (ℓ + 4) δ ≤ c → starts R ⊆ A → ends R ⊆ A →
      ∀ H : Finset (List V), H = Qs.filter (fun Q => δ * c ≤ meetCount Q R) →
      IsAnchored D A R ∧ IsAnchored D A H

end Paper.Statements
