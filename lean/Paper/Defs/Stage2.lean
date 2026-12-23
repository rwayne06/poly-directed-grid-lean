import Paper.Defs.Density
import Paper.Defs.Time

/-!
# Stage 2: parameters, setting, normal form, rows and slices
(Section 12, first half: `sec:stage2` to `sec:stage2-cuts`, `main.tex` lines 6504-7376)

This file contains the definitions of the first half of Section 12: the closing parameters
(`def:closing-params`), the standing setting of the section (`sec:stage2-params`) and its successive
refinements (normalized base path, forward paths, rows, chain of cuts), strict paths and the normal form
of paths of well-linked sets, the index `f`, spaced sets (`def:normal-form`), the objects of the proof of
`lem:normalize`, the reversed path used in the proof of `lem:spaced-routing`, congestion and visits of
families of walks (`lem:close-congestion`), and the slices of `def:slice` with the splices of the proof
of `lem:slice-or-cycle`.

Conventions. As everywhere in the formalization, paths and walks are lists of vertices, linkages are
`Finset (List V)`, and a path (or walk) is regarded as the subgraph `listGraph` of its vertices and
arcs (line 6516: "we regard a walk as the subgraph formed by the vertices and arcs that it traverses";
for a family `𝓦` of walks, `D_𝓦 = linkGraph 𝓦`). The union `D((𝓢,𝓟) ∪ 𝓦)` of a path of well-linked
sets with clusters `S_a, …, S_b` and of the paths (or walks) of a family `𝓦` is
`linkUnion 𝓦 (p.part a b)` (lines 3507-3508: "the union of `D(𝓢,𝓟)` and of the paths of `𝓦`").

The parameters that the paper derives from the density parameters `n_*` and `γ` (which are real-valued
in `Paper.Defs.Density`) are real numbers here; that they are positive integers is a claim
(`sec_stage2_params.thresholds_pos_int`). Inside the setting, `r` is the natural number `|𝓡₀|`, which
equals `r₂` by the hypothesis `|𝓡₀| = r` of the setting, and `s = (2r+1)ℓ+4` is computed from it.
-/

namespace Paper.Defs

/-! ### Closing parameters (`def:closing-params`) -/

/-- `def:closing-params` (line 6561): "`L = ℓ+1`". -/
def closingL (ℓ : ℕ) : ℕ := ℓ + 1

/-- `def:closing-params` (line 6561): "`w₀ = 3w`". -/
def closingW0 (w : ℕ) : ℕ := 3 * w

/-- `def:closing-params` (line 6561): "`n₁ = 3·2^{12} w^3 L^2`". -/
def closingN1 (w ℓ : ℕ) : ℕ := 3 * 2 ^ 12 * w ^ 3 * closingL ℓ ^ 2

/-- `def:closing-params` (line 6561): "`δ = 1/(4n₁)`". A real number, since the density parameters of
`Paper.Defs.Density` take a real `δ`. -/
noncomputable def closingDelta (w ℓ : ℕ) : ℝ := 1 / (4 * (closingN1 w ℓ : ℝ))

/-- `def:closing-params` (line 6563): "Let `a(w₀,δ)`, `n_*(w₀,δ)`, and `γ(w₀,δ)` be the parameters
of (eq:dense-params) and (eq:gamma) at `(w₀,L,δ)`." This is `a(w₀,δ) = densA w₀ L δ`. -/
noncomputable def closingA (w ℓ : ℕ) : ℝ := densA (closingW0 w) (closingL ℓ) (closingDelta w ℓ)

/-- `def:closing-params` (lines 6563-6564): "`n_*(w₀,δ)` ... For brevity, we write `n_* = n_*(w₀,δ)`":
the density parameter `densNStar` at `(w₀, L, δ)`. -/
noncomputable def closingNStar (w ℓ : ℕ) : ℝ :=
  densNStar (closingW0 w) (closingL ℓ) (closingDelta w ℓ)

/-- `def:closing-params` (lines 6563-6564): "`γ(w₀,δ)` ... For brevity, we write `γ = γ(w₀,δ)`": the
density parameter `densGamma` at `(w₀, L, δ)`. -/
noncomputable def closingGamma (w ℓ : ℕ) : ℝ :=
  densGamma (closingW0 w) (closingL ℓ) (closingDelta w ℓ)

/-- `def:closing-params` (line 6567): the closing threshold "`r₂ = r₂(w,ℓ) = 2n_*`" (real-valued; its
integrality is part of `sec_stage2_params.thresholds_pos_int`). -/
noncomputable def closingR2 (w ℓ : ℕ) : ℝ := 2 * closingNStar w ℓ

/-- `def:closing-params` (line 6567): the closing threshold "`w₂' = w₂'(w,ℓ) = 2γr₂`". -/
noncomputable def closingW2 (w ℓ : ℕ) : ℝ := 2 * closingGamma w ℓ * closingR2 w ℓ

/-- `def:closing-params` (line 6571): "`s = (2r₂+1)ℓ+4`" (real-valued, since `r₂` is; inside the
setting, the natural number `Stage2Setting.s` is used). -/
noncomputable def closingS (w ℓ : ℕ) : ℝ := (2 * closingR2 w ℓ + 1) * ℓ + 4

/-- `def:closing-params` (line 6571): the formula "`s = (2r+1)ℓ+4`" as a function of natural numbers `r`
and `ℓ`. Inside the setting, `Stage2Setting.s` is this formula at `r = |𝓡₀| = r₂` and the fixed `ℓ`; the
caption of `fig:stage2-splice` (line 7299) evaluates it at the sample values `r = 1`, `ℓ = 2`
(`fig_stage2_splice.caption_sample`), which lie outside the setting. -/
def stage2SOf (r ℓ : ℕ) : ℕ := (2 * r + 1) * ℓ + 4

/-- `def:closing-params` (line 6571): "`h₀ = n₁/(4w₀) = 2^{10} w^2 L^2`". Formalization: the second
expression `2^{10} w^2 L^2`, a natural number; the equality with `n₁/(4w₀)` (real division, for
`w ≥ 1`) is the claim `def_closing_params.h0_eq`. It is equivalent, for `w ≥ 1`, to the first identity
`n₁ = 4w₀h₀` of `eq:stage2-hole-reserves` (line 6604), which is the separate claim
`eq_stage2_hole_reserves.n1_eq` (line 8050: "Its first identity is the definition of `h₀`"). This avoids
the truncated division of `ℕ`. -/
def closingH0 (w ℓ : ℕ) : ℕ := 2 ^ 10 * w ^ 2 * closingL ℓ ^ 2

/-- `def:closing-params` (line 6571): "`K₂ = 2^6 wL`". -/
def closingK2 (w ℓ : ℕ) : ℕ := 2 ^ 6 * w * closingL ℓ

/-- `def:closing-params` (line 6571): "`m₁ = 2^{20} w^5 L^2`". -/
def closingM1 (w ℓ : ℕ) : ℕ := 2 ^ 20 * w ^ 5 * closingL ℓ ^ 2

/-- `def:closing-params` (line 6572): "`P = 4K₂`" (an integer, not the joining linkages `𝓟`). -/
def closingP (w ℓ : ℕ) : ℕ := 4 * closingK2 w ℓ

/-- `def:closing-params` (line 6572): "`b = 4r₂+4m₁`" (real-valued, since `r₂` is). -/
noncomputable def closingB (w ℓ : ℕ) : ℝ := 4 * closingR2 w ℓ + 4 * closingM1 w ℓ

/-- `def:closing-params` (line 6572): "`g = h₀L`". -/
def closingG (w ℓ : ℕ) : ℕ := closingH0 w ℓ * closingL ℓ

/-- `def:closing-params` (line 6567): the closing threshold "`ℓ₂' = ℓ₂'(w,ℓ) = (P+2)(bg+s)`"
(real-valued). -/
noncomputable def closingEll2 (w ℓ : ℕ) : ℝ :=
  ((closingP w ℓ : ℝ) + 2) * (closingB w ℓ * closingG w ℓ + closingS w ℓ)

/-! ### Families of walks (`lem:close-congestion`, `lem:close-rows`) -/

variable {V : Type} [DecidableEq V]

/-- Line 6545 ("return walks of vertex congestion at most `3`, that is, every vertex belongs to at
most three of these walks") and `lem:close-congestion` (line 6941: "every vertex of `D` is traversed
by at most three walks of `𝓦`"). `CongestionAtMost 𝓦 c`: every vertex lies on at most `c` walks of
the finite family `𝓦` (walks are counted, not visits). Walks of `D` traverse only vertices of `D`, so
"every vertex of `D`" and "every vertex" agree. -/
def CongestionAtMost (W : Finset (List V)) (c : ℕ) : Prop :=
  ∀ v : V, (W.filter (fun Q => v ∈ Q)).card ≤ c

/-- `lem:close-congestion` (line 6941): "no walk of `𝓦` traverses a vertex of `D(𝓢'',𝓟'')` at a
position other than its first and its last", and `lem:close-rows` (line 7024: "each walk visits
`D₀[I]` only at its first and last positions"). `VisitsOnlyAtEnds Q X`: every position `k` of the walk
`Q = v₀, …, vₙ` whose vertex lies in `X` is `0` or `n`. -/
def VisitsOnlyAtEnds (Q : List V) (X : Finset V) : Prop :=
  ∀ (k : ℕ) (v : V), Q[k]? = some v → v ∈ X → k = 0 ∨ k + 1 = Q.length

open Classical in
/-- Proof of `lem:close-rows` (line 7013): "let `X₁(R)` be the path of `𝓧₁` that starts at `en(R)`".
`linkPathFrom X o`, for `o = some x`: a path of `X` whose first vertex is `x` (unique if `X` is a
linkage, since distinct paths of a linkage have distinct starts); the empty list if there is none
(never used: the statements supply `x ∈ st(X)`). -/
noncomputable def linkPathFrom (X : Finset (List V)) (o : Option V) : List V :=
  if h : ∃ Q ∈ X, Q.head? = o then Classical.choose h else []

open Classical in
/-- Proof of `lem:close-rows` (line 7013): "let `X₂(R)` be the path of `𝓧₂` that ends at `st(R)`".
`linkPathTo X o`, for `o = some y`: a path of `X` whose last vertex is `y` (unique for a linkage);
the empty list if there is none (never used). -/
noncomputable def linkPathTo (X : Finset (List V)) (o : Option V) : List V :=
  if h : ∃ Q ∈ X, Q.getLast? = o then Classical.choose h else []

/-- Proof of `lem:close-rows` (lines 7014-7021), case (a): the return walk
"`W_R = X₂(R)·R·X₁(R)`", where `X₂(R)` is the path of `𝓧₂` that ends at `st(R)` and `X₁(R)` the path of
`𝓧₁` that starts at `en(R)`; `·` is `concat` (the common vertex taken once). -/
noncomputable def closeRowsWalkA (X1 X2 : Finset (List V)) (R : List V) : List V :=
  concat (concat (linkPathTo X2 R.head?) R) (linkPathFrom X1 R.getLast?)

/-- Proof of `lem:close-rows` (lines 7014-7021), case (b): the return walk
"`W_R = R[z_R, en(R)]·X₁(R)`", with `R[z_R, en(R)] = densSuffixFrom R z_R` (the list from the first
occurrence of `z_R`; `z_R` occurs once on the path `R`) and the chosen vertex `z_R = z R`. -/
noncomputable def closeRowsWalkB (X1 : Finset (List V)) (z : List V → V) (R : List V) : List V :=
  concat (densSuffixFrom R (z R)) (linkPathFrom X1 R.getLast?)

/-! ### Strict paths, normal form, index, spaced sets (`def:normal-form`) -/

/-- `def:normal-form` (line 6618): "It is strict if every vertex of each `S_i` lies on an
`A(S_i)`-`B(S_i)`-path in `S_i`." For the clusters `S_a, …, S_b` of `p` (the paper numbers them
`S₀, …, S_p`; the shifted numbering of line 3510 is allowed so that parts can be stated). That `p` is a
path of well-linked sets is stated separately (`IsWLPath`). -/
def IsStrict (p : WLData V) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i ≤ b → ∀ v ∈ (p.S i).verts,
    ∃ Q, IsPath (p.S i) Q ∧ IsXYPath (p.A i) (p.B i) Q ∧ v ∈ Q

/-- `def:normal-form` (line 6619): "It is in normal form if it is strict and every joining path is a
single arc." Reading: a single arc is a path with exactly one arc, that is, a list of two vertices. -/
def IsNormalForm (p : WLData V) (a b : ℕ) : Prop :=
  IsStrict p a b ∧ ∀ i, a ≤ i → i < b → ∀ Q ∈ p.P i, Q.length = 2

open Classical in
/-- `def:normal-form` (line 6621): "If the path is in normal form, we write `D₀` for its union, and for
every vertex `v ∈ V(S_i)`, we let `f(v) = i` and call it the index of `v`." For the clusters
`S₀, …, S_len` of `p`: the least `i ≤ len` with `v ∈ V(S_i)`. For a path of well-linked sets the clusters
are disjoint, so this is the unique such `i` (`sec_stage2_base.f_well_defined`). Junk value `0` for a
vertex outside all clusters: the paper defines `f` only on `V(D₀)` (line 7136), and every statement uses
it only there. -/
noncomputable def nfIndex (p : WLData V) (len : ℕ) (v : V) : ℕ :=
  if h : ∃ i, i ≤ len ∧ v ∈ (p.S i).verts then Nat.find h else 0

/-- `def:normal-form` (line 6623): "A set `X ⊆ V(D₀)` is spaced if `|f(x)-f(x')| ≥ 2` for all distinct
`x, x' ∈ X`." For the path `p` with clusters `S₀, …, S_len`, `D₀ = p.part 0 len`; the absolute value is
taken in `ℤ`. The condition `X ⊆ V(D₀)` is part of the notion. -/
def IsSpaced (p : WLData V) (len : ℕ) (X : Finset V) : Prop :=
  X ⊆ (p.part 0 len).verts ∧
    ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → 2 ≤ |(nfIndex p len x : ℤ) - (nfIndex p len x' : ℤ)|

/-- `lem:spaced-routing` (line 6725): "`min f(X)`". The least index of a vertex of the non-empty set
`X`; junk value `0` for `X = ∅` (never used: the statements have `|X| ≥ 1`). -/
noncomputable def nfMinIdx (p : WLData V) (len : ℕ) (X : Finset V) : ℕ :=
  if h : X.Nonempty then (X.image (nfIndex p len)).min' (h.image _) else 0

/-- `lem:spaced-routing` (line 6725): "`max f(Y)`". The largest index of a vertex of the non-empty set
`Y`; junk value `0` for `Y = ∅` (never used). -/
noncomputable def nfMaxIdx (p : WLData V) (len : ℕ) (Y : Finset V) : ℕ :=
  if h : Y.Nonempty then (Y.image (nfIndex p len)).max' (h.image _) else 0

/-! ### The construction in the proof of `lem:normalize` -/

/-- Proof of `lem:normalize` (lines 6693-6697): "For every `Q ∈ 𝓟_i`, let `α_Q` be its second vertex
... let `G₀ = S₀` ... and, for `1 ≤ i ≤ p`, let `G_i = S_i ∪ ⋃_{Q ∈ 𝓟_{i-1}} Q[α_Q, en(Q)]`."
Formalization: `Q[α_Q, en(Q)]` is the tail of the list `Q` (the path without its first vertex), and
the union is the union of digraphs (vertices and arcs). -/
def normG (p : WLData V) (i : ℕ) : Digraph V :=
  if i = 0 then p.S 0 else (p.S i).union (linkGraph ((p.P (i - 1)).image List.tail))

/-- Proof of `lem:normalize` (lines 6695-6697): "`A'₀ = A(S₀)` ... and, for `1 ≤ i ≤ p`,
`A'_i = {α_Q | Q ∈ 𝓟_{i-1}}`", where `α_Q` is the second vertex of `Q`, that is, the first vertex of
its tail. -/
def normA (p : WLData V) (i : ℕ) : Finset V :=
  if i = 0 then p.A 0 else starts ((p.P (i - 1)).image List.tail)

omit [DecidableEq V] in
/-- Helper for `unionXYPaths` (not a claim of the paper): both ends of a traversed arc are entries
of the list. -/
theorem mem_of_mem_listArcs {Q : List V} {e : V × V} (h : e ∈ listArcs Q) :
    e.1 ∈ Q ∧ e.2 ∈ Q :=
  ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

open Classical in
/-- Proof of `lem:normalize` (line 6706): "Let `S'_i` be the union of all `A'_i`-`B(S_i)`-paths in
`G_i`". `unionXYPaths G X Y`: the subgraph of `G` whose vertices are the vertices of the `X`-`Y`-paths
of `G` and whose arcs are the arcs of these paths (reading: the union of the paths as subgraphs, not
the induced subgraph; inventory reading of `lem_normalize`). -/
noncomputable def unionXYPaths (G : Digraph V) (X Y : Finset V) : Digraph V where
  verts := G.verts.filter (fun v => ∃ Q, IsPath G Q ∧ IsXYPath X Y Q ∧ v ∈ Q)
  arcs := G.arcs.filter (fun e => ∃ Q, IsPath G Q ∧ IsXYPath X Y Q ∧ e ∈ listArcs Q)
  arcs_sub := by
    intro e he
    obtain ⟨he, Q, hQ, hXY, heQ⟩ := Finset.mem_filter.1 he
    have h := G.arcs_sub e he
    exact ⟨Finset.mem_filter.2 ⟨h.1, Q, hQ, hXY, (mem_of_mem_listArcs heQ).1⟩,
      Finset.mem_filter.2 ⟨h.2, Q, hQ, hXY, (mem_of_mem_listArcs heQ).2⟩⟩
  loopless := fun e he => G.loopless e (Finset.mem_filter.1 he).1

/-- Proof of `lem:normalize` (line 6706): the new cluster `S'_i`, "the union of all
`A'_i`-`B(S_i)`-paths in `G_i`, with `A'_i` and `B(S_i)` as its interfaces". -/
noncomputable def normS (p : WLData V) (i : ℕ) : Digraph V :=
  unionXYPaths (normG p i) (normA p i) (p.B i)

/-- Proof of `lem:normalize` (lines 6693-6694, 6706, 6710): the new path `(𝓢',𝓟')`: clusters `S'_i`,
interfaces `A'_i` and `B(S_i)`, and "We keep the first arc of `Q` as the corresponding path of
`𝓟'_i`", that is, `𝓟'_i = {Q[st(Q), α_Q] | Q ∈ 𝓟_i}`, the first two vertices of each `Q` (`List.take 2`). -/
noncomputable def normData (p : WLData V) : WLData V where
  S := normS p
  A := normA p
  B := p.B
  P := fun i => (p.P i).image (List.take 2)

/-! ### The reversed path (`lem:reverse`, used in the proof of `lem:spaced-routing`) -/

/-- `lem:reverse` (lines 3543-3547), as used at lines 6902-6904: "we reverse every cluster and every
joining path of a path of well-linked sets, reverse the order of its clusters, and exchange the two
interfaces of each cluster". For the clusters `S₀, …, S_len`: the `i`-th cluster of the reversed path
is `S_{len-i}^rev`, with interfaces `A = B(S_{len-i})` and `B = A(S_{len-i})`, and its `i`-th linkage
is `𝓟_{len-1-i}^rev` (from `A(S_{len-i})` to `B(S_{len-1-i})`). Only the indices `0 ≤ i ≤ len` (and
`i < len` for the linkages) are meaningful. -/
def WLData.revPath (p : WLData V) (len : ℕ) : WLData V where
  S := fun i => (p.S (len - i)).rev
  A := fun i => p.B (len - i)
  B := fun i => p.A (len - i)
  P := fun i => linkRev (p.P (len - 1 - i))

/-! ### The setting of the section (`sec:stage2-params`) -/

/-- `sec:stage2-params` (lines 6579-6588): "From now on, and up to the end of the proof of
`thm:closing`, we work in the following setting. We fix `w`, `ℓ`, and the parameters of
`def:closing-params`. We also fix the base path `(𝓢,𝓟)`, of width `w' ≥ w₂'` and length `ℓ' ≥ ℓ₂'`,
and the linkage `𝓚`, as in the first assertion of `thm:closing`. Let `r = r₂`, `h = w₂'`,
`𝓡₀ ⊆ 𝓚` with `|𝓡₀| = r`, `D̄ = D((𝓢,𝓟) ∪ 𝓡₀)`, where `𝓡₀` is chosen arbitrarily."

Formalization: the hypotheses of the first assertion of `thm:closing` (`w ≥ 1`, `ℓ ≥ 2`, a path of
well-linked sets `base` of width `w'` and length `ℓ'` in `D` with clusters `S₀, …, S_ℓ'`, `w' ≥ w₂'`,
`ℓ' ≥ ℓ₂'`, a `B(S_ℓ')`-`A(S₀)`-linkage `𝓚` of `D` of order at least `r₂`), together with the choice of
`𝓡₀ ⊆ 𝓚` with `|𝓡₀| = r₂`. The inequalities between the real thresholds and the natural numbers are
taken in `ℝ`. Every statement of the section that depends on the setting quantifies over all such
structures. -/
structure Stage2Setting (V : Type) [DecidableEq V] where
  /-- The digraph `D` of `thm:closing`. -/
  D : Digraph V
  /-- The width `w` of the cycle to be found. -/
  w : ℕ
  /-- The length `ℓ` of the cycle to be found. -/
  ℓ : ℕ
  /-- `thm:closing`: "Let `w ≥ 1`". -/
  hw : 1 ≤ w
  /-- `thm:closing`: "and `ℓ ≥ 2` be integers". -/
  hℓ : 2 ≤ ℓ
  /-- The base path `(𝓢,𝓟)` as given (before normalization). -/
  base : WLData V
  /-- The width `w'` of the base path. -/
  w' : ℕ
  /-- The length `ℓ'` of the base path. -/
  ℓ' : ℕ
  /-- `thm:closing`: "`(𝓢,𝓟)` be a path of well-linked sets of width `w'` ... and length `ℓ'` in `D`,
  with clusters `S₀, …, S_ℓ'`". -/
  hbase : IsWLPath D base w' 0 ℓ'
  /-- `thm:closing`: "`w' ≥ w₂'`". -/
  hw' : closingW2 w ℓ ≤ (w' : ℝ)
  /-- `thm:closing`: "`ℓ' ≥ ℓ₂'`". -/
  hℓ' : closingEll2 w ℓ ≤ (ℓ' : ℝ)
  /-- The linkage `𝓚` of `thm:closing`. -/
  K : Finset (List V)
  /-- `thm:closing`: "`𝓚` is a `B(S_ℓ')`-`A(S₀)`-linkage ... in `D`". -/
  hK : IsXYLinkage D (base.B ℓ') (base.A 0) K
  /-- `thm:closing`: "of order at least `r₂`". -/
  hKcard : closingR2 w ℓ ≤ (K.card : ℝ)
  /-- The linkage `𝓡₀ ⊆ 𝓚` with `|𝓡₀| = r`. -/
  R0 : Finset (List V)
  /-- Line 6584: "`𝓡₀ ⊆ 𝓚`". -/
  hR0 : R0 ⊆ K
  /-- Line 6584: "with `|𝓡₀| = r`", where `r = r₂`. -/
  hR0card : (R0.card : ℝ) = closingR2 w ℓ

namespace Stage2Setting

variable (σ : Stage2Setting V)

/-- Line 6584: "`r = r₂`". Formalization: the natural number `|𝓡₀|`, which equals `r₂` by the field
`hR0card` ("`𝓡₀ ⊆ 𝓚` with `|𝓡₀| = r`"). -/
def r : ℕ := σ.R0.card

/-- `def:closing-params` (line 6561): "`w₀ = 3w`", for the fixed `w` of the setting. -/
def w0 : ℕ := closingW0 σ.w

/-- `def:closing-params` (line 6571): "`s = (2r₂+1)ℓ+4`", computed from the natural number `r = r₂`
by the formula `stage2SOf` (`sec_stage2_params.setting_values` states `s = closingS w ℓ`). -/
def s : ℕ := stage2SOf σ.r σ.ℓ

/-- `def:closing-params` (line 6572): "`b = 4r₂+4m₁`", computed from `r = r₂`. -/
def b : ℕ := 4 * σ.r + 4 * closingM1 σ.w σ.ℓ

/-- Line 6584: "`D̄ = D((𝓢,𝓟) ∪ 𝓡₀)`", the union of the base path as given and of the paths of `𝓡₀`.
Line 6586: "`D̄` is defined from the base path as given, so it does not change when we normalize the
base path". -/
def Dbar : Digraph V := linkUnion σ.R0 (σ.base.part 0 σ.ℓ')

/-- Line 6588: "In the rest of this section, a cycle is a cycle of well-linked sets of width `w` and
length `ℓ` in `D̄`." `σ.HasCycle` says that such a cycle exists ("there is a cycle"). -/
def HasCycle : Prop := HasWLCycle σ.Dbar σ.w σ.ℓ

end Stage2Setting

/-- Lines 6714-6719: "we apply `lem:normalize` to the base path and replace it by the path in normal
form that the lemma provides. We keep the notation `S_i`, `A(S_i)`, `B(S_i)`, and `𝓟_i` for the new
clusters, interfaces, and linkages. The width `w'`, the length `ℓ'`, and the sets `A(S₀)` and `B(S_ℓ')`
do not change ... the union `D₀` of the new base path is a subgraph of the union of the old one ...
From now on, `D₀`, the index `f`, the parts `D₀[I]`, and spaced sets refer to the base path in normal
form."

Formalization: the setting together with a path `nf` of well-linked sets in normal form in `D` of
width `w'` and length `ℓ'`, with the properties provided by `lem:normalize`. -/
structure Stage2Normal (V : Type) [DecidableEq V] extends Stage2Setting V where
  /-- The base path in normal form. -/
  nf : WLData V
  /-- `lem:normalize`: a path of well-linked sets in `D` of width `w'` and length `ℓ'`. -/
  hnf : IsWLPath D nf w' 0 ℓ'
  /-- `lem:normalize`: in normal form. -/
  hnf_normal : IsNormalForm nf 0 ℓ'
  /-- `lem:normalize`: "`A(S'₀) = A(S₀)`". -/
  hnf_A : nf.A 0 = base.A 0
  /-- `lem:normalize`: "`B(S'_p) = B(S_p)`". -/
  hnf_B : nf.B ℓ' = base.B ℓ'
  /-- `lem:normalize`: "`D(𝓢',𝓟') ⊆ D(𝓢,𝓟)`". -/
  hnf_sub : (nf.part 0 ℓ').IsSubgraph (base.part 0 ℓ')

namespace Stage2Normal

variable (τ : Stage2Normal V)

/-- `def:normal-form` (line 6621): `D₀`, the union of the base path in normal form. -/
def D0 : Digraph V := τ.nf.part 0 τ.ℓ'

/-- `def:normal-form` (line 6621): the index `f` on `V(D₀)` (see `nfIndex`; junk `0` outside). -/
noncomputable def f (v : V) : ℕ := nfIndex τ.nf τ.ℓ' v

/-- `def:normal-form` (line 6623): spaced sets of the base path in normal form. -/
def Spaced (X : Finset V) : Prop := IsSpaced τ.nf τ.ℓ' X

/-- `lem:spaced-routing` (line 6725): "`min f(X)`", for the base path in normal form (see `nfMinIdx`;
junk value `0` for `X = ∅`, never used). -/
noncomputable def minIdx (X : Finset V) : ℕ := nfMinIdx τ.nf τ.ℓ' X

/-- `lem:spaced-routing` (line 6725): "`max f(Y)`", for the base path in normal form (see `nfMaxIdx`;
junk value `0` for the empty set, never used). -/
noncomputable def maxIdx (X : Finset V) : ℕ := nfMaxIdx τ.nf τ.ℓ' X

end Stage2Normal

/-- Lines 6965-6968 (forward paths): "Since `h ≤ w'` by (eq:stage2-reserves), we can choose subsets of
`A(S₀)` and of `B(S_ℓ')` of size `h` and join them by an `A(S₀)`-`B(S_ℓ')`-linkage `𝓕` of order `h` in
`D₀`. We call the paths of `𝓕` the forward paths."

Formalization: the normalized setting together with an `A(S₀)`-`B(S_ℓ')`-linkage `F` of the digraph
`D₀` with `|F| = h = w₂'` (equality in `ℝ`). -/
structure Stage2Forward (V : Type) [DecidableEq V] extends Stage2Normal V where
  /-- The forward paths `𝓕`. -/
  F : Finset (List V)
  /-- Line 6967: "an `A(S₀)`-`B(S_ℓ')`-linkage `𝓕` ... in `D₀`". -/
  hF : IsXYLinkage (nf.part 0 ℓ') (nf.A 0) (nf.B ℓ') F
  /-- Line 6967: "of order `h`", where `h = w₂'`. -/
  hFcard : (F.card : ℝ) = closingW2 w ℓ

/-- Lines 6975-6977 (rows): "By `lem:reroute-exists`, applied with `G = D₀` and `G₀ = D(𝓕)`, we reroute
`𝓡₀` to a linkage `𝓡` that is both `D₀`-minimal and `𝓕`-minimal. We call the paths of `𝓡` the rows."

Formalization: the setting with forward paths together with a linkage `R` obtained by rerouting `𝓡₀`
against `D₀` (`IsRerouting`: a `D₀`-minimal linkage of `D(𝓡₀ ∪ D₀)` with the same order, set of
starts and set of ends as `𝓡₀`) that is also `𝓕`-minimal (`IsLinkMinimal F R`). -/
structure Stage2Rows (V : Type) [DecidableEq V] extends Stage2Forward V where
  /-- The rows `𝓡`. -/
  R : Finset (List V)
  /-- Line 6976: `𝓡` is obtained by rerouting `𝓡₀` against `D₀` (`lem:reroute-exists` with `G = D₀`). -/
  hR : IsRerouting R0 (nf.part 0 ℓ') R
  /-- Line 6976: "`𝓕`-minimal". -/
  hRF : IsLinkMinimal F R

namespace Stage2Rows

variable (τ : Stage2Rows V)

/-- Line 7131: "`Γ = D(𝓡 ∪ D₀)`" (`def:residual` with `G = D₀`). -/
def Gamma : Digraph V := linkUnion τ.R τ.D0

/-- Line 7132: "`𝓝` is the residual digraph of `𝓡` and `D₀`". -/
def N : Digraph (V × Bool) := residual τ.R τ.D0

/-- `def:cuts` with `G = D₀`: `Bef(Ω)`. -/
def Bef (Ω : Finset (V × Bool)) : Finset V := befSet τ.R τ.D0 Ω

/-- `def:cuts` with `G = D₀`: `X(Ω)`. -/
def Xs (Ω : Finset (V × Bool)) : Finset V := xSet τ.R τ.D0 Ω

/-- `def:cuts` with `G = D₀`: `Ω` is closed (includes `Ω ⊆ V(𝓝)`). -/
def Closed (Ω : Finset (V × Bool)) : Prop := IsClosedSet τ.R τ.D0 Ω

/-- `def:cuts` with `G = D₀`: `Ω` is a cut of `𝓝` (includes `Ω ⊆ V(𝓝)`). -/
def Cut (Ω : Finset (V × Bool)) : Prop := IsCut τ.R τ.D0 Ω

/-- `def:slice` (S1) (line 7141): "at most `2r` clusters `S_i` with `i ≤ m` contain a vertex of
`Bef(Ω)`". Readings: `m` is an integer (line 7138: "let `m` be an integer"); clusters exist only for
`i ∈ [0, ℓ']`, so the count is over the indices `i ∈ [0, ℓ']` with `i ≤ m` and `V(S_i) ∩ Bef(Ω) ≠ ∅`;
clusters are counted, not vertices (caption of `fig:stage2-slice`). -/
def S1 (Ω : Finset (V × Bool)) (m : ℤ) : Prop :=
  ((Finset.range (τ.ℓ' + 1)).filter
    (fun i : ℕ => (i : ℤ) ≤ m ∧ ∃ v ∈ (τ.nf.S i).verts, v ∈ τ.Bef Ω)).card ≤ 2 * τ.r

/-- `def:slice` (S2) (line 7142): "at most `2r` clusters `S_i` with `i ≥ m+3` contain a vertex outside
`Bef(Ω)`". Readings as for `S1`: the count is over `i ∈ [0, ℓ']` with `i ≥ m+3` and
`V(S_i) ⊄ Bef(Ω)`. -/
def S2 (Ω : Finset (V × Bool)) (m : ℤ) : Prop :=
  ((Finset.range (τ.ℓ' + 1)).filter
    (fun i : ℕ => m + 3 ≤ (i : ℤ) ∧ ∃ v ∈ (τ.nf.S i).verts, v ∉ τ.Bef Ω)).card ≤ 2 * τ.r

/-- `def:slice` (lines 7144-7145): "A slice at `m` is a closed set `Ω ⊆ V(𝓝)` with `|X(Ω)| ≤ 2r` that
has (S1) and (S2) at `m`." (`Closed` includes `Ω ⊆ V(𝓝)`.) -/
def IsSlice (Ω : Finset (V × Bool)) (m : ℤ) : Prop :=
  τ.Closed Ω ∧ (τ.Xs Ω).card ≤ 2 * τ.r ∧ τ.S1 Ω m ∧ τ.S2 Ω m

/-- `lem:slice-or-cycle` (line 7201): "all but fewer than `w₀` rows are simple at each slice". The set of
the rows (paths of `𝓡`) that are not simple at `Ω` (`IsSimpleAt`, `def:cuts`, line 4208); the lemma's
condition is `|nonSimple Ω| < w₀`. -/
noncomputable def nonSimple (Ω : Finset (V × Bool)) : Finset (List V) :=
  open Classical in τ.R.filter (fun Q => ¬ IsSimpleAt Q Ω)

/-- `lem:close-rows` (a) (line 6995): "no row of `𝓡'` has a vertex in `D₀[I]`", for `I = [y₁, y₂]`. -/
def CloseRowsCaseA (y1 y2 : ℕ) (R' : Finset (List V)) : Prop :=
  ∀ Q ∈ R', ∀ v ∈ Q, v ∉ (τ.nf.part y1 y2).verts

/-- `lem:close-rows` (b) (line 6996): "every `R ∈ 𝓡'` has a vertex `z_R ∈ B(S_{y₂})` such that
`R[z_R, en(R)]` meets `D₀[I]` only in `z_R`", with the vertices `z_R = z R` given by a function `z`
(as chosen in the proof). `R[z_R, en(R)]` is `densSuffixFrom R z_R`. -/
def CloseRowsCaseB (y1 y2 : ℕ) (R' : Finset (List V)) (z : List V → V) : Prop :=
  ∀ Q ∈ R', z Q ∈ τ.nf.B y2 ∧ z Q ∈ Q ∧
    ∀ x ∈ densSuffixFrom Q (z Q), x ∈ (τ.nf.part y1 y2).verts → x = z Q

/-- Proof of `lem:close-rows` (lines 7007-7008): "The result is a linkage `𝓧₁` of order `w₀` from
`en(𝓡')` to `A(S_{y₁})` that lies in `D₀[0,y₁]` and meets `D₀[I]` only at its ends." Formalization: an
`en(𝓡')`-`A(S_{y₁})`-linkage of `D₀[0,y₁]` of order `w₀` with set of starts `en(𝓡')`, every vertex of
whose paths in `D₀[y₁,y₂]` is the last vertex of its path. -/
def IsAuxX1 (y1 y2 : ℕ) (R' X1 : Finset (List V)) : Prop :=
  IsXYLinkage (τ.nf.part 0 y1) (ends R') (τ.nf.A y1) X1 ∧ X1.card = τ.w0 ∧ starts X1 = ends R' ∧
    ∀ Q ∈ X1, ∀ v ∈ Q, v ∈ (τ.nf.part y1 y2).verts → EndsAt Q v

/-- Proof of `lem:close-rows` (lines 7009-7010): "The result is a linkage `𝓧₂` of order `w₀` from
`B(S_{y₂})` to `st(𝓡')` that lies in `D₀[y₂,ℓ']` and meets `D₀[I]` only at its starts." -/
def IsAuxX2 (y1 y2 : ℕ) (R' X2 : Finset (List V)) : Prop :=
  IsXYLinkage (τ.nf.part y2 τ.ℓ') (τ.nf.B y2) (starts R') X2 ∧ X2.card = τ.w0 ∧
    ends X2 = starts R' ∧ ∀ Q ∈ X2, ∀ v ∈ Q, v ∈ (τ.nf.part y1 y2).verts → StartsAt Q v

/-- Proof of `lem:close-rows` (lines 7014-7021): "We now form the return walks `W_R`". `W` is the
family `{W_R | R ∈ 𝓡'}` for the auxiliary linkage `𝓧₁`: in case (a), with an auxiliary linkage `𝓧₂`,
`W_R = X₂(R)·R·X₁(R)`; in case (b), with chosen vertices `z_R`, `W_R = R[z_R,en(R)]·X₁(R)`. -/
def IsReturnWalkFamily (y1 y2 : ℕ) (R' X1 W : Finset (List V)) : Prop :=
  (∃ X2, τ.CloseRowsCaseA y1 y2 R' ∧ τ.IsAuxX2 y1 y2 R' X2 ∧
      W = R'.image (closeRowsWalkA X1 X2)) ∨
    (∃ z, τ.CloseRowsCaseB y1 y2 R' z ∧ W = R'.image (closeRowsWalkB X1 z))

/-- Proof of `lem:slice-or-cycle` (lines 7317-7318): "We call a vertex `v` of `Γ` high if `v ∈ V(D₀)`
and `f(v) > m`, and low otherwise. We let `H_m = {v^-, v^+ | v is high}` be the set of the copies of
the high vertices." Since `V(D₀) ⊆ V(Γ)`, the high vertices are the vertices of `D₀` of index greater
than `m`. -/
noncomputable def highCopies (m : ℕ) : Finset (V × Bool) :=
  open Classical in (τ.D0.verts.filter (fun v => m < τ.f v)) ×ˢ Finset.univ

/-- Proof of `lem:slice-or-cycle` (lines 7319-7321): "The splice is the set
`Ω^m = Ω_{i-1} ∪ (Ω_i ∩ H_m)`." `splice Ω Ω' m = Ω ∪ (Ω' ∩ H_m)`, for the two cuts `Ω = Ω_{i-1}` and
`Ω' = Ω_i`. -/
noncomputable def splice (Ω Ω' : Finset (V × Bool)) (m : ℕ) : Finset (V × Bool) :=
  Ω ∪ (Ω' ∩ τ.highCopies m)

end Stage2Rows

/-- Lines 7133-7134: "We fix cuts `∅ = Ω₀ ⊆ Ω₁ ⊆ ⋯ ⊆ Ω_M = V(𝓝)` as in `lem:chain-of-cuts`, where the
letter `M` has this meaning only in this subsection."

Formalization: the setting with rows together with a chain of cuts of `𝓝` with the two properties of
`lem:chain-of-cuts` for `G = D₀` (`IsCutChain` and `SeparatesRowArcs`). -/
structure Stage2Cuts (V : Type) [DecidableEq V] extends Stage2Rows V where
  /-- The length `M` of the chain. -/
  M : ℕ
  /-- The cuts `Ω₀, …, Ω_M`. -/
  Ω : ℕ → Finset (V × Bool)
  /-- Line 7133: "cuts `∅ = Ω₀ ⊆ Ω₁ ⊆ ⋯ ⊆ Ω_M = V(𝓝)`". -/
  hchain : IsCutChain R (nf.part 0 ℓ') M Ω
  /-- Line 7133: "as in `lem:chain-of-cuts`": the chain separates the ends of every arc of `𝓡` outside
  `D₀`. -/
  hsep : SeparatesRowArcs R (nf.part 0 ℓ') M Ω

namespace Stage2Cuts

variable (τ : Stage2Cuts V)

open Classical in
/-- Proof of `lem:slice-or-cycle` (line 7209: "Let `i ≥ 1` be the first index for which `Ω_i` fails
(S1) at `q'`", and line 7355: "let `i_t` be the first index `i` for which `Ω_i` fails (S1) at
`max J_t - 2`"). The least `i ≤ M` such that `Ω_i` fails (S1) at `q'`; junk value `0` if there is none
(never the case for the indices of the proof, see `lem_slice_or_cycle.step_ends`). -/
noncomputable def firstFailS1 (q' : ℤ) : ℕ :=
  if h : ∃ i, i ≤ τ.M ∧ ¬ τ.S1 (τ.Ω i) q' then Nat.find h else 0

/-- The slice constructed in the proof of `lem:slice-or-cycle` for one interval `J = [q, q+s-1]`
(lines 7205-7347, and line 7356: "By construction, `Ω^{(t)}` is `Ω_{i_t}` or a splice of `Ω_{i_t-1}`
and `Ω_{i_t}`"). `SingleSlice τ q m Ω` says: with `q' = max J - 2 = q+s-3` and `i` the first index for
which `Ω_i` fails (S1) at `q'`, the set `Ω` is a slice at `m`, where `q ≤ m` and `m ≤ q' = q+s-3`, all
but fewer than `w₀` rows are simple at `Ω`, and either `Ω_i` has (S1) at `q` and `Ω = Ω_i` (first case,
lines 7211-7214), or `Ω_i` fails (S1) at `q` and `Ω` is the splice `Ω^m` of `Ω_{i-1}` and `Ω_i` at `m`
(second case, lines 7216-7347). -/
def SingleSlice (q m : ℕ) (Ω : Finset (V × Bool)) : Prop :=
  q ≤ m ∧ m + 3 ≤ q + τ.s ∧ τ.IsSlice Ω m ∧ (τ.nonSimple Ω).card < τ.w0 ∧
    ((τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q ∧
        Ω = τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) ∨
      (¬ τ.S1 (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) q ∧
        Ω = τ.splice (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3) - 1))
          (τ.Ω (τ.firstFailS1 ((q : ℤ) + τ.s - 3))) m))

end Stage2Cuts

end Paper.Defs
