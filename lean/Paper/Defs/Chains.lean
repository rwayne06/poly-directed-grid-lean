import Paper.Defs.WellLinked
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic

/-!
# Windowed webs and chains (Section 5, `sec:chains`, lines 4492-4810 of `main.tex`)

Section 5 fixes a digraph `D` and integers `w₀ ≥ 1` and `L ≥ 3` (line 4503: "Throughout this
section, let `D` be a digraph, and let `w₀ ≥ 1` and `L ≥ 3` be integers"), and from line 4524 on it
fixes one windowed web. In Lean the web is an explicit argument of every notion, and the standing
hypotheses are hypotheses of every statement.

Conventions of this file.
* Lines, crossers and pieces are lists of vertices (as paths are in `Paper.Defs.Digraph`); sets of
  lines are `Finset (List V)`.
* Windows are indexed by natural numbers; the windows of a web are the indices `k ∈ [1, K]`
  (`[K] = [1, K]`, line 3219). Values of `I k` and `Q k` at other indices are not used.
* `w₀` is a natural number; the hypothesis `1 ≤ w₀` is stated in the statements.
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Windowed webs (`def:windowed`) -/

/-- The data of a windowed web (`def:windowed`, lines 4513-4517): a linkage `A` (the lines), the
number `K` of windows, the windows `I k` and the linkages `Q k` of crossers, for `k ∈ [1, K]`. The
conditions of the definition are `IsWindowedWeb`. -/
structure WindowedWeb (V : Type) where
  /-- The linkage `𝒜`, whose paths are the lines. -/
  A : Finset (List V)
  /-- The number `K` of windows. -/
  K : ℕ
  /-- The windows `I₁, …, I_K` (only the indices `1, …, K` are used). -/
  I : ℕ → Finset V
  /-- The linkages `𝒬₁, …, 𝒬_K` of crossers (only the indices `1, …, K` are used). -/
  Q : ℕ → Finset (List V)

namespace WindowedWeb

/-- Line 4520: "We also call the index `k` of `I_k` a window." The set `[K] = [1, K]` of windows of
the web. -/
def windows (W : WindowedWeb V) : Finset ℕ := Finset.Icc 1 W.K

/-- `def:windowed` and line 4519: the piece `a[k]`, "the vertices of `a` in `I_k` form a subpath
`a[k]` of `a`, possibly empty", and "If a line `a` has no vertex in `I_k`, then `a[k]` is the empty
subgraph, and we call it empty."

Formalization: the list of the vertices of `a` that lie in `I_k`, in the order of `a`. When this
list is a contiguous segment of `a` (a condition of `IsWindowedWeb`), it is the subpath of `a` with
these vertices, with the arcs of `a` between them (not the arcs of `D[I_k]`). The empty piece is the
empty list. -/
def piece (W : WindowedWeb V) (a : List V) (k : ℕ) : List V := a.filter (fun v => v ∈ W.I k)

/-- Section 5, the union of the lines and the crossers (used in `lem:seqpath`, line 4770: "in the
union of the lines and the crossers"): the digraph `D(𝒜 ∪ ⋃_{k ∈ [K]} 𝒬_k)`, with the vertices and
the arcs of these paths only (Section 3.1, line 3307). -/
def unionGraph (W : WindowedWeb V) : Digraph V :=
  linkGraph (W.A ∪ W.windows.biUnion W.Q)

end WindowedWeb

/-- `def:windowed` (lines 4513-4517): "A windowed web consists of a linkage `𝒜`, pairwise disjoint
vertex sets `I_1, …, I_K`, and, for each `k ∈ [K]`, a linkage `𝒬_k` inside `I_k` (that is, all its
vertices lie in `I_k`). The paths of `𝒜` are called lines, the sets `I_1, …, I_K` are called
windows, and the paths of the linkages `𝒬_k` are called crossers. We require that, for every line
`a` and every `k ∈ [K]`, the vertices of `a` in `I_k` form a subpath `a[k]` of `a`, possibly empty,
and, for `k < k'`, every vertex of `a[k]` precedes every vertex of `a[k']` on `a`."

Formalization (in the digraph `D` of the section):
* `𝒜` is a linkage of `D`;
* the windows are vertex sets of `D` (`I_k ⊆ V(D)`, reading of "vertex sets"), pairwise disjoint;
* each `𝒬_k` is a linkage of `D` all of whose vertices lie in `I_k`;
* for every line `a` and window `k`, the list `a[k]` of the vertices of `a` in `I_k` (`piece`) is a
  contiguous segment (`List.IsInfix`) of `a`; since `a` has distinct vertices this says exactly that
  these vertices are empty or form a subpath of `a`;
* for windows `k < k'`, every vertex of `a[k]` precedes (`Precedes`, strict, line 3233) every vertex
  of `a[k']` on `a`.
Readings: `K = 0` is not excluded (the paper defines `[s]` only for `s ≥ 1`; nothing depends on it).
Lines and crossers need not be disjoint (line 4521), and crossers need not meet lines. -/
def IsWindowedWeb (D : Digraph V) (W : WindowedWeb V) : Prop :=
  IsLinkage D W.A ∧
  (∀ k ∈ W.windows, W.I k ⊆ D.verts) ∧
  (∀ k ∈ W.windows, ∀ k' ∈ W.windows, k ≠ k' → Disjoint (W.I k) (W.I k')) ∧
  (∀ k ∈ W.windows, IsLinkage D (W.Q k) ∧ ∀ q ∈ W.Q k, ∀ v ∈ q, v ∈ W.I k) ∧
  (∀ a ∈ W.A, ∀ k ∈ W.windows, W.piece a k <:+: a) ∧
  (∀ a ∈ W.A, ∀ k ∈ W.windows, ∀ k' ∈ W.windows, k < k' →
    ∀ u ∈ W.piece a k, ∀ v ∈ W.piece a k', Precedes a u v)

namespace WindowedWeb

omit [DecidableEq V] in
/-- Helper for decidability (not a claim of the paper): `Precedes Q u v` only involves indices
below the length of `Q`. -/
theorem precedes_iff_bounded (Q : List V) (u v : V) :
    Precedes Q u v ↔ u ≠ v ∧ ∃ i ∈ Finset.range Q.length, ∃ j ∈ Finset.range Q.length,
      i < j ∧ Q[i]? = some u ∧ Q[j]? = some v := by
  constructor
  · rintro ⟨huv, i, j, hij, hi, hj⟩
    obtain ⟨hi', -⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨hj', -⟩ := List.getElem?_eq_some_iff.1 hj
    exact ⟨huv, i, Finset.mem_range.2 hi', j, Finset.mem_range.2 hj', hij, hi, hj⟩
  · rintro ⟨huv, i, -, j, -, hij, hi, hj⟩
    exact ⟨huv, i, j, hij, hi, hj⟩

/-- Decidability of `Precedes` (line 3233: "`u` precedes `v` on `Q` if `u ≠ v` and `u` comes before
`v`"), so that the definitions below can be evaluated. Not a notion of the paper: an instance for
the core predicate `Precedes`. -/
instance decPrecedes (Q : List V) (u v : V) : Decidable (Precedes Q u v) :=
  decidable_of_iff _ (precedes_iff_bounded Q u v).symm

/-- Section 3.1 (line 3216): "Two subgraphs ... meet if they have a common vertex." For paths given
as lists: `q` meets `a` if some vertex of `q` is a vertex of `a`. -/
def Meets (q a : List V) : Prop := ∃ v ∈ q, v ∈ a

/-- Decidability of `Meets` (so that the definitions of this file can be evaluated). Not a notion
of the paper. -/
instance decMeets (q a : List V) : Decidable (Meets q a) := by
  unfold Meets; infer_instance

/-- Line 4525: "its first vertex on `a`": the first vertex of `q`, in the order of `q`, that lies on
`a` (`none` if `q` does not meet `a`). -/
def firstOn (q a : List V) : Option V := q.find? (fun v => v ∈ a)

/-- Line 4525: "We say that a crosser `q` sees `a` before `b`, or that `q` sees the ordered pair
`(a,b)`, if `q` meets the lines `a` and `b` and its first vertex on `a` precedes its first vertex on
`b`."

Formalization: the first vertices `u` of `q` on `a` and `v` of `q` on `b` exist (so `q` meets `a`
and `b`) and `u` precedes `v` on `q` (`Precedes`, strict: `u ≠ v`). In particular `q` never sees a
pair `(a, a)`. -/
def Sees (q a b : List V) : Prop := ∃ u ∈ firstOn q a, ∃ v ∈ firstOn q b, Precedes q u v

/-- Decidability of `Sees` (so that the definitions of this file can be evaluated). Not a notion
of the paper. -/
instance decSees (q a b : List V) : Decidable (Sees q a b) := by
  unfold Sees; infer_instance

/-- Line 4583 ("is seen by at least `w₀` crossers of `𝒬_k`") and line 4634 ("fewer than `w₀`
crossers of `𝒬_k` see it"): the number of crossers of `𝒬_k` that see the ordered pair `(a, b)`. -/
def seenBy (W : WindowedWeb V) (k : ℕ) (a b : List V) : ℕ :=
  ((W.Q k).filter (fun q' => Sees q' a b)).card

end WindowedWeb

open WindowedWeb

/-! ### Chains, states and sequences (`def:chain`) -/

/-- A triple `c = (k, q, Y)` (`def:chain`, line 4583): a window index `k`, a crosser `q` and a set
`Y` of lines. The conditions that make it a chain are `WindowedWeb.IsChain`. -/
structure WebChain (V : Type) where
  /-- The window `k` of the chain (written `k_c` in the proof of `lem:levels`). -/
  k : ℕ
  /-- The crosser `q ∈ 𝒬_k`. -/
  q : List V
  /-- The set `Y` of the chain (written `Y_c` in the proof of `lem:levels`). -/
  Y : Finset (List V)
deriving DecidableEq

/-- `def:chain` (line 4583): "A chain is a triple `c = (k,q,Y)` consisting of a window `k`, a crosser
`q ∈ 𝒬_k`, and a set `Y` of lines met by `q`, such that every ordered pair of lines of `Y` that `q`
sees is seen by at least `w₀` crossers of `𝒬_k`."

Formalization: `k ∈ [1, K]`, `q ∈ 𝒬_k`, `Y ⊆ 𝒜` and every line of `Y` is met by `q`, and for all
`a, b ∈ Y` with `q` seeing `(a, b)`, at least `w₀` crossers of `𝒬_k` see `(a, b)`. Reading: the count
includes `q` itself (`q` sees the pair); `Y = ∅` is allowed. -/
def WindowedWeb.IsChain (W : WindowedWeb V) (w₀ : ℕ) (c : WebChain V) : Prop :=
  c.k ∈ W.windows ∧ c.q ∈ W.Q c.k ∧ c.Y ⊆ W.A ∧ (∀ a ∈ c.Y, Meets c.q a) ∧
  ∀ a ∈ c.Y, ∀ b ∈ c.Y, Sees c.q a b → w₀ ≤ W.seenBy c.k a b

namespace WebChain

/-- `def:chain` (line 4585) and line 4527: "Like every set of lines met by `q`, the set `Y` is ordered
by the first vertices of `q` on its lines", where "`a` comes before `b` if and only if `q` sees `a`
before `b`". `c.rank a` is the number of lines of `Y` that come before `a` in this order; the line
`a ∈ Y` is at position `p = c.rank a + 1` (positions counted from `1`, as in the proof of `lem:levels`,
line 4671). -/
def rank (c : WebChain V) (a : List V) : ℕ := (c.Y.filter (fun b => Sees c.q b a)).card

/-- `def:chain` (line 4587): "We let `Low(c,x)` be the set of the first `x` lines of `Y`" (printed
`Low`, macro `\dn`), the lower part of the state `(c, x)`.

Formalization: the lines of `Y` with fewer than `x` lines of `Y` before them in the order of `c`.
For a chain of a windowed web this order is a strict linear order on `Y` (line 4527), and then this
is the set of the first `x` lines (`def_chain.low_wd` states this). -/
def low (c : WebChain V) (x : ℕ) : Finset (List V) := c.Y.filter (fun a => c.rank a < x)

/-- `def:chain` (line 4587): "`Up(c,x) = Y ∖ Low(c,x)` be the set of the remaining lines of `Y`"
(printed `Up`, macro `\up`), the upper part of the state `(c, x)`. -/
def up (c : WebChain V) (x : ℕ) : Finset (List V) := c.Y \ c.low x

end WebChain

/-- A pair `(c, x)` of a triple `c = (k, q, Y)` and a natural number `x` (`def:chain`, line 4586:
"A state is a pair `(c,x)`, also written `(k,q,Y;x)`"); the conditions are
`WindowedWeb.IsState`. -/
structure WebState (V : Type) where
  /-- The chain `c` of the state. -/
  c : WebChain V
  /-- The integer `x` with `0 ≤ x ≤ |Y|`. -/
  x : ℕ
deriving DecidableEq

/-- `def:chain` (line 4586): "A state is a pair `(c,x)`, also written `(k,q,Y;x)`, consisting of a
chain `c` and an integer `x` with `0 ≤ x ≤ |Y|`." (`x` is a natural number, so `0 ≤ x` is
automatic.) -/
def WindowedWeb.IsState (W : WindowedWeb V) (w₀ : ℕ) (s : WebState V) : Prop :=
  W.IsChain w₀ s.c ∧ s.x ≤ s.c.Y.card

namespace WebState

/-- `def:chain` (lines 4587-4588): "We let `Low(c,x)` be the set of the first `x` lines of `Y`
... We call these two sets the lower part and the upper part of `(c,x)`". The lower part
`Low(c,x)` of the state `s = (c, x)`, that is `WebChain.low c x` (see there for the formalization). -/
def low (s : WebState V) : Finset (List V) := s.c.low s.x

/-- `def:chain` (lines 4587-4588): "we let `Up(c,x) = Y ∖ Low(c,x)` be the set of the remaining
lines of `Y`. We call these two sets the lower part and the upper part of `(c,x)`". The upper part
`Up(c,x)` of the state `s = (c, x)`, that is `WebChain.up c x`. -/
def up (s : WebState V) : Finset (List V) := s.c.up s.x

/-- `def:chain` (line 4589): "A transition from a state `(k,q,Y;x)` to a state `(k',q',Y';x')` is
legal if `k < k'` and `|Up(k,q,Y;x) ∩ Low(k',q',Y';x')| ≥ w₀`." -/
def Legal (w₀ : ℕ) (s s' : WebState V) : Prop :=
  s.c.k < s'.c.k ∧ w₀ ≤ (s.up ∩ s'.low).card

/-- Decidability of `Legal` (so that the definitions of this file can be evaluated). Not a notion
of the paper. -/
instance decLegal (w₀ : ℕ) (s s' : WebState V) : Decidable (Legal w₀ s s') := by
  unfold Legal; infer_instance

end WebState

/-- `def:chain` (line 4590): "A sequence is a list of states in which the transition from each state
to the next one is legal." Formalization: a list of states of the web (`IsState`) such that each two
consecutive entries form a legal transition (`List.IsChain`). The empty list and one-element lists
are sequences. A sequence `(c_i, x_i)`, `0 ≤ i ≤ L`, is the list `[s 0, …, s L]`. -/
def WindowedWeb.IsSequence (W : WindowedWeb V) (w₀ : ℕ) (l : List (WebState V)) : Prop :=
  (∀ s ∈ l, W.IsState w₀ s) ∧ l.IsChain (WebState.Legal w₀)

/-! ### Pruning (`lem:prune`) -/

namespace WindowedWeb

/-- `lem:prune` (line 4633): "For `q ∈ 𝒬_k`, let `Y(q)` be the set of lines of `𝒴` met by `q`." -/
def metLines (Ycal : Finset (List V)) (q : List V) : Finset (List V) :=
  Ycal.filter (fun a => Meets q a)

/-- `lem:prune` (line 4634): "We call an ordered pair of lines of `𝒴` rare if fewer than `w₀`
crossers of `𝒬_k` see it". The set of rare pairs: the pairs `(a, b) ∈ 𝒴 × 𝒴` (including `a = b`)
seen by fewer than `w₀` crossers of `𝒬_k`. -/
def rarePairs (W : WindowedWeb V) (w₀ k : ℕ) (Ycal : Finset (List V)) :
    Finset (List V × List V) :=
  (Ycal ×ˢ Ycal).filter (fun π => W.seenBy k π.1 π.2 < w₀)

/-- `lem:prune` (line 4634): "we let `Y⁻(q)` be the set obtained from `Y(q)` by deleting the
first line of each rare pair that `q` sees." Formalization: the lines `a ∈ Y(q)` that are not the
first line `π.1` of a rare pair `π` seen by `q` (one simultaneous deletion, not an iteration). -/
def pruned (W : WindowedWeb V) (w₀ k : ℕ) (Ycal : Finset (List V)) (q : List V) :
    Finset (List V) :=
  (metLines Ycal q).filter
    (fun a => ¬ ∃ π ∈ W.rarePairs w₀ k Ycal, π.1 = a ∧ Sees q π.1 π.2)

end WindowedWeb

/-! ### Counting levels (`lem:levels`) -/

namespace WindowedWeb

/-- `lem:levels` (line 4658): "Consider a set of `M` chains such that the sets of all these chains are
contained in one set of at most `y'` lines and each line lies in at most one chain of each window."

`IsLevelsInput W w₀ C Ycal y'` says: every member of `C` is a chain (for the parameter `w₀`), `Ycal`
is a set of lines (`Ycal ⊆ 𝒜`) with `|Ycal| ≤ y'` containing the sets of all chains of `C`, and two
chains of `C` with the same window that share a line are equal. Reading: `y'` is a real number (the
paper does not say whether it is an integer; the applications use integers; the lemma holds for
real `y'`). -/
def IsLevelsInput (W : WindowedWeb V) (w₀ : ℕ) (C : Finset (WebChain V))
    (Ycal : Finset (List V)) (y' : ℝ) : Prop :=
  (∀ c ∈ C, W.IsChain w₀ c) ∧ Ycal ⊆ W.A ∧ (Ycal.card : ℝ) ≤ y' ∧ (∀ c ∈ C, c.Y ⊆ Ycal) ∧
  ∀ c ∈ C, ∀ c' ∈ C, c.k = c'.k → ∀ a ∈ c.Y, a ∈ c'.Y → c = c'

/-- `lem:levels` (line 4659): "Let `s` be the sum of the sizes of the sets of these chains." -/
def chainSizeSum (C : Finset (WebChain V)) : ℕ := ∑ c ∈ C, c.Y.card

/-- Proof of `lem:levels` (line 4667): the states `(c, x)` with `c ∈ C` and `0 ≤ x ≤ |Y_c|`. -/
def statesOf (C : Finset (WebChain V)) : Finset (WebState V) :=
  C.biUnion (fun c => (Finset.range (c.Y.card + 1)).image (fun x => (⟨c, x⟩ : WebState V)))

/-- Proof of `lem:levels` (lines 4667-4668): "Let `H` be the digraph whose vertices are the states
`(c,x)` with `c ∈ 𝒞` and whose arcs are the legal transitions between these states. Since the windows
strictly increase along legal transitions, `H` has no loops." The digraph `H` on the type of
states. (The vertices are states in the paper's sense when the members of `C` are chains.)

Formalization: a `Digraph` has no loops by definition, so the arcs are the legal transitions
`(s, s')` between vertices of `H` with `s ≠ s'`. The paper's assertion that `H` has no loops is
`lem_levels.step_H_no_loops`: the condition `s ≠ s'` excludes no legal transition, so the arcs of
`H` are exactly the legal transitions between its vertices. -/
def statesDigraph (w₀ : ℕ) (C : Finset (WebChain V)) : Digraph (WebState V) where
  verts := statesOf C
  arcs := ((statesOf C) ×ˢ (statesOf C)).filter (fun e => WebState.Legal w₀ e.1 e.2 ∧ e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact he.1
  loopless := by
    intro e he
    simp only [Finset.mem_filter] at he
    exact he.2.2

/-- Proof of `lem:levels` (line 4670): "a function `λ` from the vertices of `H` to `[L]` such that
`λ(c,x) ≠ λ(c',x')` whenever the transition from `(c,x)` to `(c',x')` is legal". Formalization, as
worded: `lam` maps every vertex of `H = statesDigraph w₀ C` into `[1, L]`, and `lam s ≠ lam s'` for
all vertices `s, s'` of `H` such that the transition from `s` to `s'` is legal (values outside `V(H)`
are irrelevant). -/
def IsLevelColouring (w₀ L : ℕ) (C : Finset (WebChain V)) (lam : WebState V → ℕ) : Prop :=
  (∀ v ∈ (statesDigraph w₀ C).verts, lam v ∈ Finset.Icc 1 L) ∧
  ∀ s ∈ (statesDigraph w₀ C).verts, ∀ s' ∈ (statesDigraph w₀ C).verts,
    WebState.Legal w₀ s s' → lam s ≠ lam s'

/-- Proof of `lem:levels` (lines 4671-4672): "For a chain `c ∈ 𝒞` and a line `a` at position `p` in
`Y_c`, we call `lev_c(a) = λ(c,p-1)` the level of `a` in `c`. That is, the level of `a` in `c` is the
value of `λ` at the state of `c` immediately before `a`, whose upper part begins with `a`."
Formalization: `p - 1 = c.rank a` (positions counted from `1`). Meaningful for `a ∈ Y_c`. -/
def level (lam : WebState V → ℕ) (c : WebChain V) (a : List V) : ℕ := lam ⟨c, c.rank a⟩

/-- Proof of `lem:levels` (line 4683): "For `a ∈ 𝒴` and `j ∈ [L]`, let `n_j(a)` be the number of
chains of `𝒞` in which `a` has level `j`" (`a` lies in the chain and has level `j` there). -/
def nLev (C : Finset (WebChain V)) (lam : WebState V → ℕ) (a : List V) (j : ℕ) : ℕ :=
  (C.filter (fun c => a ∈ c.Y ∧ level lam c a = j)).card

/-- Remark after `lem:levels` (line 4702): in "the bipartite graph in which a chain `c ∈ 𝒞` is
adjacent to a pair `(a,j)` if `a` has level `j` in `c`", the common neighbours of the chains `c`
and `c'`: the pairs `(a, j)` with `a ∈ 𝒴`, `j ∈ [L]`, such that `a` lies in both chains and has
level `j` in both. -/
def commonNbrs (Ycal : Finset (List V)) (L : ℕ) (lam : WebState V → ℕ) (c c' : WebChain V) :
    Finset (List V × ℕ) :=
  (Ycal ×ˢ Finset.Icc 1 L).filter (fun aj =>
    aj.1 ∈ c.Y ∧ aj.1 ∈ c'.Y ∧ level lam c aj.1 = aj.2 ∧ level lam c' aj.1 = aj.2)

end WindowedWeb

/-! ### Building the clusters (`sec:chains-clusters`, before `lem:seqpath`) -/

namespace WindowedWeb

/-- Construction before `lem:seqpath` (lines 4757-4759): "Let `(c_i,x_i)`, `0 ≤ i ≤ L`, be a
sequence, where `c_i` has window `k_i` and set `Y_i`. ... For `1 ≤ i ≤ L`, we choose a set
`U_i ⊆ Up(c_{i-1},x_{i-1}) ∩ Low(c_i,x_i)` with `|U_i| = w₀`".

`IsSeqConstruction W w₀ L s U` says that `[s 0, …, s L]` is a sequence and that, for `1 ≤ i ≤ L`,
`U i ⊆ Up(s (i-1)) ∩ Low(s i)` and `|U i| = w₀`. Reading: the lemma holds for every such choice, so
the choice is a universally quantified argument. Here `k_i = (s i).c.k` and `Y_i = (s i).c.Y`. -/
def IsSeqConstruction (W : WindowedWeb V) (w₀ L : ℕ) (s : ℕ → WebState V)
    (U : ℕ → Finset (List V)) : Prop :=
  W.IsSequence w₀ ((List.range (L + 1)).map s) ∧
  ∀ i ∈ Finset.Icc 1 L, U i ⊆ (s (i - 1)).up ∩ (s i).low ∧ (U i).card = w₀

/-- Construction before `lem:seqpath` (line 4763): "Let `S_i` be the union of these subpaths
`a[k_i]` [for `a ∈ U_i ∪ U_{i+1}`] and of the crossers of `𝒬_{k_i}` that meet them."

Formalization: the union (`linkGraph`: vertices and arcs of the paths only) of the pieces `a[k_i]`,
`a ∈ U_i ∪ U_{i+1}`, and of the crossers `q ∈ 𝒬_{k_i}` that meet at least one of these pieces, where
`k_i = (s i).c.k`. Used for `1 ≤ i ≤ L-1`. -/
def cluster (W : WindowedWeb V) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) (i : ℕ) :
    Digraph V :=
  let k := (s i).c.k
  let pieces : Finset (List V) := (U i ∪ U (i + 1)).image (fun a => W.piece a k)
  linkGraph (pieces ∪ (W.Q k).filter (fun q => ∃ p ∈ pieces, Meets q p))

/-- Construction before `lem:seqpath` (line 4764): "Let `A(S_i)` be the set of first vertices of the
paths `a[k_i]`, `a ∈ U_i`". -/
def clusterA (W : WindowedWeb V) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) (i : ℕ) :
    Finset V :=
  (U i).biUnion (fun a => (W.piece a (s i).c.k).head?.toFinset)

/-- Construction before `lem:seqpath` (line 4764): "let `B(S_i)` be the set of last vertices of the
paths `b[k_i]`, `b ∈ U_{i+1}`." -/
def clusterB (W : WindowedWeb V) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) (i : ℕ) :
    Finset V :=
  (U (i + 1)).biUnion (fun b => (W.piece b (s i).c.k).getLast?.toFinset)

/-- Construction before `lem:seqpath` (line 4765): for a line `b` and windows `k, k'`, "the subpath
of the line `b` from the last vertex of `b[k]` to the first vertex of `b[k']`", that is
`b[en(b[k]), st(b[k'])]` (`subpath`). Meaningful when both pieces are non-empty and `en(b[k])`
precedes `st(b[k'])` on `b` (`sec_chains_clusters.gap_wd`); otherwise the value (the empty list when
a piece is empty) is not used. -/
def gap (W : WindowedWeb V) (b : List V) (k k' : ℕ) : List V :=
  match (W.piece b k).getLast?, (W.piece b k').head? with
  | some u, some v => subpath b u v
  | _, _ => []

/-- Construction before `lem:seqpath` (line 4765): "For `1 ≤ i ≤ L-2`, let `𝒫_i` consist of the
subpaths of the lines `b ∈ U_{i+1}` from the last vertex of `b[k_i]` to the first vertex of
`b[k_{i+1}]`." The paths of these linkages are the gaps (line 4798). -/
def gapLinkage (W : WindowedWeb V) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) (i : ℕ) :
    Finset (List V) :=
  (U (i + 1)).image (fun b => W.gap b (s i).c.k (s (i + 1)).c.k)

/-- Construction before `lem:seqpath` (lines 4763-4765) and `lem:seqpath` (line 4770): "Then the
clusters `S_1,…,S_{L-1}`, with the sets `A(S_i)` and `B(S_i)`, and the linkages `𝒫_1,…,𝒫_{L-2}` form
a path of well-linked sets". The objects of the construction as the data of a path of well-linked
sets (`WLData`): clusters `S_i = cluster`, interfaces `A(S_i) = clusterA` and `B(S_i) = clusterB`, and
linkages `𝒫_i = gapLinkage`. `lem:seqpath` concerns the indices `1, …, L-1` (clusters) and
`1, …, L-2` (linkages); the values at other indices are not used. -/
def seqPathData (W : WindowedWeb V) (s : ℕ → WebState V) (U : ℕ → Finset (List V)) : WLData V where
  S := W.cluster s U
  A := W.clusterA s U
  B := W.clusterB s U
  P := W.gapLinkage s U

end WindowedWeb

/-! ### The windowed web of `fig:windowed`

The figure (lines 4530-4576) is encoded on the vertex type `ℕ × ℕ`: the vertex `(i, j)` is the point
with the `i`-th x-coordinate among `0, 1.7, 2.7, 5.25, 5.85, 6.5, 8.8, 9.8, 11.2` (indices
`0, …, 8`) and the `j`-th y-coordinate among `-0.15, 0.2, 1.1, 2.0, 2.3` (indices `0, …, 4`) of the
TikZ code. The lines `a₁, a₂, a₃` lie at `y = 2.0, 1.1, 0.2` (indices `3, 2, 1`) and run from
`x = 0` to `x = 11.2`; the vertices of a line are its end points and its common points with the
crossers. The crossers are the vertical segments at `x = 1.7, 2.7` (window `I₁`), `x = 5.25` and the
right crosser of `I₂` (through `x = 5.85` and `x = 6.5`), and `x = 8.8` (the crosser `q`, upward) and
`x = 9.8` (window `I₃`); each crosser starts and ends at its drawn end points. The windows are the
vertices with x-index in `{1,2}`, `{3,4,5}`, `{6,7}`. The digraph is the union of the lines and the
crossers. -/

namespace figWindowed

/-- `fig:windowed`: the line `a₁` (top, `y = 2.0`). -/
def a1 : List (ℕ × ℕ) := [(0,3), (1,3), (2,3), (3,3), (4,3), (5,3), (6,3), (7,3), (8,3)]

/-- `fig:windowed`: the line `a₂` (middle, `y = 1.1`). -/
def a2 : List (ℕ × ℕ) := [(0,2), (1,2), (2,2), (3,2), (4,2), (5,2), (6,2), (7,2), (8,2)]

/-- `fig:windowed`: the line `a₃` (bottom, `y = 0.2`); the right crosser of `I₂` misses it. -/
def a3 : List (ℕ × ℕ) := [(0,1), (1,1), (2,1), (3,1), (6,1), (7,1), (8,1)]

/-- `fig:windowed`: the left crosser of `I₁` (`x = 1.7`, downward). -/
def q11 : List (ℕ × ℕ) := [(1,4), (1,3), (1,2), (1,1), (1,0)]

/-- `fig:windowed`: the right crosser of `I₁` (`x = 2.7`, downward). -/
def q12 : List (ℕ × ℕ) := [(2,4), (2,3), (2,2), (2,1), (2,0)]

/-- `fig:windowed`: the left crosser of `I₂` (`x = 5.25`, downward). -/
def q21 : List (ℕ × ℕ) := [(3,4), (3,3), (3,2), (3,1), (3,0)]

/-- `fig:windowed`: the right crosser of `I₂`: down through `a₁` at `x = 5.85` to `a₂`, along the arc
of `a₂` to `x = 6.5`, and up through `a₁` again. -/
def q22 : List (ℕ × ℕ) := [(4,4), (4,3), (4,2), (5,2), (5,3), (5,4)]

/-- `fig:windowed`: the crosser `q` of `I₃` (`x = 8.8`, upward). -/
def q31 : List (ℕ × ℕ) := [(6,0), (6,1), (6,2), (6,3), (6,4)]

/-- `fig:windowed`: the other crosser of `I₃` (`x = 9.8`, downward). -/
def q32 : List (ℕ × ℕ) := [(7,4), (7,3), (7,2), (7,1), (7,0)]

/-- `fig:windowed`: the crossers of the window `I_k`. -/
def crossers (k : ℕ) : Finset (List (ℕ × ℕ)) :=
  if k = 1 then {q11, q12} else if k = 2 then {q21, q22} else if k = 3 then {q31, q32} else ∅

/-- `fig:windowed`: the digraph of the figure, the union of the three lines and the six crossers. -/
def D : Digraph (ℕ × ℕ) := linkGraph {a1, a2, a3, q11, q12, q21, q22, q31, q32}

/-- `fig:windowed`: the x-indices of the window `I_k`. -/
def windowX (k : ℕ) : Finset ℕ :=
  if k = 1 then {1, 2} else if k = 2 then {3, 4, 5} else if k = 3 then {6, 7} else ∅

/-- `fig:windowed`: the windowed web of the figure: lines `a₁, a₂, a₃`, three windows (the vertices
of `D` with x-index in `windowX k`), and the crossers `crossers k`. -/
def W : WindowedWeb (ℕ × ℕ) where
  A := {a1, a2, a3}
  K := 3
  I := fun k => D.verts.filter (fun v => v.1 ∈ windowX k)
  Q := crossers

end figWindowed

end Paper.Defs
