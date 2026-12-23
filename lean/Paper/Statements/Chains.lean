import Paper.Defs.Chains
import Mathlib.Data.Nat.Choose.Basic

/-!
# Statements of Section 5 (`sec:chains`, Windowed webs and chains, main.tex lines 4492-4810)

Standing hypotheses of the section (line 4503): "Throughout this section, let `D` be a digraph, and
let `w₀ ≥ 1` and `L ≥ 3` be integers." From line 4524 on, one windowed web is fixed ("For the
remainder of this section, we fix a windowed web and use the notation of `def:windowed`"). Every
statement below quantifies over the digraph `D`, a windowed web `W` in `D` (`IsWindowedWeb D W`)
and the parameters, with the hypotheses `1 ≤ w₀` and `3 ≤ L`. A statement in which `w₀` (or `L`)
does not occur omits that parameter and its hypothesis. Exceptions:
* `sec_chains.shared_remark` asserts the existence of a windowed web (a remark about what the
  definition allows);
* `fig_windowed` is a closed statement about the web of the figure;
* `fig_transition` and `fig_levels` fix `w₀ = 2`, as their captions do (`L` occurs only in the
  last conjunct of `fig_levels`, for every `L`);
* `lem_levels.step_contradiction` is pure arithmetic on real numbers (no web).

The summary of `lem:prune` in the section introduction (lines 4496-4497: "every crosser, together with
the lines that it meets, becomes a chain after the deletion of some lines that it meets in an
exceptional order. Moreover, the total number of lines deleted over all crossers of a window is
bounded independently of the number of these crossers.") restates both conjuncts of `lem_prune`: the
chain `(k,q,Y⁻(q))` for every crosser, and the bound `(w₀-1)|𝒴|²` on the total
`∑_{q∈𝒬_k} |Y(q) ∖ Y⁻(q)|` over the crossers of `𝒬_k`, which depends on `w₀` and `|𝒴|` but not on
the number of crossers. It has no statement of its own. Reading: "the total number of lines deleted"
is this sum, counted with multiplicity over the crossers, as in `lem:prune` and in its two
applications (the number of distinct deleted lines is at most this sum, and at most `|𝒴|`, so it is
bounded as well).

Notation (see `Paper.Defs.Chains`): `W.piece a k` is `a[k]`; `Meets q a`, `firstOn q a`,
`Sees q a b` ("`q` sees `(a,b)`"), `W.seenBy k a b` (the number of crossers of `𝒬_k` that see
`(a,b)`); chains `c : WebChain V` with fields `c.k`, `c.q`, `c.Y`; `c.rank a` (the number of lines of
`Y_c` before `a`, so that `a` is at position `c.rank a + 1`), `c.low x = Low(c,x)`, `c.up x = Up(c,x)`;
states `⟨c, x⟩ : WebState V`; `WebState.Legal w₀`; `W.IsSequence w₀`.
-/

namespace Paper.Statements

open Paper.Defs Paper.Defs.WindowedWeb

/-! ### Windowed webs (lines 4513-4576) -/

/-- Line 4521: "We remark that disjointness is required only among the lines and among the crossers
of one window, so a line may share vertices and arcs with crossers."

Formalization: the assertion that a line may share arcs (hence vertices) with a crosser, as the
existence of a windowed web (in some digraph) in which some line and some crosser traverse a common
arc. (The instance of `fig:windowed` is such a web.) -/
def sec_chains.shared_remark : Prop :=
  ∃ (V : Type) (_ : DecidableEq V) (D : Digraph V) (W : WindowedWeb V), IsWindowedWeb D W ∧
    ∃ a ∈ W.A, ∃ k ∈ W.windows, ∃ q ∈ W.Q k, ∃ e ∈ listArcs q, e ∈ listArcs a

/-- Line 4522: "Note that if `q ∈ 𝒬_k` meets a line `a`, then all common vertices of `q` and `a` lie
on `a[k]`, as `q` lies inside `I_k`, and in particular `a[k]` is non-empty." -/
def sec_chains.meet_in_window : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V), IsWindowedWeb D W →
    ∀ k ∈ W.windows, ∀ q ∈ W.Q k, ∀ a ∈ W.A, Meets q a →
      (∀ v ∈ q, v ∈ a → v ∈ W.piece a k) ∧ W.piece a k ≠ []

/-- Line 4526: "As the lines are pairwise disjoint, `q` has distinct first vertices on distinct
lines." Formalization: for a crosser `q` of a window and distinct lines `a ≠ b`, the first vertex of
`q` on `a` and the first vertex of `q` on `b` (when they exist) are distinct. -/
def sec_chains.first_vertices_distinct : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V), IsWindowedWeb D W →
    ∀ k ∈ W.windows, ∀ q ∈ W.Q k, ∀ a ∈ W.A, ∀ b ∈ W.A, a ≠ b →
      ∀ u ∈ firstOn q a, ∀ v ∈ firstOn q b, u ≠ v

/-- Line 4527: "We always order a set of lines met by `q` by these vertices, so that `a` comes before
`b` if and only if `q` sees `a` before `b`."

Formalization of the tacit claim that this is an order: for a crosser `q` of a window and a set `Y`
of lines met by `q`, the relation "`q` sees `(a, b)`" is a strict linear order on `Y`: irreflexive,
transitive and total on distinct lines (its asymmetry follows). -/
def sec_chains.line_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V), IsWindowedWeb D W →
    ∀ k ∈ W.windows, ∀ q ∈ W.Q k, ∀ Y ⊆ W.A, (∀ a ∈ Y, Meets q a) →
      (∀ a ∈ Y, ¬ Sees q a a) ∧
      (∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, Sees q a b → Sees q b c → Sees q a c) ∧
      (∀ a ∈ Y, ∀ b ∈ Y, a ≠ b → Sees q a b ∨ Sees q b a)

/-- `fig:windowed` (caption, lines 4568-4574): "A windowed web with three lines `a₁,a₂,a₃` (blue),
directed from left to right, and three windows `I₁,I₂,I₃` (dashed), each with two crossers (red).
The lines pass through the windows in the order of the windows, and each line meets each window in a
subpath, such as `a₃[1]` (thick). The crossers stay inside their windows. The right crosser of `I₂`
misses `a₃`, meets `a₁` twice, and shares an arc with `a₂` (doubled). This crosser sees `a₁` before
`a₂`, as its first vertex on `a₁` precedes its first vertex on `a₂` (white dots), although its last
vertex on `a₂` precedes its last vertex on `a₁` (small red dots). The crosser `q` of `I₃`, directed
upward, sees `a₃` before `a₁`, while the other crossers that meet `a₁` and `a₃` see `a₁` before `a₃`.
The drawing is schematic, and only the windows, the common vertices and arcs, and the order of the
vertices along each line and along each crosser matter."

Formalization: the encoding `figWindowed` of the drawing (see `Paper.Defs.Chains`), with the right
crosser of `I₂` being `figWindowed.q22` and the crosser `q` of `I₃` being `figWindowed.q31`. The claims:
it is a windowed web in `figWindowed.D` with `3` lines, `3` windows and `2` crossers per window;
every line meets every window, in a subpath (`IsWindowedWeb`); `a₃[1]` consists of the two common
vertices of `a₃` with the crossers of `I₁`; `q22` is a crosser of `I₂` that misses `a₃`, has exactly
two vertices on `a₁`, and traverses an arc of `a₂`; `q22` sees `(a₁, a₂)`, and its last vertex on
`a₂` precedes its last vertex on `a₁`; `q31` sees `(a₃, a₁)`, and every other crosser that meets `a₁`
and `a₃` sees `(a₁, a₃)`. -/
def fig_windowed : Prop :=
  IsWindowedWeb figWindowed.D figWindowed.W ∧
  figWindowed.W.A.card = 3 ∧ figWindowed.W.K = 3 ∧
  (∀ k ∈ figWindowed.W.windows, (figWindowed.W.Q k).card = 2) ∧
  (∀ a ∈ figWindowed.W.A, ∀ k ∈ figWindowed.W.windows, figWindowed.W.piece a k ≠ []) ∧
  figWindowed.W.piece figWindowed.a3 1 = [(1, 1), (2, 1)] ∧
  figWindowed.q22 ∈ figWindowed.W.Q 2 ∧ ¬ Meets figWindowed.q22 figWindowed.a3 ∧
  (figWindowed.q22.filter (fun v => v ∈ figWindowed.a1)).length = 2 ∧
  (∃ e ∈ listArcs figWindowed.q22, e ∈ listArcs figWindowed.a2) ∧
  Sees figWindowed.q22 figWindowed.a1 figWindowed.a2 ∧
  (∃ u v, (figWindowed.q22.filter (fun x => x ∈ figWindowed.a2)).getLast? = some u ∧
    (figWindowed.q22.filter (fun x => x ∈ figWindowed.a1)).getLast? = some v ∧
    Precedes figWindowed.q22 u v) ∧
  figWindowed.q31 ∈ figWindowed.W.Q 3 ∧ Sees figWindowed.q31 figWindowed.a3 figWindowed.a1 ∧
  ∀ k ∈ figWindowed.W.windows, ∀ q' ∈ figWindowed.W.Q k, q' ≠ figWindowed.q31 →
    Meets q' figWindowed.a1 → Meets q' figWindowed.a3 → Sees q' figWindowed.a1 figWindowed.a3

/-! ### Chains, states and sequences (lines 4578-4629) -/

/-- `def:chain` (line 4587), well-definedness of "We let `Low(c,x)` be the set of the first `x`
lines of `Y`": for a chain `c` and `0 ≤ x ≤ |Y|`, the set `Low(c,x)` (defined through the number of
earlier lines, `WebChain.low`) is a set of `x` lines of `Y`, each of which comes before every line of
`Up(c,x) = Y ∖ Low(c,x)` in the order of `c` (so it is the set of the first `x` lines). -/
def def_chain.low_wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ c : WebChain V, W.IsChain w₀ c → ∀ x ≤ c.Y.card,
      c.low x ⊆ c.Y ∧ (c.low x).card = x ∧ ∀ a ∈ c.low x, ∀ b ∈ c.up x, Sees c.q a b

/-- `fig:transition` (caption, lines 4616-4620): "Example of a legal transition for `w₀=2` from the
state `(c,2)` to the state `(c',2)`. The chain `c` has window `k` and set `{a₁,…,a₅}`, and the chain
`c'` has window `k'>k` and set `{a₃,a₄,a₆,a₇,a₈}`, each set listed in its order. The dashed segments
separate the lower part of each state from its upper part. The sets `Up(c,2)` and `Low(c',2)` share
the two lines `a₃` and `a₄` (blue arrows). In `lem:seqpath`, shared lines of this kind join
consecutive clusters."

Formalization: for every windowed web, `w₀ = 2`, eight distinct lines `a 1, …, a 8` and chains `c`,
`c'` with `k_c < k_{c'}` whose sets are as stated and whose orders list them as stated (each earlier
line is seen before each later one by the crosser of the chain), the lower and upper parts of `(c,2)`
and `(c',2)` are the drawn ones, `Up(c,2) ∩ Low(c',2) = {a₃, a₄}`, and the transition is legal. The
last sentence (about `lem:seqpath`) is a forward reference and is not formalized here; its content
(the lines of `U_{i+1} ⊆ Up(c_i,x_i) ∩ Low(c_{i+1},x_{i+1})` carry the paths of `𝒫_i`, which join
`S_i` to `S_{i+1}`) is `lem_seqpath.step_gaps_linkage`. -/
def fig_transition : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V), IsWindowedWeb D W →
    ∀ a : ℕ → List V, (∀ i ∈ Finset.Icc 1 8, ∀ j ∈ Finset.Icc 1 8, a i = a j → i = j) →
    ∀ c c' : WebChain V, W.IsChain 2 c → W.IsChain 2 c' → c.k < c'.k →
      c.Y = {a 1, a 2, a 3, a 4, a 5} → c'.Y = {a 3, a 4, a 6, a 7, a 8} →
      [1, 2, 3, 4, 5].Pairwise (fun i j => Sees c.q (a i) (a j)) →
      [3, 4, 6, 7, 8].Pairwise (fun i j => Sees c'.q (a i) (a j)) →
      c.low 2 = {a 1, a 2} ∧ c.up 2 = {a 3, a 4, a 5} ∧
      c'.low 2 = {a 3, a 4} ∧ c'.up 2 = {a 6, a 7, a 8} ∧
      c.up 2 ∩ c'.low 2 = {a 3, a 4} ∧ WebState.Legal 2 ⟨c, 2⟩ ⟨c', 2⟩

/-- Line 4624: "Note that the windows strictly increase along a sequence, since its transitions are
legal." Formalization: along a sequence, the windows of the chains strictly increase, for every two
positions (not only consecutive ones). -/
def sec_chains_def.windows_increase : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ l : List (WebState V), W.IsSequence w₀ l → l.Pairwise (fun s s' => s.c.k < s'.c.k)

/-- Line 4625: "Moreover, if `(k,q,Y)` is a chain and `Y' ⊆ Y`, then `(k,q,Y')` is also a chain,
since every ordered pair of lines of `Y'` that `q` sees is a pair of lines of `Y` that `q` sees." -/
def sec_chains_def.chain_subset : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ (k : ℕ) (q : List V) (Y Y' : Finset (List V)),
      W.IsChain w₀ ⟨k, q, Y⟩ → Y' ⊆ Y → W.IsChain w₀ ⟨k, q, Y'⟩

/-! ### `lem:prune` (lines 4631-4649) -/

/-- `lem:prune` (lines 4631-4639): "Let `k` be a window and let `𝒴` be a set of lines. For
`q ∈ 𝒬_k`, let `Y(q)` be the set of lines of `𝒴` met by `q`. We call an ordered pair of lines of `𝒴`
rare if fewer than `w₀` crossers of `𝒬_k` see it, and we let `Y⁻(q)` be the set obtained from `Y(q)`
by deleting the first line of each rare pair that `q` sees. Then `(k,q,Y⁻(q))` is a chain for every
`q ∈ 𝒬_k`, and `∑_{q∈𝒬_k} |Y(q) ∖ Y⁻(q)| ≤ (w₀-1)|𝒴|²`."

Formalization: `Y(q) = metLines 𝒴 q`, `Y⁻(q) = W.pruned w₀ k 𝒴 q`, rare pairs `W.rarePairs w₀ k 𝒴`
(all ordered pairs of `𝒴 × 𝒴`, including `(a,a)`). `w₀ - 1` is a natural number since `w₀ ≥ 1`. -/
def lem_prune : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A,
      (∀ q ∈ W.Q k, W.IsChain w₀ ⟨k, q, W.pruned w₀ k Ycal q⟩) ∧
      ∑ q ∈ W.Q k, (metLines Ycal q \ W.pruned w₀ k Ycal q).card ≤ (w₀ - 1) * Ycal.card ^ 2

/-- Proof of `lem:prune` (line 4643): "Let `q ∈ 𝒬_k`. Every line of `Y⁻(q)` is met by `q`, as
`Y⁻(q) ⊆ Y(q)`." -/
def lem_prune.step_subset : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A, ∀ q ∈ W.Q k,
      W.pruned w₀ k Ycal q ⊆ metLines Ycal q ∧ ∀ a ∈ W.pruned w₀ k Ycal q, Meets q a

/-- Proof of `lem:prune` (line 4644): "If `q` sees a pair `(a,b)` of lines of `Y⁻(q)`, then `(a,b)`
is not rare, since otherwise `a` would have been deleted, and so at least `w₀` crossers of `𝒬_k` see
`(a,b)`." -/
def lem_prune.step_not_rare : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A, ∀ q ∈ W.Q k,
      ∀ a ∈ W.pruned w₀ k Ycal q, ∀ b ∈ W.pruned w₀ k Ycal q, Sees q a b →
        (a, b) ∉ W.rarePairs w₀ k Ycal ∧ w₀ ≤ W.seenBy k a b

/-- Proof of `lem:prune` (line 4645): "Hence, `(k,q,Y⁻(q))` is a chain." -/
def lem_prune.step_chain : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A, ∀ q ∈ W.Q k, W.IsChain w₀ ⟨k, q, W.pruned w₀ k Ycal q⟩

/-- Proof of `lem:prune` (line 4646): "Moreover, each line of `Y(q) ∖ Y⁻(q)` is the first line of a
rare pair that `q` sees, and distinct lines are the first lines of distinct pairs, so `q` sees at
least `|Y(q) ∖ Y⁻(q)|` rare pairs." -/
def lem_prune.step_injection : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A, ∀ q ∈ W.Q k,
      (∀ a ∈ metLines Ycal q \ W.pruned w₀ k Ycal q,
        ∃ π ∈ W.rarePairs w₀ k Ycal, π.1 = a ∧ Sees q π.1 π.2) ∧
      (metLines Ycal q \ W.pruned w₀ k Ycal q).card ≤
        ((W.rarePairs w₀ k Ycal).filter (fun π => Sees q π.1 π.2)).card

/-- Proof of `lem:prune` (line 4647): "Summing over all `q ∈ 𝒬_k`, we obtain that the sum in the
statement is at most the number of pairs `(π,q)` such that `π` is a rare pair and `q ∈ 𝒬_k` sees
`π`." -/
def lem_prune.step_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A,
      ∑ q ∈ W.Q k, (metLines Ycal q \ W.pruned w₀ k Ycal q).card ≤
        ((W.rarePairs w₀ k Ycal ×ˢ W.Q k).filter (fun t => Sees t.2 t.1.1 t.1.2)).card

/-- Proof of `lem:prune` (line 4648): "Since there are at most `|𝒴|²` rare pairs and each of them is
seen by at most `w₀-1` crossers of `𝒬_k`, we conclude that
`∑_{q∈𝒬_k}|Y(q)∖Y⁻(q)| ≤ (w₀-1)|𝒴|²`, as desired."

Formalization: the two counts and the resulting bound on the number of pairs `(π, q)` of a rare
pair `π` and a crosser `q ∈ 𝒬_k` that sees it (with `lem_prune.step_sum` this gives the bound of
the lemma). -/
def lem_prune.step_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ k ∈ W.windows, ∀ Ycal ⊆ W.A,
      (W.rarePairs w₀ k Ycal).card ≤ Ycal.card ^ 2 ∧
      (∀ π ∈ W.rarePairs w₀ k Ycal, W.seenBy k π.1 π.2 ≤ w₀ - 1) ∧
      ((W.rarePairs w₀ k Ycal ×ˢ W.Q k).filter (fun t => Sees t.2 t.1.1 t.1.2)).card ≤
        (w₀ - 1) * Ycal.card ^ 2

/-! ### `lem:levels` (lines 4657-4699) -/

/-- `lem:levels` (lines 4657-4661): "Consider a set of `M` chains such that the sets of all these
chains are contained in one set of at most `y'` lines and each line lies in at most one chain of each
window. Let `s` be the sum of the sizes of the sets of these chains. If `s ≥ 2Ly'` and
`s² > 2w₀L²y'M²`, then there is a sequence of `L+1` states whose chains belong to this set."

Formalization: `C` is the set of chains (`M = |C|`), `Ycal` the set of at most `y'` lines and the
other conditions are `IsLevelsInput`; `s = chainSizeSum C`. The inequalities are taken in `ℝ`, as
written (non-strict and strict). Reading: `y'` is a real number (not specified in the paper; the
statement holds for real `y'`, and the applications use integers). The conclusion: a list of `L+1`
states that is a sequence and all of whose chains lie in `C`. -/
def lem_levels : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ) (M s : ℕ),
      W.IsLevelsInput w₀ C Ycal y' → C.card = M → chainSizeSum C = s →
      2 * (L : ℝ) * y' ≤ s → 2 * (w₀ : ℝ) * (L : ℝ) ^ 2 * y' * (M : ℝ) ^ 2 < (s : ℝ) ^ 2 →
      ∃ l : List (WebState V), l.length = L + 1 ∧ W.IsSequence w₀ l ∧ ∀ st ∈ l, st.c ∈ C

/-- Proof of `lem:levels` (lines 4667-4668): "Let `H` be the digraph whose vertices are the states
`(c,x)` with `c ∈ 𝒞` and whose arcs are the legal transitions between these states. Since the windows
strictly increase along legal transitions, `H` has no loops."

Formalization: a legal transition increases the window, so it joins two distinct states (no legal
transition is a loop). Hence, for every finite set `C` of triples `(k, q, Y)` (chains or not:
`Legal` forces `k < k'` for any triples), the arcs of `H = statesDigraph w₀ C`, defined as the legal
transitions `(s, s')` between vertices of `H` with `s ≠ s'` (a `Digraph` has no loops by
definition), are exactly the legal transitions between the vertices of `H`, as in the paper's
definition of `H`. -/
def lem_levels.step_H_no_loops : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    (∀ s s' : WebState V, WebState.Legal w₀ s s' → s.c.k < s'.c.k ∧ s ≠ s') ∧
    ∀ C : Finset (WebChain V), (statesDigraph w₀ C).arcs =
      ((statesOf C) ×ˢ (statesOf C)).filter (fun e => WebState.Legal w₀ e.1 e.2)

/-- Proof of `lem:levels` (line 4669): "A path of `H` with `L+1` vertices is a sequence of `L+1`
states whose chains belong to `𝒞`, and so, by our assumption, `H` has no such path."

Formalization: the first half (the second half is the assumption made for contradiction): every
path of `H = statesDigraph w₀ C` with `L+1` vertices is a sequence whose chains lie in `C`, when the
members of `C` are chains. -/
def lem_levels.step_no_long_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ C : Finset (WebChain V), (∀ c ∈ C, W.IsChain w₀ c) →
      ∀ P : List (WebState V), IsPath (statesDigraph w₀ C) P → P.length = L + 1 →
        W.IsSequence w₀ P ∧ ∀ st ∈ P, st.c ∈ C

/-- Proof of `lem:levels` (line 4670): "Hence, by the Gallai--Roy--Vitaver Theorem (`prop:grv`),
there is a function `λ` from the vertices of `H` to `[L]` such that `λ(c,x) ≠ λ(c',x')` whenever the
transition from `(c,x)` to `(c',x')` is legal."

Formalization: under the assumption (for contradiction) that no sequence of `L+1` states has all its
chains in `C`, there is a level colouring `IsLevelColouring w₀ L C λ` (values in `[1, L]` on the
vertices of `H`, distinct at the two ends of every legal transition between vertices of `H`). -/
def lem_levels.step_grv : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ C : Finset (WebChain V), (∀ c ∈ C, W.IsChain w₀ c) →
      (¬ ∃ l : List (WebState V), l.length = L + 1 ∧ W.IsSequence w₀ l ∧ ∀ st ∈ l, st.c ∈ C) →
      ∃ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam

/-- Proof of `lem:levels` (lines 4671-4672), well-definedness of the level: "For a chain `c ∈ 𝒞` and a
line `a` at position `p` in `Y_c`, we call `lev_c(a) = λ(c,p-1)` the level of `a` in `c`. That is, the
level of `a` in `c` is the value of `λ` at the state of `c` immediately before `a`, whose upper part
begins with `a`."

Formalization: for `a ∈ Y_c`, with `p - 1 = c.rank a`: `(c, p-1)` is a state (`p - 1 < |Y_c|`), and
its upper part contains `a` and consists of `a` and lines after `a` (it begins with `a`). -/
def lem_levels.level_wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ c : WebChain V, W.IsChain w₀ c → ∀ a ∈ c.Y,
      c.rank a < c.Y.card ∧ a ∈ c.up (c.rank a) ∧
      ∀ b ∈ c.up (c.rank a), b ≠ a → Sees c.q a b

/-- Proof of `lem:levels`, claim (lines 4677-4678): "Consider the state of `c` immediately before the
first line of `Y*` in `c` ... The upper part of the former contains all of `Y*`".

Formalization: for a chain `c`, a set `Y* ⊆ Y_c` and its first line `a*` in the order of `c` (every
other line of `Y*` is seen after `a*`), `Y* ⊆ Up(c, p-1)` where `p - 1 = c.rank a*`. -/
def lem_levels.step_claim_up : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ c : WebChain V, W.IsChain w₀ c → ∀ Ystar ⊆ c.Y, ∀ a ∈ Ystar,
      (∀ b ∈ Ystar, b ≠ a → Sees c.q a b) → Ystar ⊆ c.up (c.rank a)

/-- Proof of `lem:levels`, claim (lines 4677-4678): "... and the state of `c'` immediately before the
last line of `Y*` in `c'`. ... the lower part of the latter contains `w₀` lines of `Y*`."

Formalization: for a chain `c'`, a set `Y* ⊆ Y_{c'}` and its last line `b*` in the order of `c'`
(every other line of `Y*` is seen before `b*`), the lines of `Y*` other than `b*` lie in
`Low(c', p'-1)` where `p' - 1 = c'.rank b*` (for `|Y*| = w₀ + 1` these are `w₀` lines). -/
def lem_levels.step_claim_low : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ c' : WebChain V, W.IsChain w₀ c' → ∀ Ystar ⊆ c'.Y, ∀ b ∈ Ystar,
      (∀ a ∈ Ystar, a ≠ b → Sees c'.q a b) → Ystar.erase b ⊆ c'.low (c'.rank b)

/-- Proof of `lem:levels`, claim (line 4679): "Hence, since `k_c < k_{c'}`, the transition from the
former to the latter is legal."

Formalization: for chains `c, c'` with `k_c < k_{c'}`, a set `Y*` of `w₀ + 1` common lines, its first
line `a*` in `c` and its last line `b*` in `c'`, the transition from `(c, c.rank a*)` to
`(c', c'.rank b*)` is legal. -/
def lem_levels.step_claim_legal : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ →
    ∀ c c' : WebChain V, W.IsChain w₀ c → W.IsChain w₀ c' → c.k < c'.k →
      ∀ Ystar ⊆ c.Y ∩ c'.Y, Ystar.card = w₀ + 1 →
      ∀ a ∈ Ystar, (∀ b ∈ Ystar, b ≠ a → Sees c.q a b) →
      ∀ b ∈ Ystar, (∀ a' ∈ Ystar, a' ≠ b → Sees c'.q a' b) →
        WebState.Legal w₀ ⟨c, c.rank a⟩ ⟨c', c'.rank b⟩

/-- Proof of `lem:levels`, claim (lines 4674-4680): "Let `c,c'` be chains of `𝒞` with `k_c<k_{c'}`, and
let `j` be a level. We claim that at most `w₀` lines have level `j` in both chains (see
`fig:levels`). Indeed, suppose that there is a set `Y*` of `w₀+1` common lines of the two chains, each
of which has level `j` in both of them. [...] By the definition of levels, we have `λ=j` at both
states, which contradicts the choice of `λ`, and the claim follows."

Formalization: for a level colouring `λ` of `H = statesDigraph w₀ C` (the function given by
`lem_levels.step_grv`), chains `c, c' ∈ C` with `k_c < k_{c'}` and `j ∈ [L]`, at most `w₀` common lines
of `c` and `c'` have level `j` in both. -/
def lem_levels.step_claim : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ C : Finset (WebChain V), (∀ c ∈ C, W.IsChain w₀ c) →
    ∀ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam →
    ∀ c ∈ C, ∀ c' ∈ C, c.k < c'.k → ∀ j ∈ Finset.Icc 1 L,
      ((c.Y ∩ c'.Y).filter (fun a => level lam c a = j ∧ level lam c' a = j)).card ≤ w₀

/-- Proof of `lem:levels` (lines 4682-4684): "For `a ∈ 𝒴` and `j ∈ [L]`, let `n_j(a)` be the number of
chains of `𝒞` in which `a` has level `j`. Since a line lies in at most one chain of each window, the
sum `∑_{a,j} binom(n_j(a), 2)` counts the pairs of chains from distinct windows that share a line at
the same level, each pair once for every such shared line."

Formalization: `n_j(a) = nLev C λ a j`, the sum over `a ∈ 𝒴` and `j ∈ [1, L]`. An (unordered) pair of
chains from distinct windows is written as the ordered pair `(c, c')` with `k_c < k_{c'}`; the
right-hand side counts the triples `(c, c', a)` of such a pair and a common line `a ∈ 𝒴` with the
same level in both chains. -/
def lem_levels.step_pair_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ),
      W.IsLevelsInput w₀ C Ycal y' →
    ∀ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam →
      ∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, (nLev C lam a j).choose 2 =
        ((C ×ˢ C ×ˢ Ycal).filter (fun t => t.1.k < t.2.1.k ∧ t.2.2 ∈ t.1.Y ∧ t.2.2 ∈ t.2.1.Y ∧
          level lam t.1 t.2.2 = level lam t.2.1 t.2.2)).card

/-- Proof of `lem:levels` (line 4685): "By the claim above, applied to each of the `L` levels, this sum
is at most `w₀L binom(M, 2)`." -/
def lem_levels.step_sum_bound : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ),
      W.IsLevelsInput w₀ C Ycal y' →
    ∀ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam →
      ∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, (nLev C lam a j).choose 2 ≤ w₀ * L * C.card.choose 2

/-- Proof of `lem:levels` (line 4686): "Moreover, we have `∑_{a,j} n_j(a) = s`, since each line of the
set of a chain has exactly one level in this chain." -/
def lem_levels.step_sum_s : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ),
      W.IsLevelsInput w₀ C Ycal y' →
    ∀ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam →
      ∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, nLev C lam a j = chainSizeSum C

/-- Proof of `lem:levels` (line 4687): "By the second hypothesis, we have `s>0`, and so
`y' ≥ |𝒴| ≥ 1`." -/
def lem_levels.step_s_pos : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ),
      W.IsLevelsInput w₀ C Ycal y' →
      2 * (w₀ : ℝ) * (L : ℝ) ^ 2 * y' * (C.card : ℝ) ^ 2 < (chainSizeSum C : ℝ) ^ 2 →
      0 < chainSizeSum C ∧ 1 ≤ Ycal.card ∧ (1 : ℝ) ≤ y'

/-- Proof of `lem:levels` (lines 4688-4696): "We apply the Cauchy--Schwarz inequality to the at most
`Ly'` numbers `n_j(a)` and obtain
`w₀LM²/2 ≥ ∑_{a,j} binom(n_j(a),2) = (1/2)∑_{a,j} n_j(a)² - s/2 ≥ s²/(2Ly') - s/2 ≥ s²/(4Ly')`,
where the last inequality follows from `s ≥ 2Ly'`."

Formalization: in the setting of the proof (hypotheses of `lem:levels` and a level colouring `λ`),
with `M = |C|`, `s = chainSizeSum C`, and the sums over `a ∈ 𝒴`, `j ∈ [1, L]`, computed in `ℝ`: the
numbers are indexed by `𝒴 × [1, L]`, of size at most `Ly'`, and the four relations of the display
hold. Of the hypothesis `s² > 2w₀L²y'M²` of `lem:levels`, the display uses only its consequence
`y' ≥ 1` (line 4687, `lem_levels.step_s_pos`), which is taken as the hypothesis instead: with
`s² > 2w₀L²y'M²` and a level colouring, the hypotheses could never hold together (that is the
contradiction the proof derives), and the step would hold vacuously. -/
def lem_levels.step_chain_ineq : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ) (M s : ℕ),
      W.IsLevelsInput w₀ C Ycal y' → C.card = M → chainSizeSum C = s →
      2 * (L : ℝ) * y' ≤ s → (1 : ℝ) ≤ y' →
    ∀ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam →
      ((Ycal ×ˢ Finset.Icc 1 L).card : ℝ) ≤ L * y' ∧
      (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, ((nLev C lam a j).choose 2 : ℝ)) ≤
        (w₀ : ℝ) * L * (M : ℝ) ^ 2 / 2 ∧
      (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, ((nLev C lam a j).choose 2 : ℝ)) =
        (1 / 2) * (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, (nLev C lam a j : ℝ) ^ 2) - (s : ℝ) / 2 ∧
      (s : ℝ) ^ 2 / (2 * L * y') - (s : ℝ) / 2 ≤
        (1 / 2) * (∑ a ∈ Ycal, ∑ j ∈ Finset.Icc 1 L, (nLev C lam a j : ℝ) ^ 2) - (s : ℝ) / 2 ∧
      (s : ℝ) ^ 2 / (4 * L * y') ≤ (s : ℝ) ^ 2 / (2 * L * y') - (s : ℝ) / 2

/-- Proof of `lem:levels` (line 4697): "This contradicts the hypothesis `s² > 2w₀L²y'M²`."
Formalization: the arithmetic of this step: if `L, y' > 0` and `w₀LM²/2 ≥ s²/(4Ly')`, then
`s² ≤ 2w₀L²y'M²` (real numbers). -/
def lem_levels.step_contradiction : Prop :=
  ∀ w₀ L y' M s : ℝ, 0 < L → 0 < y' → s ^ 2 / (4 * L * y') ≤ w₀ * L * M ^ 2 / 2 →
    ¬ (2 * w₀ * L ^ 2 * y' * M ^ 2 < s ^ 2)

/-- Remark after `lem:levels` (lines 4701-4703): "We remark that the count of pairs of chains in the
proof of `lem:levels` follows the double-counting argument of [KovariST54, Section 4]. Namely, we
apply this argument to the bipartite graph in which a chain `c ∈ 𝒞` is adjacent to a pair `(a,j)` if
`a` has level `j` in `c`, so that `n_j(a)` is the degree of `(a,j)`. By the claim, any two chains of
distinct windows have at most `w₀L` common neighbors in this graph, and two chains of the same window
have none, since each line lies in at most one chain of each window."

Formalization: the mathematical assertions of the last sentence, in the setting of the proof (the
attribution is not formalized; that `n_j(a)` is the degree of `(a,j)` is the definition `nLev`). The
common neighbours of `c` and `c'` are `commonNbrs 𝒴 L λ c c'`. Reading: "any two chains" and "two
chains of the same window" are two distinct chains, `c ≠ c'`. The text settles this: a chain `c` with
a non-empty set has every pair `(a, lev_c(a))`, `a ∈ Y_c`, as a common neighbour with itself, which
would contradict "two chains of the same window have none". -/
def sec_chains_levels.kst_remark : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (C : Finset (WebChain V)) (Ycal : Finset (List V)) (y' : ℝ),
      W.IsLevelsInput w₀ C Ycal y' →
    ∀ lam : WebState V → ℕ, IsLevelColouring w₀ L C lam →
    ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      (c.k ≠ c'.k → (commonNbrs Ycal L lam c c').card ≤ w₀ * L) ∧
      (c.k = c'.k → commonNbrs Ycal L lam c c' = ∅)

/-- `fig:levels` (caption, lines 4735-4743): "The configuration excluded by the claim in the proof of
`lem:levels`, for `w₀=2` and `j=2`. The chain `c` has window `k_c` and set `{a₁,…,a₆}`, and the chain
`c'` has window `k_{c'}>k_c` and set `{a₇,a₈,a₃,a₅,a₄,a₉}`, each set listed in its order. The level
of every line is written above or below it (gray), and the set `Y*={a₃,a₄,a₅}` (boxed) consists of
`w₀+1` common lines of level `2` in both chains. The dashed segments mark the state `(c,2)`,
immediately before the first line `a₃` of `Y*` in `c`, and the state `(c',4)`, immediately before the
last line `a₄` of `Y*` in `c'`. The set `Up(c,2)` contains all of `Y*`, and it shares with `Low(c',4)`
the `w₀` lines `a₃` and `a₅` (blue arrows). Thus, since `k_c<k_{c'}`, the transition from `(c,2)` to
`(c',4)` is legal. By the definition of levels, `λ(c,2)` and `λ(c',4)` are the levels of `a₃` in `c`
and of `a₄` in `c'`, respectively. Hence, `λ(c,2)=λ(c',4)=2`, which contradicts the choice of `λ`. The
chains and the levels are sample data."

Formalization: for every windowed web, `w₀ = 2`, nine distinct lines `a 1, …, a 9`, chains `c, c'` with
`k_c < k_{c'}` whose sets and orders are as stated, and a function `λ` on states whose levels are the
drawn ones (levels `1,1,2,2,2,3` of `a₁,…,a₆` in `c` and `3,1,2,2,2,3` of `a₇,a₈,a₃,a₅,a₄,a₉` in
`c'`): the caption's assertions hold. "Which contradicts the choice of `λ`": `λ` takes the same value
at the two ends of the legal transition from `(c,2)` to `(c',4)`, so `λ` is not a level colouring
(`IsLevelColouring`, line 4670) of the digraph `H` of any set of chains containing `c` and `c'`, for
every `L` (the last conjunct quantifies over every `L : ℕ`, without `3 ≤ L`: the failure comes from
the second condition of `IsLevelColouring`, whatever `L` is). The
function `λ` itself is arbitrary here: requiring it to be a level colouring would make the hypotheses
contradictory, which is the point of the figure. -/
def fig_levels : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V), IsWindowedWeb D W →
    ∀ a : ℕ → List V, (∀ i ∈ Finset.Icc 1 9, ∀ j ∈ Finset.Icc 1 9, a i = a j → i = j) →
    ∀ (c c' : WebChain V) (lam : WebState V → ℕ),
      W.IsChain 2 c → W.IsChain 2 c' → c.k < c'.k →
      c.Y = {a 1, a 2, a 3, a 4, a 5, a 6} → c'.Y = {a 7, a 8, a 3, a 5, a 4, a 9} →
      [1, 2, 3, 4, 5, 6].Pairwise (fun i j => Sees c.q (a i) (a j)) →
      [7, 8, 3, 5, 4, 9].Pairwise (fun i j => Sees c'.q (a i) (a j)) →
      level lam c (a 1) = 1 → level lam c (a 2) = 1 → level lam c (a 3) = 2 →
      level lam c (a 4) = 2 → level lam c (a 5) = 2 → level lam c (a 6) = 3 →
      level lam c' (a 7) = 3 → level lam c' (a 8) = 1 → level lam c' (a 3) = 2 →
      level lam c' (a 5) = 2 → level lam c' (a 4) = 2 → level lam c' (a 9) = 3 →
      let Ystar : Finset (List V) := {a 3, a 4, a 5}
      (Ystar ⊆ c.Y ∩ c'.Y ∧ Ystar.card = 2 + 1 ∧
        ∀ b ∈ Ystar, level lam c b = 2 ∧ level lam c' b = 2) ∧
      (c.rank (a 3) = 2 ∧ ∀ b ∈ Ystar, b ≠ a 3 → Sees c.q (a 3) b) ∧
      (c'.rank (a 4) = 4 ∧ ∀ b ∈ Ystar, b ≠ a 4 → Sees c'.q b (a 4)) ∧
      Ystar ⊆ c.up 2 ∧ c.up 2 ∩ c'.low 4 = {a 3, a 5} ∧
      WebState.Legal 2 ⟨c, 2⟩ ⟨c', 4⟩ ∧
      lam ⟨c, 2⟩ = level lam c (a 3) ∧ lam ⟨c', 4⟩ = level lam c' (a 4) ∧
      lam ⟨c, 2⟩ = 2 ∧ lam ⟨c', 4⟩ = 2 ∧
      ∀ (L : ℕ) (C : Finset (WebChain V)), c ∈ C → c' ∈ C → ¬ IsLevelColouring 2 L C lam

/-! ### The construction before `lem:seqpath` (lines 4756-4766) -/

/-- Line 4758: "Since the windows strictly increase along a sequence, we have `k₀ < ⋯ < k_L`."
Formalization: for a sequence `(c_i, x_i)`, `0 ≤ i ≤ L` (the list `[s 0, …, s L]`), the windows
`k_i = (s i).c.k` satisfy `k_i < k_j` for `i < j ≤ L`. -/
def sec_chains_clusters.windows_increase : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ s : ℕ → WebState V, W.IsSequence w₀ ((List.range (L + 1)).map s) →
      ∀ i j, i < j → j ≤ L → (s i).c.k < (s j).c.k

/-- Line 4759: "For `1 ≤ i ≤ L`, we choose a set `U_i ⊆ Up(c_{i-1},x_{i-1}) ∩ Low(c_i,x_i)` with
`|U_i| = w₀`, which is possible since the transitions are legal."
Formalization: for every sequence `[s 0, …, s L]` there is a choice `U` of these sets
(`IsSeqConstruction`). -/
def sec_chains_clusters.choose_U : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ s : ℕ → WebState V, W.IsSequence w₀ ((List.range (L + 1)).map s) →
      ∃ U : ℕ → Finset (List V), W.IsSeqConstruction w₀ L s U

/-- Lines 4760-4761: "Now let `1 ≤ i ≤ L-1`, so that `(c_i,x_i)` is an internal state of the sequence.
The sets `U_i ⊆ Low(c_i,x_i)` and `U_{i+1} ⊆ Up(c_i,x_i)` are disjoint, and every line of `U_i`
precedes every line of `U_{i+1}` in the order of the chain `c_i`."
Formalization: "precedes in the order of the chain `c_i`" is: the crosser `q_i = (s i).c.q` of `c_i`
sees `(a, b)` (line 4527). -/
def sec_chains_clusters.U_disjoint_ordered : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1),
        U i ⊆ (s i).low ∧ U (i + 1) ⊆ (s i).up ∧ Disjoint (U i) (U (i + 1)) ∧
        ∀ a ∈ U i, ∀ b ∈ U (i + 1), Sees (s i).c.q a b

/-- Line 4762: "Moreover, for every line `a ∈ U_i ∪ U_{i+1}`, the subpath `a[k_i]` is non-empty, since
`a` lies in `Y_i` and is therefore met by the crosser of `c_i`, which lies inside `I_{k_i}`." (For
`1 ≤ i ≤ L-1`.) -/
def sec_chains_clusters.pieces_nonempty : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ a ∈ U i ∪ U (i + 1),
        a ∈ (s i).c.Y ∧ Meets (s i).c.q a ∧ W.piece a (s i).c.k ≠ []

/-- Line 4765, tacit well-definedness of `𝒫_i`: "For `1 ≤ i ≤ L-2`, let `𝒫_i` consist of the subpaths
of the lines `b ∈ U_{i+1}` from the last vertex of `b[k_i]` to the first vertex of `b[k_{i+1}]`."
Formalization: both pieces are non-empty and the last vertex of `b[k_i]` precedes the first vertex of
`b[k_{i+1}]` on `b`, so that the subpath `b[en(b[k_i]), st(b[k_{i+1}])]` (`WindowedWeb.gap`) is
defined. -/
def sec_chains_clusters.gap_wd : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 2), ∀ b ∈ U (i + 1),
        ∃ u v, EndsAt (W.piece b (s i).c.k) u ∧ StartsAt (W.piece b (s (i + 1)).c.k) v ∧
          Precedes b u v

/-! ### `lem:seqpath` (lines 4768-4810) -/

/-- `lem:seqpath` (lines 4768-4776): "Let `(c_i,x_i)`, `0 ≤ i ≤ L`, be a sequence, and let `k_i`, `Y_i`,
`U_i`, `S_i`, `A(S_i)`, `B(S_i)`, and `𝒫_i` be as in the construction above. Then the clusters
`S_1,…,S_{L-1}`, with the sets `A(S_i)` and `B(S_i)`, and the linkages `𝒫_1,…,𝒫_{L-2}` form a path of
well-linked sets of width `w₀` and length `L-2` in the union of the lines and the crossers (hence in
`D`), and the following hold:
(i) for `1 ≤ i ≤ L-1`, all vertices of `S_i` lie in `I_{k_i}`;
(ii) `A(S_1)` has exactly one vertex, `st(a[k_1])`, on each line `a ∈ U_1`, and `B(S_{L-1})` has exactly
one, `en(b[k_{L-1}])`, on each line `b ∈ U_L`. Moreover, no vertex of a line `a ∈ U_1` that precedes
`st(a[k_1])`, and no vertex of a line `b ∈ U_L` that comes after `en(b[k_{L-1}])`, lies in the union of
this path of well-linked sets."

Formalization: `p = W.seqPathData s U` (clusters `cluster`, interfaces `clusterA`, `clusterB`,
linkages `gapLinkage`), for every sequence `[s 0, …, s L]` and every choice `U` as in the construction
(`IsSeqConstruction`). The path has clusters indexed `1, …, L-1` (`IsWLPath … 1 (L-1)`, length
`L-2`, the index shift of line 3510); "the union of the lines and the crossers" is `W.unionGraph`;
"the union of this path" is `p.part 1 (L-1)` (clusters and joining paths). "Has exactly one vertex,
`v`, on the line `a`" is: the vertices of the interface that lie on `a` form the set `{v}`. -/
def lem_seqpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      let p := W.seqPathData s U
      IsWLPath W.unionGraph p w₀ 1 (L - 1) ∧ IsWLPath D p w₀ 1 (L - 1) ∧
      (∀ i ∈ Finset.Icc 1 (L - 1), (p.S i).verts ⊆ W.I (s i).c.k) ∧
      (∀ a ∈ U 1, ∃ v, StartsAt (W.piece a (s 1).c.k) v ∧ (p.A 1).filter (fun x => x ∈ a) = {v}) ∧
      (∀ b ∈ U L, ∃ v, EndsAt (W.piece b (s (L - 1)).c.k) v ∧
        (p.B (L - 1)).filter (fun x => x ∈ b) = {v}) ∧
      (∀ a ∈ U 1, ∀ u v, StartsAt (W.piece a (s 1).c.k) u → Precedes a v u →
        v ∉ (p.part 1 (L - 1)).verts) ∧
      (∀ b ∈ U L, ∀ u v, EndsAt (W.piece b (s (L - 1)).c.k) u → Precedes b u v →
        v ∉ (p.part 1 (L - 1)).verts)

/-- Proof of `lem:seqpath` (lines 4779-4780): "Let `1 ≤ i ≤ L-1`. By construction, `S_i` lies inside
`I_{k_i}`, and this proves (i)." -/
def lem_seqpath.step_window : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), (W.cluster s U i).verts ⊆ W.I (s i).c.k

/-- Proof of `lem:seqpath` (line 4781): "Since `k_1 < ⋯ < k_{L-1}` and the windows are pairwise
disjoint, the clusters are pairwise disjoint." -/
def lem_seqpath.step_clusters_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ j ∈ Finset.Icc 1 (L - 1), i ≠ j →
        VDisjoint (W.cluster s U i) (W.cluster s U j)

/-- Proof of `lem:seqpath` (line 4782): "Moreover, the interfaces `A(S_i)` and `B(S_i)` are disjoint
and have size `w₀`, since `U_i` and `U_{i+1}` are disjoint sets of `w₀` lines each and distinct lines
are disjoint." Formalization: also the tacit inclusions `A(S_i), B(S_i) ⊆ V(S_i)` required by
`def:wl-path`. -/
def lem_seqpath.step_interfaces : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1),
        W.clusterA s U i ⊆ (W.cluster s U i).verts ∧ W.clusterB s U i ⊆ (W.cluster s U i).verts ∧
        Disjoint (W.clusterA s U i) (W.clusterB s U i) ∧
        (W.clusterA s U i).card = w₀ ∧ (W.clusterB s U i).card = w₀

/-- Proof of `lem:seqpath` (lines 4785-4786): "Let `A' ⊆ A(S_i)` and `B' ⊆ B(S_i)` be sets of equal
size `m`, and let `X` be a set of fewer than `m` vertices. The `m` incoming subpaths that start in `A'`
are disjoint, so one of them, say `a[k_i]`, avoids `X`."
Formalization: for `A' ⊆ A(S_i)` and a vertex set `X` with `|X| < |A'| = m`, some line `a ∈ U_i` has
its piece `a[k_i]` starting in `A'` and disjoint from `X`. -/
def lem_seqpath.step_wl_avoid_a : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ A' ⊆ W.clusterA s U i, ∀ X : Finset V, X.card < A'.card →
        ∃ a ∈ U i, (∃ v ∈ A', StartsAt (W.piece a (s i).c.k) v) ∧
          Disjoint (W.piece a (s i).c.k).toFinset X

/-- Proof of `lem:seqpath` (line 4787): "Similarly, one of the outgoing subpaths that end in `B'`, say
`b[k_i]`, avoids `X`." Formalization: for `B' ⊆ B(S_i)` and `|X| < |B'|`, some line `b ∈ U_{i+1}` has
its piece `b[k_i]` ending in `B'` and disjoint from `X`. -/
def lem_seqpath.step_wl_avoid_b : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ B' ⊆ W.clusterB s U i, ∀ X : Finset V, X.card < B'.card →
        ∃ b ∈ U (i + 1), (∃ v ∈ B', EndsAt (W.piece b (s i).c.k) v) ∧
          Disjoint (W.piece b (s i).c.k).toFinset X

/-- Proof of `lem:seqpath` (line 4788): "Since `a` precedes `b` in the order of the chain `c_i`, at
least `w₀` crossers of `𝒬_{k_i}` see `(a,b)`, by the definition of a chain." (For `a ∈ U_i`,
`b ∈ U_{i+1}`.) -/
def lem_seqpath.step_wl_crossers : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ a ∈ U i, ∀ b ∈ U (i + 1),
        Sees (s i).c.q a b ∧ w₀ ≤ W.seenBy (s i).c.k a b

/-- Proof of `lem:seqpath` (line 4790): "Moreover, they meet `a`, and hence `a[k_i]`, so they lie in
`S_i`." Formalization: every crosser `q' ∈ 𝒬_{k_i}` that meets a line `a ∈ U_i` meets `a[k_i]` and is
a subgraph of `S_i`. -/
def lem_seqpath.step_wl_crossers_in_S : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ a ∈ U i, ∀ q' ∈ W.Q (s i).c.k, Meets q' a →
        Meets q' (W.piece a (s i).c.k) ∧ (listGraph q').IsSubgraph (W.cluster s U i)

/-- Proof of `lem:seqpath` (lines 4789 and 4791): "These crossers are pairwise disjoint, since
`𝒬_{k_i}` is a linkage. [...] Since `m ≤ w₀`, one of them, say `q'`, avoids `X`."
Formalization: for `A' ⊆ A(S_i)` (so `m = |A'| ≤ w₀`), a vertex set `X` with `|X| < m`, and lines
`a ∈ U_i`, `b ∈ U_{i+1}`, some crosser `q' ∈ 𝒬_{k_i}` sees `(a, b)` and avoids `X`. -/
def lem_seqpath.step_wl_crosser_avoids : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ A' ⊆ W.clusterA s U i, ∀ X : Finset V, X.card < A'.card →
        ∀ a ∈ U i, ∀ b ∈ U (i + 1),
          ∃ q' ∈ W.Q (s i).c.k, Sees q' a b ∧ Disjoint q'.toFinset X

/-- Proof of `lem:seqpath` (line 4792): "By following `a[k_i]` from its first vertex to the first
vertex of `q'` on `a`, then `q'` up to its first vertex on `b`, and then `b[k_i]` up to its last vertex,
we obtain an `A'`-`B'`-walk in `S_i - X`."
Formalization: for `A' ⊆ A(S_i)`, `B' ⊆ B(S_i)`, a vertex set `X`, a line `a ∈ U_i` whose piece starts
in `A'` and avoids `X`, a line `b ∈ U_{i+1}` whose piece ends in `B'` and avoids `X`, and a crosser
`q' ∈ 𝒬_{k_i}` that sees `(a,b)` and avoids `X`, there is a walk of `S_i - X` that starts in `A'` and
ends in `B'`. -/
def lem_seqpath.step_wl_walk : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ A' ⊆ W.clusterA s U i, ∀ B' ⊆ W.clusterB s U i,
      ∀ X : Finset V,
      ∀ a ∈ U i, (∃ v ∈ A', StartsAt (W.piece a (s i).c.k) v) →
        Disjoint (W.piece a (s i).c.k).toFinset X →
      ∀ b ∈ U (i + 1), (∃ v ∈ B', EndsAt (W.piece b (s i).c.k) v) →
        Disjoint (W.piece b (s i).c.k).toFinset X →
      ∀ q' ∈ W.Q (s i).c.k, Sees q' a b → Disjoint q'.toFinset X →
        ∃ Wk : List V, IsWalk ((W.cluster s U i).deleteVerts X) Wk ∧ IsXYPath A' B' Wk

/-- Proof of `lem:seqpath` (line 4793): "Thus, by `obs:walk-path`, `S_i - X` contains an `A'`-`B'`-path."
Formalization: in the setting of the step (`A' ⊆ A(S_i)`, `B' ⊆ B(S_i)` of equal size `m`, `|X| < m`). -/
def lem_seqpath.step_wl_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ A' ⊆ W.clusterA s U i, ∀ B' ⊆ W.clusterB s U i,
        A'.card = B'.card → ∀ X : Finset V, X.card < A'.card →
          ∃ P : List V, IsPath ((W.cluster s U i).deleteVerts X) P ∧ IsXYPath A' B' P

/-- Proof of `lem:seqpath` (line 4794): "Since `X` was arbitrary, every `A'`-`B'`-separator in `S_i` has
at least `m` vertices." -/
def lem_seqpath.step_wl_separator : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ A' ⊆ W.clusterA s U i, ∀ B' ⊆ W.clusterB s U i,
        A'.card = B'.card →
          ∀ X : Finset V, IsSeparator (W.cluster s U i) A' B' X → A'.card ≤ X.card

/-- Proof of `lem:seqpath` (line 4795): "Hence, by `prop:menger`, `S_i` contains an `A'`-`B'`-linkage of
order `m`, as required." -/
def lem_seqpath.step_wl_menger : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1), ∀ A' ⊆ W.clusterA s U i, ∀ B' ⊆ W.clusterB s U i,
        A'.card = B'.card →
          ∃ R : Finset (List V), IsXYLinkage (W.cluster s U i) A' B' R ∧ R.card = A'.card

/-- Proof of `lem:seqpath` (line 4784): "We next show that `A(S_i)` is well-linked to `B(S_i)` in
`S_i`." (Proved by lines 4785-4795.) -/
def lem_seqpath.step_wl : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 1),
        WellLinkedTo (W.cluster s U i) (W.clusterA s U i) (W.clusterB s U i)

/-- Proof of `lem:seqpath` (line 4797): "Each `𝒫_i` consists of `w₀` subpaths of distinct lines
`b ∈ U_{i+1}`, from the last vertex of `b[k_i]`, which lies in `B(S_i)`, to the first vertex of
`b[k_{i+1}]`, which lies in `A(S_{i+1})`."
Formalization: for `1 ≤ i ≤ L-2`, `𝒫_i` is a `B(S_i)`-`A(S_{i+1})`-linkage of order `w₀` of the union of
the lines and the crossers (its paths are subpaths of lines). -/
def lem_seqpath.step_gaps_linkage : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 2),
        IsXYLinkage W.unionGraph (W.clusterB s U i) (W.clusterA s U (i + 1)) (W.gapLinkage s U i) ∧
        (W.gapLinkage s U i).card = w₀

/-- Proof of `lem:seqpath` (line 4799): "Since every cluster lies in its window and every line meets the
windows in their order, each gap meets the clusters only at its ends."
Formalization: every vertex of a gap (a path of `𝒫_i`, `1 ≤ i ≤ L-2`) that lies in a cluster
`S_h`, `1 ≤ h ≤ L-1`, is the first or the last vertex of the gap. -/
def lem_seqpath.step_gaps_meet_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 2), ∀ Q ∈ W.gapLinkage s U i, ∀ v ∈ Q,
        (∃ h ∈ Finset.Icc 1 (L - 1), v ∈ (W.cluster s U h).verts) → StartsAt Q v ∨ EndsAt Q v

/-- Proof of `lem:seqpath` (line 4800): "Gaps on different lines are disjoint, and two gaps on the same
line occupy disjoint intervals of this line whenever the indices of their linkages differ by at
least two."
Formalization: for `1 ≤ i, j ≤ L-2`, `b ∈ U_{i+1}` and `b' ∈ U_{j+1}`, the gap of `𝒫_i` on `b` and the
gap of `𝒫_j` on `b'` are disjoint if `b ≠ b'`, and also if `b = b'` and `j ≥ i + 2`. -/
def lem_seqpath.step_gaps_same_line : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 2), ∀ j ∈ Finset.Icc 1 (L - 2), ∀ b ∈ U (i + 1), ∀ b' ∈ U (j + 1),
        (b ≠ b' → Disjoint (W.gap b (s i).c.k (s (i + 1)).c.k).toFinset
          (W.gap b' (s j).c.k (s (j + 1)).c.k).toFinset) ∧
        (b = b' → i + 2 ≤ j → Disjoint (W.gap b (s i).c.k (s (i + 1)).c.k).toFinset
          (W.gap b' (s j).c.k (s (j + 1)).c.k).toFinset)

/-- Proof of `lem:seqpath` (line 4801): "Moreover, gaps of consecutive linkages `𝒫_i` and `𝒫_{i+1}`
cannot lie on the same line, since `U_{i+1} ∩ U_{i+2} = ∅`."
Formalization: for `1 ≤ i` and `i + 1 ≤ L-2`, the lines `U_{i+1}` of the gaps of `𝒫_i` and the lines
`U_{i+2}` of the gaps of `𝒫_{i+1}` are disjoint sets. -/
def lem_seqpath.step_gaps_consecutive : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i, 1 ≤ i → i + 1 ≤ L - 2 → Disjoint (U (i + 1)) (U (i + 2))

/-- Proof of `lem:seqpath` (line 4803): "By construction, this path lies in the union of the lines and
the crossers."
Formalization: the union `D(𝒮,𝒫) = p.part 1 (L-1)` of the path and each cluster `S_i` are subgraphs of
`W.unionGraph`, and (tacit, for "hence in `D`") the union of the lines and the crossers is a subgraph
of `D`. The first conjunct is the assertion of line 4803. Departure from the order of the text: the
path of well-linked sets is stated directly in `W.unionGraph` (`lem_seqpath.step_is_path`), using the
second conjunct (each cluster lies in the union) and the linkages of
`lem_seqpath.step_gaps_linkage`; the third conjunct gives "hence in `D`" in `lem_seqpath`. -/
def lem_seqpath.step_in_union : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ((W.seqPathData s U).part 1 (L - 1)).IsSubgraph W.unionGraph ∧
      (∀ i ∈ Finset.Icc 1 (L - 1), (W.cluster s U i).IsSubgraph W.unionGraph) ∧
      W.unionGraph.IsSubgraph D

/-- Proof of `lem:seqpath` (line 4802): "Hence, all the disjointness requirements of `def:wl-path`
hold, and we obtain a path of well-linked sets of width `w₀` and length `L-2`."
Formalization: the clusters `S_1, …, S_{L-1}` and the linkages `𝒫_1, …, 𝒫_{L-2}` form a path of
well-linked sets of width `w₀` in the union of the lines and the crossers (the digraph in which the
linkages of `lem_seqpath.step_gaps_linkage` live). -/
def lem_seqpath.step_is_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      IsWLPath W.unionGraph (W.seqPathData s U) w₀ 1 (L - 1)

/-- Proof of `lem:seqpath` (line 4805): "Since distinct lines are disjoint, the outer interfaces
`A(S_1)` and `B(S_{L-1})` have exactly the vertices stated in (ii)." -/
def lem_seqpath.step_outer_interfaces : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      (∀ a ∈ U 1, ∃ v, StartsAt (W.piece a (s 1).c.k) v ∧
        (W.clusterA s U 1).filter (fun x => x ∈ a) = {v}) ∧
      (∀ b ∈ U L, ∃ v, EndsAt (W.piece b (s (L - 1)).c.k) v ∧
        (W.clusterB s U (L - 1)).filter (fun x => x ∈ b) = {v})

/-- Proof of `lem:seqpath` (line 4806): "Moreover, by (i), every cluster `S_i` lies in `I_{k_i}`, and
every gap of `𝒫_i` lies, along its line, between `I_{k_i}` and `I_{k_{i+1}}`."
Formalization of the second half (the first half is `lem_seqpath.step_window`): for `1 ≤ i ≤ L-2` and
`b ∈ U_{i+1}`, every vertex of the gap of `𝒫_i` on `b` is equal to or after `en(b[k_i])`, and equal to
or before `st(b[k_{i+1}])`, on `b`. -/
def lem_seqpath.step_gap_between : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ i ∈ Finset.Icc 1 (L - 2), ∀ b ∈ U (i + 1), ∀ u v,
        EndsAt (W.piece b (s i).c.k) u → StartsAt (W.piece b (s (i + 1)).c.k) v →
        ∀ x ∈ W.gap b (s i).c.k (s (i + 1)).c.k,
          (x = u ∨ Precedes b u x) ∧ (x = v ∨ Precedes b x v)

/-- Proof of `lem:seqpath` (line 4807): "Thus, on a line `a ∈ U_1`, the union of the path has no vertex
before `st(a[k_1])`, the first vertex of `a` in `I_{k_1}`." -/
def lem_seqpath.step_no_before : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ a ∈ U 1, ∀ u v, StartsAt (W.piece a (s 1).c.k) u → Precedes a v u →
        v ∉ ((W.seqPathData s U).part 1 (L - 1)).verts

/-- Proof of `lem:seqpath` (lines 4808-4809): "Similarly, on a line `b ∈ U_L`, the union of the path has
no vertex after `en(b[k_{L-1}])`, the last vertex of `b` in `I_{k_{L-1}}`. This proves the rest of (ii),
and the lemma follows." -/
def lem_seqpath.step_no_after : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w₀ L : ℕ),
    IsWindowedWeb D W → 1 ≤ w₀ → 3 ≤ L →
    ∀ (s : ℕ → WebState V) (U : ℕ → Finset (List V)), W.IsSeqConstruction w₀ L s U →
      ∀ b ∈ U L, ∀ u v, EndsAt (W.piece b (s (L - 1)).c.k) u → Precedes b u v →
        v ∉ ((W.seqPathData s U).part 1 (L - 1)).verts

end Paper.Statements
