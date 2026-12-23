import Paper.Defs.Digraph
import Paper.Defs.Prelim
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod

/-!
# Minimal linkages, the residual digraph and cuts (Section 4, `sec:time`, lines 4045-4491)

Minimal linkages and rerouting (`def:minimal`, after `lem:reroute-exists`), the residual digraph of a
linkage and a subgraph (`def:residual`), closed sets, cuts, the sets `Bef(Ω)` and `X(Ω)`, simple rows
(`def:cuts`), the chain of cuts of `lem:chain-of-cuts`, the local objects of the proof of
`lem:chain-of-cuts`, the flow interpretation of the residual digraph (lines 4152-4156), and the explicit
digraphs of the figures `fig:minimal`, `fig:residual`, `fig:simple-row`, `fig:separator-cut` and
`fig:residual-cycle`.

Conventions. A linkage is a `Finset (List V)` (core `IsLinkage`); `V(𝓡) = linkVerts 𝓡`,
`D(𝓡 ∪ G) = linkUnion 𝓡 G` (defined in `Paper.Defs.Prelim`, Section 3.1, line 3309; in `def:residual`
this digraph is called `Γ`),
`E(𝓡) = (linkGraph 𝓡).arcs`, `st(𝓡) = starts 𝓡`, `en(𝓡) = ends 𝓡`. The residual digraph lives on
`V × Bool`, where `false` stands for `-` and `true` for `+`.
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Minimal linkages and rerouting (`sec:time-minimal`) -/

/-- `def:minimal` (lines 4063-4067): "Let `G` be a subgraph of `D`, and let `𝓡` be a linkage. We say
that `𝓡` is `G`-minimal if, for every arc `e ∈ E(𝓡) ∖ E(G)`, there is no `st(𝓡)`-`en(𝓡)`-linkage of
order `|𝓡|` in `D(𝓡 ∪ G) - e`."

Formalization: `IsMinimalWrt G 𝓡` says that for every arc `e` of `D(𝓡)` that is not an arc of `G`,
no `st(𝓡)`-`en(𝓡)`-linkage `𝓛` of the digraph `D(𝓡 ∪ G) - e` has `|𝓛| = |𝓡|`. Readings: `D(𝓡 ∪ G) - e`
deletes only the arc `e` and keeps all vertices (Section 3.1, "`D - e` arises from `D` by deleting
`e`"); "of order `|𝓡|`" is "exactly `|𝓡|`" as written. The condition does not involve `D`; the setting
of the definition ("`G` a subgraph of `D`", "`𝓡` a linkage", read as a linkage of `D`) is a hypothesis
of every statement that uses the notion. The empty linkage is `G`-minimal (no arc to check). -/
def IsMinimalWrt (G : Digraph V) (R : Finset (List V)) : Prop :=
  ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs →
    ¬ ∃ L, IsXYLinkage ((linkUnion R G).deleteArc e) (starts R) (ends R) L ∧ L.card = R.card

/-- `def:minimal` (line 4066): "For a linkage `𝓠`, we say that `𝓡` is `𝓠`-minimal if it is
`D(𝓠)`-minimal." Formalization: `IsMinimalWrt (linkGraph 𝓠) 𝓡`; that `𝓠` is a linkage is a
hypothesis of the statements that use the notion. -/
def IsLinkMinimal (Q R : Finset (List V)) : Prop := IsMinimalWrt (linkGraph Q) R

/-- Line 4070: "If `𝓡` is `𝓠`-minimal for a linkage `𝓠`, then we call `𝓡,𝓠` a minimal pair."
Formalization: `IsMinimalPair D 𝓡 𝓠` says that `𝓡` and `𝓠` are linkages of `D` and `𝓡` is
`𝓠`-minimal. The pair is ordered: the first linkage is the minimal one. Reading: "a linkage" (for both
`𝓡`, from the setting of `def:minimal`, and `𝓠`) is a linkage of the ambient digraph `D`. -/
def IsMinimalPair (D : Digraph V) (R Q : Finset (List V)) : Prop :=
  IsLinkage D R ∧ IsLinkage D Q ∧ IsLinkMinimal Q R

/-- "the same order and terminal sets as `𝓡`" (`lem:reroute-exists`, line 4106; line 4069), read
from line 4121 ("rerouting keeps the order, the set of starts, and the set of ends of a linkage"):
`|𝓡'| = |𝓡|`, `st(𝓡') = st(𝓡)` and `en(𝓡') = en(𝓡)`. The paper does not define "terminal sets"; the
reading "the set of starts and the set of ends" is settled by line 4121. Which start is joined to
which end is not prescribed. -/
def SameOrderTerminals (R R' : Finset (List V)) : Prop :=
  R'.card = R.card ∧ starts R' = starts R ∧ ends R' = ends R

/-- Lines 4119-4120: "We say that such a linkage `𝓡'` is obtained by rerouting `𝓡` against `G`."
Here "such a linkage" is the linkage of `lem:reroute-exists`: "a `G`-minimal linkage `𝓡'` in
`D(𝓡 ∪ G)` with the same order and terminal sets as `𝓡`".

Formalization: `IsRerouting 𝓡 G 𝓡'` says that `𝓡'` is a linkage of the digraph `D(𝓡 ∪ G)` (reading
of "in `D(𝓡 ∪ G)`": every path of `𝓡'` is a path of this digraph), `𝓡'` has the same order and
terminal sets as `𝓡` (`SameOrderTerminals`), and `𝓡'` is `G`-minimal. Rerouting is a relation, not a
function: any such `𝓡'` is "obtained by rerouting". The additional `G₀`-minimality of the second part
of `lem:reroute-exists` is stated separately where it is used. -/
def IsRerouting (R : Finset (List V)) (G : Digraph V) (R' : Finset (List V)) : Prop :=
  IsLinkage (linkUnion R G) R' ∧ SameOrderTerminals R R' ∧ IsMinimalWrt G R'

/-- Line 4120: "Rerouting against a linkage or a family `𝓠` of paths means rerouting against
`D(𝓠)`." Formalization: `IsRerouting 𝓡 (linkGraph 𝓠) 𝓡'`, for a finite family `𝓠` of lists. -/
def IsReroutingFamily (R Q R' : Finset (List V)) : Prop := IsRerouting R (linkGraph Q) R'

/-! ### The residual digraph (`def:residual`) -/

/-- `def:residual` (line 4131): "For `v ∈ V(Γ)`, let `v^- = (v,-)` and `v^+ = (v,+)`. These are the two
auxiliary copies of `v`, and we call `v^-` the negative copy and `v^+` the positive copy of `v`."
Formalization: `-` is `false`, so `v^- = (v, false)`. -/
abbrev auxNeg (v : V) : V × Bool := (v, false)

/-- `def:residual` (line 4131): the positive copy `v^+ = (v,+)`, formalized as `(v, true)`. -/
abbrev auxPos (v : V) : V × Bool := (v, true)

/-- `def:residual`, (N1): "`(v^+,v^-)` for every `v ∈ V(𝓡)` (backward through a vertex of a row)". -/
def resN1 (R : Finset (List V)) : Finset ((V × Bool) × (V × Bool)) :=
  (linkVerts R).image (fun v => (auxPos v, auxNeg v))

/-- `def:residual`, (N2): "`(v^-,u^+)` for every arc `(u,v) ∈ E(𝓡)` (backward along an arc of a
row)". -/
def resN2 (R : Finset (List V)) : Finset ((V × Bool) × (V × Bool)) :=
  (linkGraph R).arcs.image (fun e => (auxNeg e.2, auxPos e.1))

/-- `def:residual`, (N3): "`(v^-,v^+)` for every `v ∈ V(Γ) ∖ V(𝓡)` (forward through every other
vertex)", where `Γ = D(𝓡 ∪ G)`. -/
def resN3 (R : Finset (List V)) (G : Digraph V) : Finset ((V × Bool) × (V × Bool)) :=
  ((linkUnion R G).verts \ linkVerts R).image (fun v => (auxNeg v, auxPos v))

/-- `def:residual`, (N4): "`(u^+,v^-)` for every arc `(u,v) ∈ E(G)` (forward along an arc of `G`)". -/
def resN4 (G : Digraph V) : Finset ((V × Bool) × (V × Bool)) :=
  G.arcs.image (fun e => (auxPos e.1, auxNeg e.2))

/-- `def:residual` (lines 4128-4138): "Let `G` be a subgraph of `D`, let `𝓡` be a linkage, and let
`Γ = D(𝓡 ∪ G)`. We call the paths of `𝓡` rows. … The residual digraph `𝓝` of `𝓡` and `G` is the
digraph with vertex set `V(𝓝) = V(Γ) × {-,+}` whose arcs are exactly the following: (N1) `(v^+,v^-)`
for every `v ∈ V(𝓡)` (…); (N2) `(v^-,u^+)` for every arc `(u,v) ∈ E(𝓡)` (…); (N3) `(v^-,v^+)` for
every `v ∈ V(Γ) ∖ V(𝓡)` (…); (N4) `(u^+,v^-)` for every arc `(u,v) ∈ E(G)` (…)." (The omitted
parentheticals are quoted in the docstrings of `resN1`, …, `resN4`.)

Formalization: a digraph on `V × Bool` with vertex set `V(Γ) × {false, true}` and arc set the union of
the four sets `resN1`, ..., `resN4`. Readings: both copies of every vertex of `Γ` are vertices of
`𝓝`, also for vertices of `G` outside the rows; an arc `(u,v) ∈ E(𝓡) ∩ E(G)` contributes both
`(v^-,u^+)` (N2) and `(u^+,v^-)` (N4), two opposite arcs, which the paper's digraphs allow. The
definition does not use `D`; the setting (`G ⊆ D`, `𝓡` a linkage of `D`) is a hypothesis of the
statements. Looplessness (line 4147, "In particular, `𝓝` has no loops") is needed to build the
structure; the claim itself is `sec_time_cuts.no_loops` of `Paper.Statements`. -/
def residual (R : Finset (List V)) (G : Digraph V) : Digraph (V × Bool) where
  verts := (linkUnion R G).verts ×ˢ Finset.univ
  arcs := resN1 R ∪ resN2 R ∪ resN3 R G ∪ resN4 G
  arcs_sub := by
    intro a ha
    have hR : ∀ v ∈ linkVerts R, ∀ b : Bool, (v, b) ∈ (linkUnion R G).verts ×ˢ Finset.univ :=
      fun v hv b => Finset.mem_product.2
        ⟨(Finset.subset_union_left : linkVerts R ⊆ (linkUnion R G).verts) hv, Finset.mem_univ _⟩
    have hΓ : ∀ v ∈ (linkUnion R G).verts, ∀ b : Bool,
        (v, b) ∈ (linkUnion R G).verts ×ˢ Finset.univ :=
      fun v hv b => Finset.mem_product.2 ⟨hv, Finset.mem_univ _⟩
    simp only [Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image] at ha
    rcases ha with ((⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩) | ⟨v, hv, rfl⟩) | ⟨e, he, rfl⟩
    · exact ⟨hR v hv _, hR v hv _⟩
    · have h := (linkGraph R).arcs_sub e he
      exact ⟨hR _ h.2 _, hR _ h.1 _⟩
    · have hv' := (Finset.mem_sdiff.1 hv).1
      exact ⟨hΓ v hv' _, hΓ v hv' _⟩
    · have h := G.arcs_sub e he
      exact ⟨hΓ _ (Finset.mem_union_right _ h.1) _, hΓ _ (Finset.mem_union_right _ h.2) _⟩
  loopless := by
    intro a ha
    simp only [Finset.mem_union, resN1, resN2, resN3, resN4, Finset.mem_image] at ha
    rcases ha with ((⟨v, _, rfl⟩ | ⟨e, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨e, _, rfl⟩ <;> simp

/-- `def:residual` (lines 4139-4143): "For a row `R` with vertices `v₁, …, v_p` in this order along
`R`, the auxiliary sequence of `R` is `seq(R) = (v₁^-, v₁^+, v₂^-, v₂^+, …, v_p^-, v_p^+)`."
Formalization: the list obtained from the list `R` by replacing each vertex `v` by `v^-, v^+`; its
length is `2p`. -/
def auxSeq (Q : List V) : List (V × Bool) := Q.flatMap (fun v => [auxNeg v, auxPos v])

/-- Line 4149: "We say that an entry of `seq(R)` comes before another one if its position in
`seq(R)` is smaller." Formalization: `a` occurs in `seq(R)` at a position smaller than a position of
`b`. (By line 4148 the entries of `seq(R)` are pairwise distinct for a row, so positions are well
defined; the formalization does not need this.) -/
def ComesBefore (Q : List V) (a b : V × Bool) : Prop :=
  ∃ i j : ℕ, i < j ∧ (auxSeq Q)[i]? = some a ∧ (auxSeq Q)[j]? = some b

/-! ### Closed sets, cuts, `Bef`, `X`, simple rows (`def:cuts`) -/

/-- `def:cuts` (line 4200): "An arc of `𝓝` leaves `Ω` if its tail lies in `Ω` and its head does
not." Formalization: for an ordered pair `a = (tail, head)`. -/
def Leaves (Ω : Finset (V × Bool)) (a : (V × Bool) × (V × Bool)) : Prop := a.1 ∈ Ω ∧ a.2 ∉ Ω

/-- `def:cuts` (lines 4199-4201): "In the setting of `def:residual`, let `Ω ⊆ V(𝓝)`. ... The set `Ω`
is closed if no arc of type (N4) leaves `Ω`, that is, if `v^- ∈ Ω` for every arc `(u,v) ∈ E(G)` with
`u^+ ∈ Ω`."

Formalization: the first formulation ("no arc of type (N4) leaves `Ω`", with the (N4) arcs `resN4 G`),
together with the standing condition `Ω ⊆ V(𝓝)` of the definition. The equivalence with the second
formulation ("that is, ...") is the claim `def_cuts.closed_iff` of `Paper.Statements`. -/
def IsClosedSet (R : Finset (List V)) (G : Digraph V) (Ω : Finset (V × Bool)) : Prop :=
  Ω ⊆ (residual R G).verts ∧ ∀ a ∈ resN4 G, ¬ Leaves Ω a

/-- `def:cuts` (line 4202): "It is a cut if no arc of `𝓝` leaves `Ω`." Formalization: together with
the standing condition `Ω ⊆ V(𝓝)` of `def:cuts` ("let `Ω ⊆ V(𝓝)`"). -/
def IsCut (R : Finset (List V)) (G : Digraph V) (Ω : Finset (V × Bool)) : Prop :=
  Ω ⊆ (residual R G).verts ∧ ∀ a ∈ (residual R G).arcs, ¬ Leaves Ω a

/-- `def:cuts` (lines 4203-4206): "We associate with `Ω` the following two sets of vertices of `Γ`:
`Bef(Ω) = {v ∈ V(Γ) | v^+ ∈ Ω}`". Here `Γ = D(𝓡 ∪ G)`. -/
def befSet (R : Finset (List V)) (G : Digraph V) (Ω : Finset (V × Bool)) : Finset V :=
  (linkUnion R G).verts.filter (fun v => auxPos v ∈ Ω)

/-- `def:cuts` (lines 4203-4206): "`X(Ω) = {v ∈ V(Γ) | v^- ∈ Ω, v^+ ∉ Ω}`". -/
def xSet (R : Finset (List V)) (G : Digraph V) (Ω : Finset (V × Bool)) : Finset V :=
  (linkUnion R G).verts.filter (fun v => auxNeg v ∈ Ω ∧ auxPos v ∉ Ω)

/-- `def:cuts` (line 4208): "A row `R` is simple at `Ω` if the entries of `seq(R)` that lie in `Ω`
form an initial segment of `seq(R)`, which may be empty or the whole sequence."

Formalization: there is `L` with `0 ≤ L ≤ |seq(R)|` such that the positions `i` of `seq(R)` whose
entry lies in `Ω` are exactly the positions `i < L` (the initial segment of length `L`; `L = 0` is the
empty segment and `L = |seq(R)|` the whole sequence). That `R` is a row is a hypothesis of the
statements that use the notion. -/
def IsSimpleAt (Q : List V) (Ω : Finset (V × Bool)) : Prop :=
  ∃ L ≤ (auxSeq Q).length, ∀ (i : ℕ) (h : i < (auxSeq Q).length), (auxSeq Q)[i] ∈ Ω ↔ i < L

/-! ### The chain of cuts (`lem:chain-of-cuts`) -/

/-- `lem:chain-of-cuts` (lines 4346-4347): "cuts `∅ = Ω₀ ⊆ Ω₁ ⊆ ⋯ ⊆ Ω_M = V(𝓝)` of `𝓝`" for an integer
`M ≥ 0`. Formalization: `Ω : ℕ → Finset (V × Bool)` (only `Ω 0, …, Ω M` matter), `Ω 0 = ∅`,
`Ω M = V(𝓝)`, `Ω i ⊆ Ω (i+1)` for `i < M`, and every `Ω i` with `i ≤ M` is a cut (`IsCut`). The
inclusions need not be strict. (Used again in Section 12, line 7133: "We fix cuts
`∅ = Ω₀ ⊆ Ω₁ ⊆ ⋯ ⊆ Ω_M = V(𝓝)` as in `lem:chain-of-cuts`".) -/
def IsCutChain (R : Finset (List V)) (G : Digraph V) (M : ℕ) (Ω : ℕ → Finset (V × Bool)) : Prop :=
  Ω 0 = ∅ ∧ Ω M = (residual R G).verts ∧ (∀ i < M, Ω i ⊆ Ω (i + 1)) ∧ ∀ i ≤ M, IsCut R G (Ω i)

/-- `lem:chain-of-cuts` (lines 4347-4348): "for every arc `(u,v) ∈ E(𝓡) ∖ E(G)`, there is an index
`i ∈ [M]` with `u^+ ∈ Ω_i` and `v^- ∉ Ω_i`." Formalization: `[M] = [1, M] = Finset.Icc 1 M` (empty
for `M = 0`, by the convention `[i,j] = ∅` for `j < i` of Section 3.1). -/
def SeparatesRowArcs (R : Finset (List V)) (G : Digraph V) (M : ℕ) (Ω : ℕ → Finset (V × Bool)) :
    Prop :=
  ∀ e ∈ (linkGraph R).arcs, e ∉ G.arcs →
    ∃ i ∈ Finset.Icc 1 M, auxPos e.1 ∈ Ω i ∧ auxNeg e.2 ∉ Ω i

open scoped Classical in
/-- Proof of `lem:chain-of-cuts` (line 4360): "Let `Z` be the set of vertices that are reachable from
`st(𝓡) ∖ S` in `Γ - e - S`." Formalization: the vertices `p` of `(Γ - e) - S` such that some vertex
`s ∈ st(𝓡) ∖ S` has a path from `s` to `p` in `(Γ - e) - S` (Section 3.1: "reachable from a vertex set
`U` if it is reachable from a vertex of `U`"; every vertex of `U` in the digraph is reachable from
itself). -/
noncomputable def lem_chain_of_cuts.Z (R : Finset (List V)) (G : Digraph V) (e : V × V)
    (S : Finset V) : Finset V :=
  (((linkUnion R G).deleteArc e).deleteVerts S).verts.filter
    (fun p => ∃ s ∈ starts R \ S, Reachable (((linkUnion R G).deleteArc e).deleteVerts S) s p)

/-- Proof of `lem:chain-of-cuts` (line 4371): "Let `Ω = {p^-, p^+ | p ∈ Z} ∪ {p^- | p ∈ S}`." -/
def lem_chain_of_cuts.Omega (Z S : Finset V) : Finset (V × Bool) :=
  Z.image auxNeg ∪ Z.image auxPos ∪ S.image auxNeg

/-- Proof of `lem:chain-of-cuts` (line 4359): "For a row `R ≠ R_e`, we let `x_R` be the vertex of `S`
on `R`, and we let `x_{R_e} = v`." Formalization as a relation: `IsXR R_e v S Q x` says that `x` is
`x_Q` for the row `Q`, that is, either `Q ≠ R_e` and `x` is a vertex of `S` on `Q`, or `Q = R_e` and
`x = v`. (By step 1c of the proof, `S` has exactly one vertex on each row other than `R_e`, so the
relation is functional on the rows; the statements that use it supply this.) -/
def lem_chain_of_cuts.IsXR (Re : List V) (v : V) (S : Finset V) (Q : List V) (x : V) : Prop :=
  (Q ≠ Re ∧ x ∈ S ∧ x ∈ Q) ∨ (Q = Re ∧ x = v)

/-- Proof of `lem:chain-of-cuts` (line 4385): "we order the strong components `K₁, …, K_M` of `𝓝` so
that every arc between distinct components goes from a higher index to a lower one".

Formalization: `IsComponentOrder N M K` says that `K 1, …, K M` are the vertex sets of the strong
components of `N` (each `K i` with `i ∈ [1, M]` is one, they are pairwise distinct, and every strong
component is one of them), and every arc of `N` from `K i` to `K j` with `i ≠ j` has `j < i`. -/
def lem_chain_of_cuts.IsComponentOrder {W : Type} [DecidableEq W] (N : Digraph W) (M : ℕ)
    (K : ℕ → Finset W) : Prop :=
  (∀ i ∈ Finset.Icc 1 M, IsStrongComponent N (K i)) ∧
  (∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 M, K i = K j → i = j) ∧
  (∀ X, IsStrongComponent N X → ∃ i ∈ Finset.Icc 1 M, K i = X) ∧
  (∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 M, i ≠ j →
    ∀ a ∈ K i, ∀ b ∈ K j, (a, b) ∈ N.arcs → j < i)

/-- Proof of `lem:chain-of-cuts` (line 4386): "we let `Ω_i = K₁ ∪ ⋯ ∪ K_i`". Formalization: the union
of `K j` over `j ∈ [1, i]`; for `i = 0` this is the empty set. -/
def lem_chain_of_cuts.unionUpTo {W : Type} [DecidableEq W] (K : ℕ → Finset W) (i : ℕ) : Finset W :=
  (Finset.Icc 1 i).biUnion K

/-! ### The flow interpretation (lines 4152-4156) -/

/-- Line 4153: "Let `Γ'` be the network obtained from `Γ` by splitting every vertex `v` into an arc
`(v^-,v^+)` ... and by replacing every arc `(u,v)` of `Γ` by the arc `(u^+,v^-)`". The arc set of
`Γ'`, on the vertex set `V(Γ) × {-,+}`. -/
def splitArcs (Γ : Digraph V) : Finset ((V × Bool) × (V × Bool)) :=
  Γ.verts.image (fun v => (auxNeg v, auxPos v)) ∪ Γ.arcs.image (fun e => (auxPos e.1, auxNeg e.2))

/-- Line 4153: the capacities of `Γ'`: "an arc `(v^-,v^+)` of capacity one", and "the arc `(u^+,v^-)`,
of capacity two if `(u,v) ∈ E(G)` and of capacity one otherwise." Formalization: on the arcs of `Γ'`,
the vertex arcs are those whose two ends are copies of the same vertex (an arc `(u^+,v^-)` has
`u ≠ v`, since `Γ` has no loops). The value outside `splitArcs Γ` is not used. -/
def splitCap (G : Digraph V) (a : (V × Bool) × (V × Bool)) : ℕ :=
  if a.1.1 = a.2.1 then 1 else if (a.1.1, a.2.1) ∈ G.arcs then 2 else 1

/-- Line 4154: "Consider the flow in `Γ'` that sends one unit along each row, from the negative copy of
its start to the positive copy of its end." Reading: the row `v₁, …, v_p` becomes the path
`v₁^-, v₁^+, v₂^-, …, v_p^-, v_p^+` of `Γ'`; the flow is `1` on its arcs, that is, on `(v^-,v^+)` for
`v ∈ V(𝓡)` and on `(u^+,v^-)` for `(u,v) ∈ E(𝓡)`, and `0` on every other pair. -/
def rowFlow (R : Finset (List V)) (a : (V × Bool) × (V × Bool)) : ℕ :=
  if a ∈ (linkVerts R).image (fun v => (auxNeg v, auxPos v)) ∪
      (linkGraph R).arcs.image (fun e => (auxPos e.1, auxNeg e.2)) then 1 else 0

/-- [BangJensenG02, Section 3.1.2], cited at line 4155 for residual networks (copy consulted:
manuscript of the 2nd edition, same section number):
"For a given flow `x` in a network `N = (V, A, l, u, c)`, define the residual capacity `r_ij` from `i` to
`j` as follows: `r_ij = (u_ij − x_ij) + (x_ji − l_ji)`. (3.7) The residual network `N(x)` with respect to
`x` is defined as `N(x) = (V, A(x), l̃ ≡ 0, r, c)`, where `A(x) = {ij : r_ij > 0}`."

Formalization, with all lower bounds `l ≡ 0` (the network `Γ'` has none) and no costs: for the arc
set `A`, the capacity `cap` and the flow `f`, the residual capacity of a pair `a = (i,j)` is
`(cap a - f a) + f (j,i)`, in `ℤ`, where the terms of a pair that is not an arc of `A` are `0`
(capacity and flow vanish outside `A`). The residual arc set is the set of pairs with positive
residual capacity; only pairs in `A` or reversed pairs of `A` can qualify. -/
def residualArcsOf {W : Type} [DecidableEq W] (A : Finset (W × W)) (cap f : W × W → ℕ) :
    Finset (W × W) :=
  (A ∪ A.image Prod.swap).filter (fun a =>
    0 < (if a ∈ A then (cap a : ℤ) - f a else 0) + (if a.swap ∈ A then (f a.swap : ℤ) else 0))

/-! ### A digraph given by its arcs, for the figures -/

/-- The digraph whose arcs are the given pairs (loops removed) and whose vertices are their ends. Used
to write down the explicit digraphs of the figures (for instance "a subgraph `G` consisting of the
arcs `(u,z)` and `(x,v)`", `fig:residual-cycle`). -/
def digraphOfArcs (A : Finset (V × V)) : Digraph V where
  verts := A.image Prod.fst ∪ A.image Prod.snd
  arcs := A.filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    have he' := (Finset.mem_filter.1 he).1
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he'),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he')⟩
  loopless := fun e he => (Finset.mem_filter.1 he).2

/-! ### `fig:minimal` (lines 4073-4098) -/

/-- `fig:minimal`: the row `R = (s, u, v, t)`. Vertices are natural numbers: `s = 0`, `u = 1`,
`v = 2`, `t = 3`; the two inner vertices of the blue path `G` (drawn, unlabelled) are `g₁ = 4`,
`g₂ = 5`. -/
def fig_minimal.row : List ℕ := [0, 1, 2, 3]

/-- `fig:minimal`: "a subgraph `G` that is a `u`-`v`-path (blue) internally disjoint from `R`"; from the
drawing, `G = u, g₁, g₂, v`, as the path `[1, 4, 5, 2]` regarded as a subgraph. -/
def fig_minimal.G : Digraph ℕ := listGraph [1, 4, 5, 2]

/-- `fig:minimal`: "the new path": "it follows `R` to `u`, then `G` to `v`, then `R` to `t`", that is,
`s, u, g₁, g₂, v, t`. -/
def fig_minimal.newRow : List ℕ := [0, 1, 4, 5, 2, 3]

/-! ### `fig:residual` (lines 4158-4196) -/

/-- `fig:residual`: "A row `R = (a, b, c)`" with `a = 0`, `b = 1`, `c = 2`. -/
def fig_residual.row : List ℕ := [0, 1, 2]

/-- `fig:residual`: "an arc `(c,w)` of `G` with `w ∉ V(𝓡)`" with `w = 3`. Reading: `G` is read as the
drawn arc `(c,w)` and its two ends. The caption (line 4191) speaks of "the corresponding arcs of the
residual digraph `𝓝`" and does not exclude further arcs of `G`; for every `G` containing `(c,w)` (with
`w ∉ V(𝓡)`), the arcs of `𝓝` that correspond to `R` and `(c,w)` are the seven drawn ones, and with this
choice of `G` they are all the arcs of `𝓝`. -/
def fig_residual.G : Digraph ℕ := digraphOfArcs {(2, 3)}

/-! ### `fig:simple-row` (lines 4215-4245) -/

/-- `fig:simple-row`: "A row `R = (v₁, v₂, v₃)`" with `v₁ = 1`, `v₂ = 2`, `v₃ = 3`. -/
def fig_simple_row.row : List ℕ := [1, 2, 3]

/-! ### `fig:separator-cut` (lines 4281-4343) -/

/-- `fig:separator-cut`: the row `R₁ = (s₁, y₁, u, v, y₂, t₁)`, with `s₁ = 0`, `y₁ = 1`, `u = 2`,
`v = 3`, `y₂ = 4`, `t₁ = 5`. -/
def fig_separator_cut.R1 : List ℕ := [0, 1, 2, 3, 4, 5]

/-- `fig:separator-cut`: the row `R₂ = (s₂, c, x_{R₂}, d, t₂)`, with `s₂ = 6`, `c = 7`, `x_{R₂} = 8`,
`d = 9`, `t₂ = 10`. -/
def fig_separator_cut.R2 : List ℕ := [6, 7, 8, 9, 10]

/-- `fig:separator-cut`: the row `R₃ = (s₃, g, x_{R₃}, h, t₃)`, with `s₃ = 11`, `g = 12`,
`x_{R₃} = 13`, `h = 14`, `t₃ = 15`. -/
def fig_separator_cut.R3 : List ℕ := [11, 12, 13, 14, 15]

/-- `fig:separator-cut`: the linkage `𝓡 = {R₁, R₂, R₃}`. -/
def fig_separator_cut.linkage : Finset (List ℕ) :=
  {fig_separator_cut.R1, fig_separator_cut.R2, fig_separator_cut.R3}

/-- `fig:separator-cut`: "a subgraph `G` with four arcs (blue)". From the drawing, the arcs are
`(y₁, x_{R₂}) = (1, 8)`, `(c, x_{R₃}) = (7, 13)`, `(h, g) = (14, 12)` and `(d, y₂) = (9, 4)`; reading:
the vertices of `G` are the ends of these arcs (all of them are row vertices, so `Γ` does not depend
on this choice). -/
def fig_separator_cut.G : Digraph ℕ := digraphOfArcs {(1, 8), (7, 13), (14, 12), (9, 4)}

/-- `fig:separator-cut`: the arc `e = (u, v) = (2, 3)` of `R_e = R₁`. -/
def fig_separator_cut.e : ℕ × ℕ := (2, 3)

/-- `fig:separator-cut`: "the set `S = {x_{R₂}, x_{R₃}}` (orange squares)" `= {8, 13}`. -/
def fig_separator_cut.S : Finset ℕ := {8, 13}

/-- `fig:separator-cut`: the shaded set `Z`, read from the drawing: `{s₁, y₁, u, s₂, c, s₃, g}`
`= {0, 1, 2, 6, 7, 11, 12}`. -/
def fig_separator_cut.Zdrawn : Finset ℕ := {0, 1, 2, 6, 7, 11, 12}

/-! ### `fig:residual-cycle` (lines 4396-4474) -/

/-- `fig:residual-cycle`: the row `R₁ = (s₁, u, v, t₁)`, with `s₁ = 0`, `u = 1`, `v = 2`, `t₁ = 3`. -/
def fig_residual_cycle.R1 : List ℕ := [0, 1, 2, 3]

/-- `fig:residual-cycle`: the row `R₂ = (s₂, x, y, z, t₂)`, with `s₂ = 4`, `x = 5`, `y = 6`, `z = 7`,
`t₂ = 8`. -/
def fig_residual_cycle.R2 : List ℕ := [4, 5, 6, 7, 8]

/-- `fig:residual-cycle`: the linkage `𝓡 = {R₁, R₂}`. -/
def fig_residual_cycle.linkage : Finset (List ℕ) := {fig_residual_cycle.R1, fig_residual_cycle.R2}

/-- `fig:residual-cycle`: "a subgraph `G` consisting of the arcs `(u,z)` and `(x,v)` (blue)", that is,
`(1, 7)` and `(5, 2)`; its vertices are the ends of these arcs. -/
def fig_residual_cycle.G : Digraph ℕ := digraphOfArcs {(1, 7), (5, 2)}

/-- `fig:residual-cycle`: "The result is the linkage `{(s₁,u,z,t₂), (s₂,x,v,t₁)}`", that is,
`{[0, 1, 7, 8], [4, 5, 2, 3]}`. -/
def fig_residual_cycle.rerouted : Finset (List ℕ) := {[0, 1, 7, 8], [4, 5, 2, 3]}

end Paper.Defs
