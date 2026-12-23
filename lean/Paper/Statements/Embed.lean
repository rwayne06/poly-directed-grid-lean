import Paper.Defs.Embed
import Paper.Defs.Density
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Statements of Section 10 (`sec:embed`, An embedding criterion, main.tex lines 6204-6299)
-/

namespace Paper.Statements

open Paper.Defs

/-! ### `lem:subcubic` -/

/-- `lem:subcubic` (main.tex lines 6224-6230), "A subcubic target": "Let `H` be a digraph, and for
`v ∈ V(H)`, let `d_v` be the total degree of `v`, that is, the number of arcs of `H` with end `v`. Let
`H₃` be the digraph obtained from `H` as follows. For every vertex `v` of `H`, we take a cycle `Z_v` of
length `s_v = max(3, d_v)` on new vertices, so that the cycles `Z_v` are pairwise disjoint, and we
assign distinct vertices of `Z_v` to the arcs of `H` with end `v`, in any way. Finally, for every arc
`uv` of `H`, we add an arc `R_{uv}`, which we call an added arc, from the vertex of `Z_u` assigned to
`uv` to the vertex of `Z_v` assigned to `uv`. Then, for every choice of the assignment, `H₃` is a
digraph with at most `3k_H` vertices and at most `3k_H` arcs, distinct added arcs have no common end,
and every vertex of `H₃` has total degree at most `3`."

Formalization: `H₃ = H3 H α` for an arbitrary assignment `α` (see `SubcubicAssignment` for the
reading "every choice"). "`H₃` is a digraph": its arcs are not loops (built into `H3`, whose
definition proves it) and there are no parallel arcs, that is, the constructed arcs are pairwise
distinct: the cycle arcs are pairwise distinct (the map `(v,i) ↦ (v,i) → (v,(i+1) mod s_v)` is
injective on `V(H₃)`), distinct arcs of `H` give distinct added arcs, and no added arc is a cycle arc.
"Distinct added arcs have no common end": for distinct arcs `e ≠ e'` of `H`, the end sets of the added
arcs `R_e` and `R_{e'}` are disjoint. The total degree in `H₃` is `totalDeg`. -/
def lem_subcubic : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H),
    (Set.InjOn (fun p : W × ℕ => subcubicCycleArc H p.1 p.2) (subcubicVerts H) ∧
      Set.InjOn (addedArc α) H.arcs ∧
      Disjoint (subcubicCycleArcs H) (H.arcs.image (addedArc α))) ∧
    (H3 H α).verts.card ≤ 3 * kH H ∧
    (H3 H α).arcs.card ≤ 3 * kH H ∧
    (∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, e ≠ e' →
      Disjoint ({(addedArc α e).1, (addedArc α e).2} : Finset (W × ℕ))
        {(addedArc α e').1, (addedArc α e').2}) ∧
    ∀ v ∈ (H3 H α).verts, totalDeg (H3 H α) v ≤ 3

/-- `lem:subcubic` (main.tex line 6227), well-definedness of the construction: "we take a cycle `Z_v`
of length `s_v = max(3, d_v)` ... and we assign distinct vertices of `Z_v` to the arcs of `H` with end
`v`, in any way." The construction presupposes that such an assignment exists, which holds because
`Z_v` has `s_v ≥ d_v` vertices.

Formalization: for every digraph `H` there is an assignment (`SubcubicAssignment H`: for every vertex
`v`, distinct indices `< s_v` for the distinct arcs of `H` with end `v`), so that `H₃ = H3 H α` is
defined for some `α`. Used where the paper takes "a digraph obtained from `H` as in `lem:subcubic`"
(proof of `thm:core`, line 6391). -/
def lem_subcubic.assignment_exists : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), Nonempty (SubcubicAssignment H)

/-- `lem:subcubic`, first sentence of the proof (main.tex line 6233): "The added arcs join distinct
cycles and have pairwise disjoint ends, so they create no loops and no parallel arcs."

Formalization: for every assignment, (i) every added arc joins distinct cycles (its tail lies in
`Z_u` and its head in `Z_v` with `u ≠ v`: the first coordinates differ); (ii) distinct added arcs
have disjoint end sets; (iii) no parallel arcs, in the form of `lem_subcubic` (cycle arcs pairwise
distinct, added arcs pairwise distinct, no added arc is a cycle arc). "No loops" is built into the
definition `H3` (it is proved there, as a value of `Digraph` must be loopless). -/
def lem_subcubic.no_loops_parallel : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H),
    (∀ e ∈ H.arcs, (addedArc α e).1.1 ≠ (addedArc α e).2.1) ∧
    (∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, e ≠ e' →
      Disjoint ({(addedArc α e).1, (addedArc α e).2} : Finset (W × ℕ))
        {(addedArc α e').1, (addedArc α e').2}) ∧
    (Set.InjOn (fun p : W × ℕ => subcubicCycleArc H p.1 p.2) (subcubicVerts H) ∧
      Set.InjOn (addedArc α) H.arcs ∧
      Disjoint (subcubicCycleArcs H) (H.arcs.image (addedArc α)))

/-- `lem:subcubic`, second sentence of the proof (main.tex line 6234): "Every vertex has one incoming
and one outgoing arc on its cycle, and it is an end of at most one added arc, so its total degree is
at most `3`." -/
def lem_subcubic.degree : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H),
    ∀ v ∈ (H3 H α).verts, totalDeg (H3 H α) v ≤ 3

/-- `lem:subcubic`, end of the proof (main.tex line 6235): "Finally, since `s_v ≤ 3 + d_v` ...". For every
vertex `v` of `H`, the length `s_v = max(3, d_v)` of the cycle `Z_v` (`subcubicLen`) is at most `3 + d_v`
(`d_v = totalDeg H v`). -/
def lem_subcubic.step_sv : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), ∀ v ∈ H.verts, subcubicLen H v ≤ 3 + totalDeg H v

/-- `lem:subcubic`, end of the proof (main.tex line 6235): "... and `∑_v d_v = 2|E(H)|`". The sum over
the vertices `v` of `H` of the total degrees `d_v = totalDeg H v` (the number of arcs with end `v`)
equals twice the number of arcs (each arc has two distinct ends, both vertices of `H`). -/
def lem_subcubic.step_handshake : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), ∑ v ∈ H.verts, totalDeg H v = 2 * H.arcs.card

/-- `lem:subcubic`, end of the proof (main.tex lines 6235-6240): "Finally, since `s_v ≤ 3 + d_v` and
`∑_v d_v = 2|E(H)|`, we have `|V(H₃)| ≤ 3|V(H)| + 2|E(H)| ≤ 3k_H`, `|E(H₃)| = |V(H₃)| + |E(H)| ≤ 3k_H`,
as required."

Formalization: the two displayed chains, with `k_H = kH H`. The equality `|E(H₃)| = |V(H₃)| + |E(H)|`
counts the arcs of `H3 H α` as a set; it uses that the constructed arcs are pairwise distinct
(`lem_subcubic.no_loops_parallel`). The two facts after "since" are the steps `lem_subcubic.step_sv`
and `lem_subcubic.step_handshake`. -/
def lem_subcubic.counts : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H),
    (H3 H α).verts.card ≤ 3 * H.verts.card + 2 * H.arcs.card ∧
    3 * H.verts.card + 2 * H.arcs.card ≤ 3 * kH H ∧
    (H3 H α).arcs.card = (H3 H α).verts.card + H.arcs.card ∧
    (H3 H α).verts.card + H.arcs.card ≤ 3 * kH H

/-! ### `prop:indep-transversal` and the remark after it -/

/-- `prop:indep-transversal` (main.tex lines 6245-6249), cited from [RW12, Lemma 4.2]: "Let `Γ` be a
finite simple graph, let `V_1, …, V_r` be the color classes of a proper coloring of `Γ` with `r`
colors, and let `t > 0`. For `i ∈ [r]`, let `m_i` be the number of edges of `Γ` with an end in `V_i`.
If `|V_i| ≥ 2et` and `m_i ≤ t|V_i|` for every `i ∈ [r]`, then `Γ` has an independent set
`{x_1, …, x_r}` with `x_i ∈ V_i` for every `i ∈ [r]`." (Line 6243: "in which `e` denotes Euler's
number.")

Formalization: `Γ` is a `SimpleGraph` on a finite type with decidable adjacency; a proper colouring
with `r` colours is `c : Γ.Coloring (Fin r)` (the colours `[r]` relabelled as `Fin r`), with colour
classes `V_i = c⁻¹(i)`; `e = Real.exp 1`; `t` is a positive real. `m_i` counts the edges `e` of `Γ`
with at least one end in `V_i`. The independent set is a family `x : Fin r → U` with `c (x i) = i`
whose range is independent. The source's form is `Paper.Cited.RW12_lem_4_2`. -/
def prop_indep_transversal : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (Γ : SimpleGraph U) [DecidableRel Γ.Adj] (r : ℕ)
    (c : Γ.Coloring (Fin r)) (t : ℝ), 0 < t →
    (∀ i : Fin r, 2 * Real.exp 1 * t ≤ ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) →
    (∀ i : Fin r, ((Γ.edgeFinset.filter (fun e => ∃ x ∈ e, c x = i)).card : ℝ) ≤
      t * ((Finset.univ.filter (fun x => c x = i)).card : ℝ)) →
    ∃ x : Fin r → U, (∀ i, c (x i) = i) ∧ Γ.IsIndepSet (Set.range x)

/-- Remark after `prop:indep-transversal` (main.tex lines 6251-6252): "We remark that all graphs in
[RW12] are finite and simple, and that an `r`-coloring there is a proper coloring with `r` colors, as
in [Diestel17, Chapter 5]. Since the color classes are independent, no edge has both ends in `V_i`, so
the edges with one endpoint in `V_i`, as counted in [RW12, Lemma 4.2], are exactly the edges with an
end in `V_i`."

Formalization: the mathematical content of the last sentence: for a proper colouring `c` of a finite
simple graph and a colour `i`, the edges exactly one of whose endpoints lies in `V_i` (the source's
count, as formalized in `Paper.Cited.RW12_lem_4_2`) are exactly the edges with an end in `V_i`. The
first sentence (the conventions of [RW12]) is a statement about the literature; it is reflected in the
formalization of `Paper.Cited.RW12_lem_4_2` (finite simple graphs, `r`-colourings as proper
colourings). -/
def sec_embed.rw12_conventions : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] (Γ : SimpleGraph U) [DecidableRel Γ.Adj] (r : ℕ)
    (c : Γ.Coloring (Fin r)) (i : Fin r),
    Γ.edgeFinset.filter (fun e => (Finset.univ.filter (fun x => x ∈ e ∧ c x = i)).card = 1) =
      Γ.edgeFinset.filter (fun e => ∃ x ∈ e, c x = i)

/-! ### `cor:weight` (Embedding criterion) and the steps of its proof -/

/-- `cor:weight` (main.tex lines 6254-6259), "Embedding criterion": "Let `H` be a digraph with at least
one vertex, let `H₃` be a digraph obtained from `H` as in `lem:subcubic`, and let `n, d ≥ 1` be integers.
Let `D` be a digraph that contains a node system (see `def:node-system`) on `n` nodes, and let
`p ↦ x_p` be an injection from `V(H₃)` to `[n]`. For every arc `a = pq` of `H₃`, let `𝓡_a` be a set of
`d` paths from `Dep_{x_p}` to `Arr_{x_q}` that avoid `D_h` for `h ∉ {x_p, x_q}`. If, for any two
non-incident arcs `a` and `b` of `H₃`, at most `d²/(128k_H)` pairs in `𝓡_a × 𝓡_b` meet, then `D`
contains an `H`-expansion."

Formalization: `H₃ = H3 H α` for an arbitrary assignment `α`; the node system is `N` with
`IsNodeSystem D N` on the nodes `Fin n` (the paper's `[n]`); the injection is `x`, injective on
`V(H₃)`; the routes satisfy `IsEmbedRoutes` (readings there: exactly `d` paths, "avoid" = no common
vertex). "Non-incident" is `NonIncident` (no common end). "At most `d²/(128k_H)` pairs in `𝓡_a × 𝓡_b`
meet": the number of ordered pairs `(R, R') ∈ 𝓡_a × 𝓡_b` with a common vertex (`meetPairs`) is at most
the real number `d²/(128 k_H)` (`k_H ≥ 1` as `H` has a vertex). The conclusion is `HasExpansion H D`. -/
def cor_weight : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ (α : SubcubicAssignment H) (n d : ℕ), 1 ≤ n → 1 ≤ d →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (N : NodeSystem V n), IsNodeSystem D N →
  ∀ x : W × ℕ → Fin n, Set.InjOn x (H3 H α).verts →
  ∀ R : (W × ℕ) × (W × ℕ) → Finset (List V), IsEmbedRoutes D N (H3 H α).arcs x R d →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      ((meetPairs (R a) (R b)).card : ℝ) ≤ (d : ℝ) ^ 2 / (128 * (kH H : ℝ))) →
    HasExpansion H D

/-- Proof of `cor:weight` (main.tex lines 6262-6264): "We call the paths in the sets `𝓡_a` routes. For
every route `R` from `Dep_x` to `Arr_y`, we fix a `z_x`-`z_y`-path `R̂` in `D_x ∪ R ∪ D_y`. Such a path
exists by `obs:walk-path`, since `R` extends to a walk from `z_x` to `z_y` in this digraph by
`def:node-system`."

Formalization: for a node system `N` of `D` and nodes `i, j`, every path `R` of `D` from `Dep_i` to
`Arr_j` gives a path `Q` of the digraph `D_i ∪ R ∪ D_j` (the union of the carrier `D_i`, the path `R` as
a subgraph, and the carrier `D_j`) from the root `z_i` to the root `z_j`. -/
def cor_weight.hat_path : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (n : ℕ) (N : NodeSystem V n), IsNodeSystem D N →
  ∀ (i j : Fin n) (R : List V), IsPath D R → IsXYPath (N.dep i) (N.arr j) R →
    ∃ Q, IsPath (((N.carrier i).union (listGraph R)).union (N.carrier j)) Q ∧
      StartsAt Q (N.root i) ∧ EndsAt Q (N.root j)

open scoped Classical in
/-- Proof of `cor:weight` (main.tex lines 6266-6270): "We first choose one route for each arc of `H₃`.
Let `Γ` be the graph whose vertices are the pairs `(a,R)` with `a ∈ E(H₃)` and `R ∈ 𝓡_a`, in which
`(a,R)` and `(b,R')` are adjacent if the arcs `a` and `b` are non-incident and the routes `R` and `R'`
meet. The sets `V_a = {(a,R) | R ∈ 𝓡_a}` with `a ∈ E(H₃)` partition `V(Γ)`. Each of them has `d`
elements and is independent in `Γ`, since adjacent vertices of `Γ` belong to distinct arcs. Hence,
these sets are the color classes of a proper coloring of `Γ` with `|E(H₃)|` colors."

Formalization: for any finite arc set `E` (here `E(H₃)`) and route sets `R a` of size `d`, with
`Γ = conflictGraph E R` and `V_a = conflictClass E R a`: adjacent vertices of `Γ` have distinct arcs;
every `V_a` (`a ∈ E`) has `d` elements; and there are a proper colouring `c` of `Γ` with the colours
`Fin |E|` and a bijection `β` from `Fin |E|` onto `E` such that the colour class of `i` is `V_{β i}`
(so the sets `V_a` partition `V(Γ)` and are its colour classes). -/
def cor_weight.gamma_coloring : Prop :=
  ∀ (U V : Type) [DecidableEq U] [DecidableEq V] (E : Finset (U × U))
    (R : U × U → Finset (List V)) (d : ℕ), (∀ a ∈ E, (R a).card = d) →
    (∀ x y : conflictVerts E R, (conflictGraph E R).Adj x y → x.1.1 ≠ y.1.1) ∧
    (∀ a ∈ E, (conflictClass E R a).card = d) ∧
    ∃ (c : (conflictGraph E R).Coloring (Fin E.card)) (β : Fin E.card → U × U),
      Set.BijOn β Set.univ (E : Set (U × U)) ∧
      ∀ (x : conflictVerts E R) (i : Fin E.card), c x = i ↔ x.1.1 = β i

open scoped Classical in
/-- Proof of `cor:weight` (main.tex lines 6271-6272): "For `a ∈ E(H₃)`, each of the fewer than `3k_H`
arcs of `H₃` that are non-incident to `a` (see `lem:subcubic`) contributes, by hypothesis, at most
`d²/(128k_H)` edges with an end in `V_a`. Hence, at most `3d²/128` edges of `Γ` have an end in `V_a`, and
this number is less than `t|V_a|` for `t = d/(2e) > 0`."

Formalization: in the setting of `cor:weight` (only the hypotheses used: `H` has a vertex, `d ≥ 1`,
`|𝓡_a| = d`, and the bound on meeting pairs of non-incident arcs), for every arc `a` of `H₃`: fewer
than `3k_H` arcs of `H₃` are non-incident to `a`; the number of edges of `Γ` with an end in `V_a` is at
most `3d²/128`; `t = d/(2e)` is positive; and `3d²/128 < t|V_a|`. (`e = Real.exp 1`.) -/
def cor_weight.edge_count : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ (α : SubcubicAssignment H) (d : ℕ), 1 ≤ d →
  ∀ (V : Type) [DecidableEq V] (R : (W × ℕ) × (W × ℕ) → Finset (List V)),
    (∀ a ∈ (H3 H α).arcs, (R a).card = d) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      ((meetPairs (R a) (R b)).card : ℝ) ≤ (d : ℝ) ^ 2 / (128 * (kH H : ℝ))) →
    ∀ a ∈ (H3 H α).arcs,
      ((H3 H α).arcs.filter (fun b => NonIncident a b)).card < 3 * kH H ∧
      (((conflictGraph (H3 H α).arcs R).edgeFinset.filter (fun e => ∃ y ∈ e, y.1.1 = a)).card
        : ℝ) ≤ 3 * (d : ℝ) ^ 2 / 128 ∧
      0 < (d : ℝ) / (2 * Real.exp 1) ∧
      3 * (d : ℝ) ^ 2 / 128 <
        (d : ℝ) / (2 * Real.exp 1) * ((conflictClass (H3 H α).arcs R a).card : ℝ)

/-- Proof of `cor:weight` (main.tex lines 6273-6274): "Since also `|V_a| = d = 2et`,
`prop:indep-transversal` gives us an independent set `{(a,R_a) | a ∈ E(H₃)}` of `Γ`."

Formalization: in the setting of `cor:weight` (the hypotheses used), there is a choice `Rs a ∈ 𝓡_a` for
every arc `a` of `H₃` such that `{(a, Rs a)}` is independent in `Γ`, that is (unfolding the adjacency
of `conflictGraph`), for any two non-incident arcs `a, b` the routes `Rs a` and `Rs b` do not meet. -/
def cor_weight.transversal : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W), H.verts.Nonempty →
  ∀ (α : SubcubicAssignment H) (d : ℕ), 1 ≤ d →
  ∀ (V : Type) [DecidableEq V] (R : (W × ℕ) × (W × ℕ) → Finset (List V)),
    (∀ a ∈ (H3 H α).arcs, (R a).card = d) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      ((meetPairs (R a) (R b)).card : ℝ) ≤ (d : ℝ) ^ 2 / (128 * (kH H : ℝ))) →
    ∃ Rs : (W × ℕ) × (W × ℕ) → List V, (∀ a ∈ (H3 H α).arcs, Rs a ∈ R a) ∧
      ∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b → ¬ ∃ v ∈ Rs a, v ∈ Rs b

/-- Proof of `cor:weight`, (`eq:embed-disjoint`) (main.tex lines 6274-6282): "For each arc `a = pq` of
`H₃`, we let `Q_a = R̂_a`, which is a path from `z_{x_p}` to `z_{x_q}`. ... Now let `a` and `b` be
non-incident arcs of `H₃`. The injection assigns their four ends to distinct nodes, whose carriers are
pairwise disjoint, and each of `R_a` and `R_b` avoids the carriers of the two nodes of the other arc.
Hence, we have `Q_a ∩ Q_b ⊆ R_a ∩ R_b`, and so, since `(a,R_a)` and `(b,R_b)` are not adjacent in `Γ`,
the paths `Q_a` of any two non-incident arcs of `H₃` are disjoint."

Formalization: in the setting of `cor:weight` (node system, injection, routes), for chosen routes
`Rs a ∈ 𝓡_a` forming an independent set of `Γ` (as in `cor_weight.transversal`) and paths `Q a` of
`D_{x_p} ∪ Rs a ∪ D_{x_q}` from `z_{x_p}` to `z_{x_q}` (as given by `cor_weight.hat_path`), for any two
non-incident arcs `a, b`: `V(Q_a) ∩ V(Q_b) ⊆ V(Rs a) ∩ V(Rs b)`, and `Q_a`, `Q_b` are disjoint. -/
def cor_weight.embed_disjoint : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) (n d : ℕ)
    (V : Type) [DecidableEq V] (D : Digraph V) (N : NodeSystem V n), IsNodeSystem D N →
  ∀ x : W × ℕ → Fin n, Set.InjOn x (H3 H α).verts →
  ∀ R : (W × ℕ) × (W × ℕ) → Finset (List V), IsEmbedRoutes D N (H3 H α).arcs x R d →
  ∀ Rs Q : (W × ℕ) × (W × ℕ) → List V,
    (∀ a ∈ (H3 H α).arcs, Rs a ∈ R a) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b → ¬ ∃ v ∈ Rs a, v ∈ Rs b) →
    (∀ a ∈ (H3 H α).arcs,
      IsPath (((N.carrier (x a.1)).union (listGraph (Rs a))).union (N.carrier (x a.2))) (Q a) ∧
      StartsAt (Q a) (N.root (x a.1)) ∧ EndsAt (Q a) (N.root (x a.2))) →
    ∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      (Q a).toFinset ∩ (Q b).toFinset ⊆ (Rs a).toFinset ∩ (Rs b).toFinset ∧
      Disjoint (Q a).toFinset (Q b).toFinset

/-- Proof of `cor:weight` (main.tex lines 6284-6288): "We now build the expansion. For `v ∈ V(H)`, let
`Υ_v` be the union of the paths `Q_a` of the arcs `a` of the cycle `Z_v` of `H₃`. Since the path of an
arc `pq` runs from `z_{x_p}` to `z_{x_q}`, these paths concatenate, in the order of `Z_v`, to a closed
walk, and so `Υ_v` is non-empty and strongly connected. Since arcs of distinct cycles `Z_v` are
non-incident, the subgraphs `Υ_v` are pairwise disjoint by (`eq:embed-disjoint`). Moreover, since
distinct added arcs have no common end, the paths `Q_a` of the added arcs `a` are pairwise disjoint by
(`eq:embed-disjoint`)."

Formalization: for paths `Q a` of `D` (one for each arc `a = pq` of `H₃`) from `z_{x_p}` to `z_{x_q}`,
where `z` is any family of vertices (the roots) and `x` any map, that satisfy (`eq:embed-disjoint`),
with `Υ_v = embedUpsilon H Q v`: every `Υ_v` (`v ∈ V(H)`) is a subgraph of `D` (tacit: a union of paths
of `D`) and is strongly connected (non-emptiness is part of `IsStronglyConnected`); the `Υ_v` are
pairwise disjoint; and the paths of distinct added arcs are disjoint. -/
def cor_weight.upsilon : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) (n : ℕ)
    (V : Type) [DecidableEq V] (D : Digraph V) (z : Fin n → V) (x : W × ℕ → Fin n)
    (Q : (W × ℕ) × (W × ℕ) → List V),
    (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      Disjoint (Q a).toFinset (Q b).toFinset) →
    (∀ v ∈ H.verts, (embedUpsilon H Q v).IsSubgraph D ∧ IsStronglyConnected (embedUpsilon H Q v)) ∧
    (∀ u ∈ H.verts, ∀ v ∈ H.verts, u ≠ v → VDisjoint (embedUpsilon H Q u) (embedUpsilon H Q v)) ∧
    (∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, e ≠ e' →
      Disjoint (Q (addedArc α e)).toFinset (Q (addedArc α e')).toFinset)

/-- Proof of `cor:weight` (main.tex lines 6290-6294): "Now let `uv ∈ E(H)`, and let `a = pq` be the added
arc for `uv` (see `lem:subcubic`), where `p ∈ V(Z_u)` and `q ∈ V(Z_v)`. For every
`y ∈ V(H) ∖ {u,v}`, the arc `a` is non-incident to the arcs of `Z_y`, and so `Q_a` avoids `Υ_y` by
(`eq:embed-disjoint`). The path `Q_a` starts at `z_{x_p}`, which is also the start of the path `Q_{a'}`
of the arc `a'` of `Z_u` that leaves `p`, and so `Q_a` starts in `Υ_u`. Similarly, `Q_a` ends at
`z_{x_q}`, which is the end of the path of the arc of `Z_v` that enters `q`, and so `Q_a` ends in `Υ_v`.
Since `H` has no loops, we have `u ≠ v`, and so `Υ_u` and `Υ_v` are disjoint."

Formalization: in the setting of `cor_weight.upsilon`, for every arc `e = (u,v)` of `H` and its added
arc `a = addedArc α e`: `Q_a` has no vertex in `Υ_y` for `y ∈ V(H) ∖ {u,v}`; `Q_a` starts at a vertex
of `Υ_u` and ends at a vertex of `Υ_v`; `u ≠ v`; and `Υ_u`, `Υ_v` are disjoint. -/
def cor_weight.added_arc_paths : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) (n : ℕ)
    (V : Type) [DecidableEq V] (D : Digraph V) (z : Fin n → V) (x : W × ℕ → Fin n)
    (Q : (W × ℕ) × (W × ℕ) → List V),
    (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      Disjoint (Q a).toFinset (Q b).toFinset) →
    ∀ e ∈ H.arcs,
      (∀ y ∈ H.verts, y ≠ e.1 → y ≠ e.2 →
        Disjoint (Q (addedArc α e)).toFinset (embedUpsilon H Q y).verts) ∧
      (∃ s ∈ (embedUpsilon H Q e.1).verts, StartsAt (Q (addedArc α e)) s) ∧
      (∃ t ∈ (embedUpsilon H Q e.2).verts, EndsAt (Q (addedArc α e)) t) ∧
      e.1 ≠ e.2 ∧ VDisjoint (embedUpsilon H Q e.1) (embedUpsilon H Q e.2)

/-- Proof of `cor:weight` (main.tex lines 6295-6297): "We let `P_{uv}` be the trim of `Q_a` from
`V(Υ_u)` to `V(Υ_v)` (see `def:trim`). It meets `Υ_u` only in its start and `Υ_v` only in its end, and,
as a subpath of `Q_a`, it avoids all other subgraphs `Υ_y`. Moreover, the paths `P_{uv}` with
`uv ∈ E(H)` are pairwise disjoint, since they are subpaths of the paths of distinct added arcs."

Formalization: in the setting of `cor_weight.upsilon`, for every arc `e = (u,v)` of `H`, with
`a = addedArc α e` and `P_{uv} = embedP α Q e` (the trim of `Q_a` from `V(Υ_u)` to `V(Υ_v)`):
`P_{uv}` is a subpath of `Q_a`, in the form "a path of `D` whose vertices are vertices of `Q_a`"; it
starts at a vertex `s` of `Υ_u` and `s` is its only vertex in `Υ_u`; it ends at a vertex `t` of `Υ_v`
and `t` is its only vertex in `Υ_v`; and it has no vertex in `Υ_y` for `y ∈ V(H) ∖ {u,v}`. Moreover,
for distinct arcs `e ≠ e'` of `H`, the paths `P_e` and `P_{e'}` have no common vertex. -/
def cor_weight.trim_props : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) (n : ℕ)
    (V : Type) [DecidableEq V] (D : Digraph V) (z : Fin n → V) (x : W × ℕ → Fin n)
    (Q : (W × ℕ) × (W × ℕ) → List V),
    (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      Disjoint (Q a).toFinset (Q b).toFinset) →
    (∀ e ∈ H.arcs,
      IsPath D (embedP α Q e) ∧ (embedP α Q e).toFinset ⊆ (Q (addedArc α e)).toFinset ∧
      (∃ s ∈ (embedUpsilon H Q e.1).verts, StartsAt (embedP α Q e) s ∧
        ∀ v ∈ embedP α Q e, v ∈ (embedUpsilon H Q e.1).verts → v = s) ∧
      (∃ t ∈ (embedUpsilon H Q e.2).verts, EndsAt (embedP α Q e) t ∧
        ∀ v ∈ embedP α Q e, v ∈ (embedUpsilon H Q e.2).verts → v = t) ∧
      ∀ y ∈ H.verts, y ≠ e.1 → y ≠ e.2 →
        Disjoint (embedP α Q e).toFinset (embedUpsilon H Q y).verts) ∧
    (∀ e ∈ H.arcs, ∀ e' ∈ H.arcs, e ≠ e' →
      Disjoint (embedP α Q e).toFinset (embedP α Q e').toFinset)

/-- Proof of `cor:weight` (main.tex lines 6295-6298): "We let `P_{uv}` be the trim of `Q_a` from
`V(Υ_u)` to `V(Υ_v)` (see `def:trim`). It meets `Υ_u` only in its start and `Υ_v` only in its end, and,
as a subpath of `Q_a`, it avoids all other subgraphs `Υ_y`. Moreover, the paths `P_{uv}` with
`uv ∈ E(H)` are pairwise disjoint, since they are subpaths of the paths of distinct added arcs. Hence,
the subgraphs `Υ_v` with `v ∈ V(H)` and the paths `P_{uv}` with `uv ∈ E(H)` form an `H`-expansion in
`D`, as required."

Formalization: in the setting of `cor_weight.upsilon`, the subgraphs `Υ_v = embedUpsilon H Q v` and the
paths `P_{uv} = embedP α Q (u,v)` (the trims) form an `H`-expansion in `D` (`IsExpansion`). This is the
last sentence of the paragraph ("Hence, ... form an `H`-expansion in `D`"); the assertions before it
(where the trims meet the `Υ_y`, and their disjointness) are the step `cor_weight.trim_props`. -/
def cor_weight.trim_expansion : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) (n : ℕ)
    (V : Type) [DecidableEq V] (D : Digraph V) (z : Fin n → V) (x : W × ℕ → Fin n)
    (Q : (W × ℕ) × (W × ℕ) → List V),
    (∀ a ∈ (H3 H α).arcs, IsPath D (Q a) ∧ StartsAt (Q a) (z (x a.1)) ∧ EndsAt (Q a) (z (x a.2))) →
    (∀ a ∈ (H3 H α).arcs, ∀ b ∈ (H3 H α).arcs, NonIncident a b →
      Disjoint (Q a).toFinset (Q b).toFinset) →
    IsExpansion H D (embedUpsilon H Q) (embedP α Q)

end Paper.Statements
