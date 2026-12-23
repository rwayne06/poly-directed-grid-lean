import Paper.Defs.Embed
import Paper.Defs.Prep
import Paper.Defs.Geo
import Paper.Defs.Density
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Stage 1: the parameters of `tab:params`, the threshold `t_P`, and the routing digraph of the proof
of `thm:core` (Section 11, `sec:stage1`, main.tex lines 6304-6499)

The two `DecidablePred` instances for `RVert.IsMinus` and `RVert.IsPlus` are not claims of the paper:
they only make the arc set of `routingDigraph` computable as a filter.
-/

namespace Paper.Defs

/-! ### The routing digraph (`thm:core`, part 2, main.tex lines 6402-6408) -/

/-- The vertices of the routing digraph `D'` of the proof of `thm:core` (part 2, main.tex lines
6403-6404): "We obtain its vertices by deleting `X` from `D` and adding a start copy `v⁺` for each
`v ∈ S⁺` and an end copy `v⁻` for each `v ∈ S⁻`, where a vertex in both sets gets two distinct copies."

Formalization: `orig v` is the vertex `v` of `D - X`, `plus v` is the start copy `v⁺`, and `minus v`
is the end copy `v⁻`; the three kinds are distinct, so a vertex of `S⁺ ∩ S⁻` gets two distinct copies,
and copies are new vertices. -/
inductive RVert (V : Type) where
  /-- Part 2 of the proof of `thm:core` (main.tex line 6404): a vertex of `V(D) ∖ X`. -/
  | orig : V → RVert V
  /-- Part 2 of the proof of `thm:core` (main.tex line 6404): the start copy `v⁺` of `v ∈ S⁺`. -/
  | plus : V → RVert V
  /-- Part 2 of the proof of `thm:core` (main.tex line 6404): the end copy `v⁻` of `v ∈ S⁻`. -/
  | minus : V → RVert V
  deriving DecidableEq

namespace RVert

variable {V : Type}

/-- The map `f` of part 2 of the proof of `thm:core` (main.tex line 6405): "Let `f` be the map that
fixes `V(D) ∖ X` and sends each copy to its original vertex." -/
def base : RVert V → V
  | orig v => v
  | plus v => v
  | minus v => v

/-- Part 2 of the proof of `thm:core` (main.tex line 6406: "`u` is not an end copy"): `u` is an end
copy `v⁻`. -/
def IsMinus : RVert V → Prop
  | minus _ => True
  | _ => False

/-- Part 2 of the proof of `thm:core` (main.tex line 6406: "`u'` is not a start copy"): `u` is a start
copy `v⁺`. -/
def IsPlus : RVert V → Prop
  | plus _ => True
  | _ => False

/-- Part 2 of the proof of `thm:core` (main.tex line 6406), helper for the definition of
`routingDigraph`, not a claim of the paper: being an end copy is decidable (needed to define the arcs of
`routingDigraph` as a filter). -/
instance : DecidablePred (IsMinus (V := V)) := fun u => by
  cases u <;> simp only [IsMinus] <;> infer_instance

/-- Part 2 of the proof of `thm:core` (main.tex line 6406), helper for the definition of
`routingDigraph`, not a claim of the paper: being a start copy is decidable (needed to define the arcs
of `routingDigraph` as a filter). -/
instance : DecidablePred (IsPlus (V := V)) := fun u => by
  cases u <;> simp only [IsPlus] <;> infer_instance

end RVert

variable {V : Type} [DecidableEq V]

/-- The vertex set of the routing digraph `D'` (main.tex lines 6403-6404): the vertices of
`V(D) ∖ X`, a start copy `v⁺` of each `v ∈ S⁺`, and an end copy `v⁻` of each `v ∈ S⁻`. -/
def routingVerts (D : Digraph V) (X Sp Sm : Finset V) : Finset (RVert V) :=
  (D.verts \ X).image RVert.orig ∪ Sp.image RVert.plus ∪ Sm.image RVert.minus

/-- The routing digraph `D'` of the proof of `thm:core` (part 2, main.tex lines 6402-6406): "To reroute
the pair linkages as common geodesics, we work in the routing digraph `D'`. We obtain its vertices by
deleting `X` from `D` and adding a start copy `v⁺` for each `v ∈ S⁺` and an end copy `v⁻` for each
`v ∈ S⁻`, where a vertex in both sets gets two distinct copies. Let `f` be the map that fixes
`V(D) ∖ X` and sends each copy to its original vertex. The digraph `D'` has an arc `uu'` exactly when
`f(u)f(u') ∈ E(D)`, `u` is not an end copy, and `u'` is not a start copy."

Formalization: `X`, `Sp = S⁺` and `Sm = S⁻` are arbitrary finite vertex sets (in the proof, `X` is the
union of the carriers of a node system and `S⁺, S⁻ ⊆ X` are the starts and ends of the pair
linkages); `f` is `RVert.base`. The arcs are the pairs `(u,u')` of vertices of `D'` with
`(f u, f u') ∈ E(D)`, `u` not an end copy and `u'` not a start copy. There are no loops, since
`f u = f u'` is impossible for an arc of `D`. -/
def routingDigraph (D : Digraph V) (X Sp Sm : Finset V) : Digraph (RVert V) where
  verts := routingVerts D X Sp Sm
  arcs := (routingVerts D X Sp Sm ×ˢ routingVerts D X Sp Sm).filter
    (fun e => (e.1.base, e.2.base) ∈ D.arcs ∧ ¬ e.1.IsMinus ∧ ¬ e.2.IsPlus)
  arcs_sub := by
    intro e he
    exact Finset.mem_product.1 (Finset.mem_filter.1 he).1
  loopless := by
    intro e he h
    have h' := (Finset.mem_filter.1 he).2.1
    rw [h] at h'
    exact D.loopless _ h' rfl

/-- The image `f(F)` of a digraph `F` under a map `f` (part 2 of the proof of `thm:core`, main.tex line
6407: "For a subgraph `F` of `D'`, let `f(F)` be the subgraph of `D` formed by the images of the
vertices and arcs of `F`").

Formalization: the vertices `f(V(F))` and the arcs `(f u, f u')` for `(u,u') ∈ E(F)`; pairs with
`f u = f u'` are dropped so that the result is a digraph. For `f = RVert.base` and a subgraph `F` of
the routing digraph `coreRouting D N J C` of the proof (whose sets `S⁺`, `S⁻` consist of starts and
ends of paths of the linkages `𝓒_p` of `D`, hence of vertices of `D`), the images of the arcs are arcs
of `D`, hence never loops, so nothing is dropped and `f(F)` is a subgraph of `D`: this
well-definedness is the claim `thm_core.part_core_2.image_subgraph` of `Paper.Statements` (stated with
the hypotheses `IsNodeSystem D N` and `IsPairLinkages D A N J g C` of the proof). For
`routingDigraph D X Sp Sm` with arbitrary `Sp`, `Sm` the vertex part can fail. -/
def mapGraph {U : Type} (f : U → V) (F : Digraph U) : Digraph V where
  verts := F.verts.image f
  arcs := (F.arcs.image (fun e => (f e.1, f e.2))).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 he).1
    exact ⟨Finset.mem_image_of_mem f (F.arcs_sub e' he').1,
      Finset.mem_image_of_mem f (F.arcs_sub e' he').2⟩
  loopless := fun e he => (Finset.mem_filter.1 he).2

/-- The image of a family of paths under a map `f` (main.tex line 6446: "`f(𝓨') = {f(R') | R' ∈ 𝓨'}`";
the image of a path `R'` is the path `f(R')` traversing the images of its vertices). -/
def mapPaths {U : Type} [DecidableEq U] (f : U → V) (𝓡 : Finset (List U)) : Finset (List V) :=
  𝓡.image (List.map f)

/-- The image of a path (or cycle) of well-linked sets under a map `f` (main.tex lines 6411-6412 and
6445: "the image of this path of well-linked sets under `f`"): the clusters `f(S_i)`, the interfaces
`f(A(S_i))` and `f(B(S_i))`, and the linkages `f(𝓟_i)`. -/
def WLData.map {U : Type} [DecidableEq U] (f : U → V) (p : WLData U) : WLData V where
  S i := mapGraph f (p.S i)
  A i := (p.A i).image f
  B i := (p.B i).image f
  P i := mapPaths f (p.P i)

/-- Part 2 of the proof of `thm:core` (main.tex line 6408): "For `(x,y) ∈ J`, let
`S⁺_{xy} = {v⁺ | v ∈ st(𝓒_{xy})}`". Here `C` is the linkage `𝓒_{xy}`. -/
def startCopies (C : Finset (List V)) : Finset (RVert V) := (starts C).image RVert.plus

/-- Part 2 of the proof of `thm:core` (main.tex line 6408): "... and `S⁻_{xy} = {v⁻ | v ∈ en(𝓒_{xy})}`". -/
def endCopies (C : Finset (List V)) : Finset (RVert V) := (ends C).image RVert.minus

/-- Fact (b) in part 2 of the proof of `thm:core` (main.tex line 6414): the lift `R'` of a path `R`,
"obtained by replacing the start and the end of `R` by their copies": `st(R)⁺`, then the inner
vertices of `R` (as vertices of `D - X`), then `en(R)⁻`.

Formalization: for `R = [v₀, …, v_m]` this is `[v₀⁺, v₁, …, v_{m-1}, v_m⁻]`. The value for the empty
list is `[]`; for a trivial path `[v]` it is `[v⁺, v⁻]`, which is not used (in the proof every path of
a pair linkage has its two ends in disjoint carriers, so it is non-trivial). -/
def liftPath (R : List V) : List (RVert V) :=
  match R.head?, R.getLast? with
  | some s, some t => RVert.plus s :: ((R.drop 1).dropLast.map RVert.orig) ++ [RVert.minus t]
  | _, _ => []

/-! ### The parameters of `tab:params` (main.tex lines 6350-6373) -/

/-- `tab:params`, row (P1) (main.tex line 6362): "`n := 16 384 k_H`". The argument `k` is `k_H` (the
rows "depend on `H` only through `k_H`", line 6313). The table is at lines 6355-6373; its caption is at
line 6371. -/
def stage1N (k : ℕ) : ℕ := 16384 * k

/-- `tab:params`, row (P2) (main.tex line 6363): "`θ := 1/(4096 k_H)`". A real number (densities are
real in `Paper.Defs.Density`); for `k ≥ 1` there is no division by zero. -/
noncomputable def stage1Theta (k : ℕ) : ℝ := 1 / (4096 * (k : ℝ))

/-- `tab:params`, row (P3) (main.tex line 6364): "`w₀ := 4w`". -/
def stage1W0 (w : ℕ) : ℕ := 4 * w

/-- `tab:params`, row (P3) (main.tex line 6364): "`L := ℓ + 4`". -/
def stage1L (ℓ : ℕ) : ℕ := ℓ + 4

/-- `tab:params`, row (P4) (main.tex line 6365): "`n_A` and `h_A` of (`eq:gdl-params`) at
`(w₀, L, θ)`": `n_A = gdlNA w₀ L θ` (a real number in `Paper.Defs.Geo`; that it is a positive integer is
`sec_stage1_params.positivity`). -/
noncomputable def stage1NA (k w ℓ : ℕ) : ℝ := gdlNA (stage1W0 w) (stage1L ℓ) (stage1Theta k)

/-- `tab:params`, row (P4) (main.tex line 6365): `h_A` of (`eq:gdl-params`) at `(w₀, L, θ)` (real). -/
noncomputable def stage1HA (k w ℓ : ℕ) : ℝ := gdlHA (stage1W0 w) (stage1L ℓ) (stage1Theta k)

/-- `tab:params`, row (P4) (main.tex line 6365): "`d' := h_A`".

Formalization: `d'` is the order of linkages, hence used as a natural number; it is defined as the
natural number `⌊h_A⌋₊`. The paper states that `h_A` and `d'` are positive integers (line 6375); the
claim `sec_stage1_params.positivity` states `(d' : ℝ) = h_A`, so the floor only converts the type (as
for `γ₀` in `prepGamma0`). -/
noncomputable def stage1DPrime (k w ℓ : ℕ) : ℕ := ⌊stage1HA k w ℓ⌋₊

/-- `tab:params`, row (P5) (main.tex line 6366): "`g := n d'`". -/
noncomputable def stage1G (k w ℓ : ℕ) : ℕ := stage1N k * stage1DPrime k w ℓ

/-- `tab:params`, row (P6) (main.tex line 6367): "`N := N_p(n, g, w, ℓ)`, with the threshold `N_p` of
`thm:pair-preparation`" (`prepNp` of `Paper.Defs.Prep`, row (R6) of `tab:prep-params`, which uses
`L = ℓ + 4`). -/
noncomputable def stage1NN (k w ℓ : ℕ) : ℕ := prepNp (stage1N k) (stage1G k w ℓ) w ℓ

/-- `tab:params`, row (P7) (main.tex line 6368), the threshold of `thm:main`:
"`t_P(k_H, w, ℓ) := 3(N+1)(⌊N/2⌋+1) - 4`". Caption (line 6371): "Parameters of Stage 1, computed from
`k_H`, `w`, and `ℓ`. The threshold of `thm:main` is the number `t_P` in row (P7)."

Formalization: an integer (`ℤ`), so that the subtraction of `4` is never truncated; `⌊N/2⌋` is the
natural-number division `N / 2`. The argument `k` is `k_H`; `t_P` is defined for all natural numbers
`k, w, ℓ` (the paper uses `k_H, w, ℓ ≥ 1`). -/
noncomputable def tP (k w ℓ : ℕ) : ℤ :=
  3 * ((stage1NN k w ℓ : ℤ) + 1) * ((stage1NN k w ℓ / 2 : ℕ) + 1) - 4

/-- `thm:stage1` (main.tex line 6321): "let `t_P(w,ℓ) = t_P(k_{H(w,ℓ)}, w, ℓ)`, where `H(w,ℓ)` is the
digraph of `def:Hwl`."

Formalization: `H(w,ℓ)` is `Hwl w ℓ σ` with the bijections `χ_j` given by the identity permutations
(`σ = fun _ => 1`). `def:Hwl` fixes the bijections arbitrarily ("All statements below hold for every
choice of these bijections"); `k_{H(w,ℓ)}` does not depend on this choice, so neither does `t_P(w,ℓ)`
(claim `thm_stage1.tP_wd`). -/
noncomputable def tPwl (w ℓ : ℕ) : ℤ := tP (kH (Hwl w ℓ (fun _ => 1))) w ℓ

/-! ### Objects of the proof of `thm:core` -/

/-- Part 1 of the proof of `thm:core` (main.tex lines 6392-6394): "we can fix an injection
`p ↦ x_p` from `V(H₃)` to `[n]`, and we let `𝒥 = {(x_p, x_q) | pq ∈ E(H₃)}`". Here `x` maps
`V(H₃) ⊆ W × ℕ` to the nodes `Fin n` (the paper's `[n]`, as in `Paper.Defs.Prep`). -/
def coreJ {W : Type} [DecidableEq W] (H : Digraph W) (α : SubcubicAssignment H) {n : ℕ}
    (x : W × ℕ → Fin n) : Finset (Fin n × Fin n) :=
  (H3 H α).arcs.image (fun a => (x a.1, x a.2))

/-- Part 1 of the proof of `thm:core` (main.tex line 6400): "Let `S⁺, S⁻` be the sets of all starts
and of all ends, respectively, of the linkages `𝓒_{xy}` with `(x,y) ∈ 𝒥`." This is `S⁺`. -/
def pairStarts {n : ℕ} (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)) :
    Finset V :=
  J.biUnion (fun p => starts (C p))

/-- Part 1 of the proof of `thm:core` (main.tex line 6400): "Let `S⁺, S⁻` be the sets of all starts
and of all ends, respectively, of the linkages `𝓒_{xy}` with `(x,y) ∈ 𝒥`." This is `S⁻` (see
`pairStarts` for `S⁺`). -/
def pairEnds {n : ℕ} (J : Finset (Fin n × Fin n)) (C : Fin n × Fin n → Finset (List V)) :
    Finset V :=
  J.biUnion (fun p => ends (C p))

/-- The routing digraph `D'` of part 2 of the proof of `thm:core` (main.tex lines 6402-6406), built
from the node system `N` (with `𝕏 = N.XX`) and the pair linkages `C` for `J`: `routingDigraph` with
`X = 𝕏`, `S⁺ = pairStarts J C` and `S⁻ = pairEnds J C`. -/
def coreRouting {n : ℕ} (D : Digraph V) (N : NodeSystem V n) (J : Finset (Fin n × Fin n))
    (C : Fin n × Fin n → Finset (List V)) : Digraph (RVert V) :=
  routingDigraph D N.XX (pairStarts J C) (pairEnds J C)

/-- Part 4 of the proof of `thm:core` (main.tex line 6433): "We say that two pairs
`(x,y), (x',y') ∈ 𝒥` with `x, y, x', y'` distinct form a dense pair if at least `θ d'^2` pairs of paths
in `𝒢_{xy} × 𝒢_{x'y'}` meet."

Formalization: `G p` is the linkage `𝒢_p` (the image of `𝒢'_p` under `f`); both pairs lie in `J`; the
four nodes are pairwise distinct; and the number of ordered pairs in `𝒢_{xy} × 𝒢_{x'y'}` with a common
vertex (`meetPairs`) is at least `θ d'^2`, as a real inequality. -/
def IsDensePair {n : ℕ} (J : Finset (Fin n × Fin n)) (G : Fin n × Fin n → Finset (List V))
    (θ : ℝ) (d' : ℕ) (p p' : Fin n × Fin n) : Prop :=
  p ∈ J ∧ p' ∈ J ∧ [p.1, p.2, p'.1, p'.2].Nodup ∧
    θ * (d' : ℝ) ^ 2 ≤ ((meetPairs (G p) (G p')).card : ℝ)

end Paper.Defs
