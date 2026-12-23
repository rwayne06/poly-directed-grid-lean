import Paper.Defs.Prep

/-!
# Mader's Theorem (cited for `prop:mader`, main.tex lines 5616-5619)

The paper states: "`prop:mader` ([Mader72]; see also [Diestel17, Theorem 1.4.3]). Let `q ≥ 1` be an
integer. Every graph of average degree at least `4q` has a `q`-connected subgraph." The paper's form is
`Paper.Statements.prop_mader`. This file states the two sources as they state the result.
-/

namespace Paper.Cited

open Paper.Defs

/-- [Diestel17] R. Diestel, *Graph Theory*, 5th edition, Springer, 2017 (the cited edition),
Section 1.4, Theorem 1.4.3, printed p. 13 (PDF p. 32):

"**Theorem 1.4.3.** (Mader 1972) Let `0 ≠ k ∈ ℕ`. Every graph `G` with `d(G) ⩾ 4k` has a
`(k + 1)`-connected subgraph `H` such that `ε(H) > ε(G) − k`."

(The `.txt` extraction prints "`0 = k`"; the page image reads `0 ≠ k`.) Source definitions: p. 5,
"`d(G) := (1/|V|) Σ_{v ∈ V} d(v)` is the average degree of `G`", "`ε(G) := |E|/|V|`"; p. 11, "`G` is called
`k`-connected (for `k ∈ ℕ`) if `|G| > k` and `G − X` is connected for every set `X ⊆ V` with `|X| < k`"; p.
10, "A graph `G` is called connected if it is non-empty and any two of its vertices are linked by a path in
`G`". Graphs in Diestel's Chapter 1 are finite and simple.

Formalization: `G` is a simple graph on a finite type `W` with at least one vertex (the average degree is
defined only then); `d(G)` is the average of the degrees and `ε(G) = |E(G)|/|V(G)|`, both rationals;
`(k+1)`-connected is `IsQConnected H (k + 1)`, which is Diestel's definition (more than `k+1` vertices, and
`H - X` connected, in Mathlib's sense — non-empty and any two vertices joined by a walk, equivalently a
path — for every `X ⊆ V(H)` with `|X| < k + 1`); `ε(H) = |E(H)|/|V(H)|` for the subgraph `H`. -/
def Diestel17_thm_1_4_3 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ),
    k ≠ 0 → 0 < Fintype.card W →
    (4 * k : ℚ) ≤ (∑ v, (G.degree v : ℚ)) / Fintype.card W →
    ∃ H : G.Subgraph, IsQConnected H (k + 1) ∧
      (G.edgeFinset.card : ℚ) / Fintype.card W - k < (H.edgeSet.ncard : ℚ) / H.verts.ncard

/-- [Mader72] W. Mader, *Existenz n-fach zusammenhängender Teilgraphen in Graphen genügend großer
Kantendichte*, Abh. Math. Sem. Univ. Hamburg 37 (1972), 86-97 (published version),
§ 1, Korollar 1, printed p. 88 (PDF p. 3):

"**Korollar 1.** *Jeder Graph `G` mit `κ(G) > (2n − 3)(|G| − (n − 1))` und `|G| ≥ 2n − 1` enthält einen
`n`-fach zusammenhängenden Teilgraphen.*" ("Every graph `G` with `κ(G) > (2n − 3)(|G| − (n − 1))` and
`|G| ≥ 2n − 1` contains an `n`-fold connected subgraph.")

Source conventions (p. 86): "Unter einem Graphen verstehen wir hier einen ungerichteten, endlichen Graphen
ohne mehrfache Kanten und ohne Schlingen. Mit `E(G)` werde die Eckenmenge, mit `K(G)` die Kantenmenge des
Graphen `G = (E(G), K(G))` bezeichnet; weiterhin sei `|G| = |E(G)|` und `κ(G) = |K(G)|`." So `|G|` is the
number of vertices and `κ(G)` the number of edges. The section of Korollar 1 is "§ 1. Hinreichende
Bedingungen für die Existenz `n`-fach zusammenhängender Teilgraphen für beliebiges `n ≥ 2`" (p. 87), and
Korollar 1 is Satz 1 with `ν = n − 3` (`ν = −1, 0, 1, …`), so `n ≥ 2`. "`n`-fach zusammenhängend" is
`IsMaderConnected` (`Paper.Defs.Prep`).

Formalization: `G` a simple graph on a finite type `W`; `n ≥ 2`; `2n - 1 ≤ |W|`;
`(2n − 3)(|W| − (n − 1)) < |E(G)|` computed in `ℤ`; conclusion: some subgraph `H` of `G` is
`IsMaderConnected H n`. -/
def Mader72_kor_1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (n : ℕ),
    2 ≤ n → 2 * n - 1 ≤ Fintype.card W →
    (2 * (n : ℤ) - 3) * ((Fintype.card W : ℤ) - ((n : ℤ) - 1)) < (G.edgeFinset.card : ℤ) →
    ∃ H : G.Subgraph, IsMaderConnected H n

end Paper.Cited
