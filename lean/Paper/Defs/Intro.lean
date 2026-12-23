import Paper.Defs.WellLinked
import Paper.Defs.PrelimWL
import Paper.Defs.DTW
import Paper.Defs.Butterfly
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Definitions of the introduction (Section 1, `sec:intro`, `sec:intro-stages`)

The introduction gives informal versions of the definitions of linkages, well-linkedness, linked
sets, paths and cycles of well-linked sets (lines 375-387), whose formal versions are in Section 3.3
(`def:linked`, `def:wl-path`, `def:wl-cycle`, formalized in `Paper.Defs.WellLinked`). The informal
definitions of linkages, of well-linkedness and of linked sets (lines 375-377) have the same wording
as the formal ones, and are formalized by `IsLinkage`, `WellLinkedTo` and `IsLinkedSet`. The informal
definitions of paths and cycles of well-linked sets differ in wording from the formal ones, so they
are formalized below as they are written; the claim of line 388 that the formal definitions define
the same notions is `Paper.Statements.sec_intro_stages.formal_defs`.

The introduction also defines brambles of given size and congestion (line 312) and `(k,c)`-linked
digraphs (line 361), which are used only there. For the cited remark of line 314 we also formalize
the bramble notions of the cited work [CLNS26]. For the claim of lines 328-329 (questions 6.2 and
6.4 of [HKMM26b]) we formalize the notions of [HKMM26b] that these questions use: its directed
tree-decompositions and directed treewidth, webs, `2`-horizontal webs and weak minimality, and the
two questions themselves, together with the property "there is a polynomial bound for the Directed
Grid Theorem" (line 317). The affirmative answer to Question 6.4, as the source states it
(`HKMM26bQuestion64Yes`), is false; `Paper.Checks.sec_intro_webs_q64_false` refutes it. The paper
restricts its answer to Question 6.4 to the case `c ≥ h` (line 328); the affirmative answer in this
case is `HKMM26bQuestion64YesRestricted`. For the argument of line 330 we formalize the web constructed
in the proof of [HKMM26b, Observation 6.1] in the cylindrical grid of order `2k` (`obs61Hor`,
`obs61Ver`, `obs61H`, `obs61V`); the minimality of [HKMM26b, Definition 2.4] used there is the paper's
`def:minimal` (`IsMinimalWrt`, Section 4).
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-! ### Brambles (line 312) -/

/-- Line 312 (`sec:intro`): "A *bramble* of size `k` and congestion `c` consists of `k` strongly
connected subgraphs, any two of which have a common vertex or are joined by an arc in each direction,
such that every vertex lies in at most `c` of them."

`IsBrambleFamily D B` is the part of this definition that does not involve the congestion: the
family `B` of `k` subgraphs `B 0, …, B (k-1)` of `D` (the bags) consists of strongly connected
subgraphs of `D`, and any two bags with distinct indices have a common vertex or are joined by an
arc in each direction.

Readings: the bags are subgraphs of the digraph `D` in which the bramble lives, and "joined by an arc
in each direction" means that `D` has an arc with tail in the first bag and head in the second, and
an arc with tail in the second bag and head in the first (the arcs need not belong to the bags; this
is also the definition of the cited work [CLNS26, Section 1, printed page 2]: "`D` contains an arc
from `V(B_1)` to `V(B_2)` and an arc from `V(B_2)` to `V(B_1)`"). "Any two of which" refers to two bags
with distinct indices. Strongly connected subgraphs have at least one vertex (Section 3.1, l.3289,
`IsStronglyConnected`). -/
def IsBrambleFamily (D : Digraph V) {k : ℕ} (B : Fin k → Digraph V) : Prop :=
  (∀ i, (B i).IsSubgraph D ∧ IsStronglyConnected (B i)) ∧
  ∀ i j, i ≠ j →
    ¬ Disjoint (B i).verts (B j).verts ∨
      ((∃ e ∈ D.arcs, e.1 ∈ (B i).verts ∧ e.2 ∈ (B j).verts) ∧
        (∃ e ∈ D.arcs, e.1 ∈ (B j).verts ∧ e.2 ∈ (B i).verts))

/-- Line 312 (`sec:intro`): `D` has "a bramble of size `k` and congestion `c`" (see
`IsBrambleFamily` for the quoted definition): there are `k` pairwise distinct subgraphs
`B 0, …, B (k-1)` of `D` forming a bramble, such that every vertex of `D` lies in at most `c` of them.

Readings:
* "consists of `k` strongly connected subgraphs" is read as `k` distinct subgraphs (a bramble is a
  collection of subgraphs, "a collection of strongly connected subgraphs" in [CLNS26, Section 1,
  printed page 2], and "the size of a bramble is its number of elements", [CLNS26, Section 1, printed
  page 1]); this is why the family is injective. Two distinct bags may then have the same vertex set
  and differ in their arcs. The other plausible readings give the same truth value to the only claim
  that uses this definition, `Paper.Statements.sec_intro.bramble_from_grid` (an existence statement):
  the weaker reading (a family in which bags may repeat) is implied by this one, and the stronger
  reading (bags with pairwise distinct vertex sets) also holds there, since the explicit bramble of
  congestion `2` of the cylindrical grid has pairwise distinct vertex sets, and lifting a bramble
  through butterfly contractions and subgraphs keeps the vertex sets distinct.
* "Congestion `c`" is read as "every vertex lies in at most `c` of them", as the definition says, so a
  bramble of congestion `c` also has congestion `c'` for every `c' ≥ c`. The number of bags containing
  a vertex `v` is the number of indices `i` with `v ∈ V(B i)`. -/
def HasBramble (D : Digraph V) (k c : ℕ) : Prop :=
  ∃ B : Fin k → Digraph V, Function.Injective B ∧ IsBrambleFamily D B ∧
    ∀ v ∈ D.verts, (Finset.univ.filter (fun i => v ∈ (B i).verts)).card ≤ c

/-- [CLNS26], preliminaries (file `preliminaries-arxiv.tex` of the arXiv source 2610.13270v1,
l.40): "A digraph `D` is *strongly connected* (or *strong* for short) if for every `u,v ∈ V(D)` there
are paths from `u` to `v` and from `v` to `u` in `D`." Section 1 of [CLNS26] (`ccb-arxiv.tex` l.164,
printed page 2) uses the same words: "a collection of strongly connected subgraphs".

This is the notion of strong digraph of the cited work [CLNS26], used for the cited remark of line
314 (`Paper.Cited.CLNS26_sec_1_grid_bramble`). It differs from the paper's `IsStronglyConnected`
(Section 3.1) only in that it does not require a vertex: the empty digraph is strong in this sense.
Quantifying over all ordered pairs `(u, v)` covers both directions. -/
def IsStrongCLNS26 (B : Digraph V) : Prop :=
  ∀ u ∈ B.verts, ∀ v ∈ B.verts, Reachable B u v

/-- [CLNS26] (V. A. Campos, R. Lopes, R. Nogueira, I. Sau, arXiv 2610.13270v1), the brambles of
Section 1, in which the cited remark of line 314 is made. Verbatim (LaTeX source `ccb-arxiv.tex`):
* l.164 (printed page 2, page 3 of the PDF): "A *bramble* `𝓑` in a digraph `D` is defined as one may
  expect: a collection of strongly connected subgraphs such that, for any `B_1,B_2 ∈ 𝓑`, `B_1` and
  `B_2` intersect or `D` contains an arc from `V(B_1)` to `V(B_2)` and an arc from `V(B_2)` to
  `V(B_1)`."
* l.165 (printed page 2): "The *size*, *order*, and *congestion* of a bramble are defined as in the
  undirected case."
* l.144 (printed page 1, page 2 of the PDF), for undirected brambles: "The *size* of a bramble is its
  number of elements".
* l.147 (printed page 1): "The *congestion* of a bramble is the maximum number of subgraphs in `𝓑`
  which contain some vertex of `G`."

Section 3 of [CLNS26] repeats the definition formally (Definition 3.2, `preliminaries-arxiv.tex`
l.69-74, printed page 14: "A *bramble* `𝓑` in a digraph `D` is a collection of strong subgraphs of `D`
such that if `B, B' ∈ 𝓑` then `V(B) ∩ V(B') ≠ ∅` or there are arcs in `D` from `V(B)` to `V(B')` and
from `V(B')` to `V(B)`. [...] The *congestion* of `𝓑` is the congestion of `{V(B) | B ∈ 𝓑}`", with
Definition 3.1, l.62-65, printed page 13: "the *congestion* of `𝒮` as `max_{v ∈ V(D)} |{S ∈ 𝒮 | v ∈ S}|`").

`HasBrambleCLNS26 D k c`: `D` has a bramble in the sense of [CLNS26] of size `k` and congestion at
most `c`.

Formalization and readings:
* The collection `𝓑` of size `k` ("its number of elements") is an injective family
  `B : Fin k → Digraph V` of subgraphs of `D`, each strong in the sense of [CLNS26] (`IsStrongCLNS26`,
  which allows the empty digraph).
* The condition "for any `B_1, B_2 ∈ 𝓑`, ..." is imposed for distinct bags only (for `B_1 = B_2` it
  would only say that the bag has a vertex; requiring it for distinct bags only is the weaker
  reading).
* The congestion is read with the definition of Section 1 (l.147), which is the one in force at the
  cited sentence (l.173): the maximum over the vertices `v` of the number of *subgraphs* of `𝓑` that
  contain `v`, so bags with equal vertex sets and different arcs are counted separately. The formal
  Definition 3.2 takes the congestion of the *set* `{V(B) | B ∈ 𝓑}`; read literally, bags with equal
  vertex sets would count once, which is degenerate: all strongly connected spanning subgraphs of one
  strongly connected digraph would then form a bramble of congestion `1`, contradicting the source's
  own remark (l.172) that a cylindrical grid "does not contain a large bramble whose elements are
  pairwise disjoint". The bag-counting reading agrees with that remark.
* "Congestion `2`" in the cited remark is read as "congestion at most `2`", as in the source's
  neighbouring sentences ("a bramble of size `k` and congestion at most `c`", l.171); for an existence
  statement this is the weaker reading.
For `k ≥ 2` the bags of such a bramble are non-empty (an empty bag neither meets another bag nor is
joined to it by an arc), so for `k ≥ 2` this notion coincides with the paper's `HasBramble`. -/
def HasBrambleCLNS26 (D : Digraph V) (k c : ℕ) : Prop :=
  ∃ B : Fin k → Digraph V, Function.Injective B ∧
    (∀ i, (B i).IsSubgraph D ∧ IsStrongCLNS26 (B i)) ∧
    (∀ i j, i ≠ j →
      ¬ Disjoint (B i).verts (B j).verts ∨
        ((∃ e ∈ D.arcs, e.1 ∈ (B i).verts ∧ e.2 ∈ (B j).verts) ∧
          (∃ e ∈ D.arcs, e.1 ∈ (B j).verts ∧ e.2 ∈ (B i).verts))) ∧
    ∀ v ∈ D.verts, (Finset.univ.filter (fun i => v ∈ (B i).verts)).card ≤ c

/-! ### `(k,c)`-linked digraphs (line 361) -/

/-- Line 361 (`sec:intro`): "We say that a digraph is *`(k,c)`-linked* if, for all pairwise distinct
vertices `s_1,t_1,…,s_k,t_k`, it has paths `P_1,…,P_k` such that each `P_i` runs from `s_i` to `t_i`
and every vertex lies on at most `c` of them."

Formalization: the vertices are `s i, t i` for `i : Fin k` (indices `0, …, k-1` in place of
`1, …, k`); "pairwise distinct" is: `s` and `t` are injective and `s i ≠ t j` for all `i, j`. The
paths `P i` are paths of `D` from `s i` to `t i`, and every vertex of `D` lies on at most `c` of them
(the number of indices `i` with `v ∈ V(P i)`). This notion occurs only in the paper's account of the
literature (lines 361-365), which is not formalized. -/
def IsKCLinked (D : Digraph V) (k c : ℕ) : Prop :=
  ∀ s t : Fin k → V, (∀ i, s i ∈ D.verts) → (∀ i, t i ∈ D.verts) →
    Function.Injective s → Function.Injective t → (∀ i j, s i ≠ t j) →
    ∃ P : Fin k → List V, (∀ i, IsPath D (P i) ∧ StartsAt (P i) (s i) ∧ EndsAt (P i) (t i)) ∧
      ∀ v ∈ D.verts, (Finset.univ.filter (fun i => v ∈ P i)).card ≤ c

/-! ### Paths and cycles of well-linked sets, as worded in the introduction (lines 379-387) -/

/-- Lines 379-381 (`sec:intro-stages`): "A *path of well-linked sets* of width `w` and length `ℓ`
consists of `ℓ+1` pairwise disjoint subgraphs `S_0,…,S_ℓ`, called the *clusters*, and of pairwise
disjoint linkages `𝓟_0,…,𝓟_{ℓ-1}` of order `w`. Each cluster `S_i` has two disjoint sets `A(S_i)`
and `B(S_i)` of `w` vertices, its *interfaces*, and `A(S_i)` is well-linked to `B(S_i)` inside
`S_i`. Each linkage `𝓟_i` joins `B(S_i)` to `A(S_{i+1})`, and its paths meet the clusters only in
their end vertices."

`IsIntroWLPath D p w ℓ`: the clusters `p.S 0, …, p.S ℓ`, the interfaces `p.A i`, `p.B i` and the
linkages `p.P 0, …, p.P (ℓ-1)` form a path of well-linked sets of width `w` and length `ℓ` in `D`, in
the wording of the introduction (the formal definition is `IsWLPath`, `def:wl-path`).

Readings (each fixed by the formal definition `def:wl-path` that line 388 announces, and by the
conventions of Section 3.1):
* the clusters are subgraphs of `D`, and "disjoint" means vertex-disjoint (l.3215);
* "pairwise disjoint linkages" means that the vertex sets `V(𝓟_i)` are pairwise disjoint;
* the linkages are linkages of `D` ("A *linkage* is a set of pairwise disjoint paths, and its *order*
  is the number of its paths", l.375: `IsLinkage`, order = number of paths);
* "`S_i` has two disjoint sets ... of `w` vertices" means two disjoint subsets of `V(S_i)` of size
  `w`, and "well-linked ... inside `S_i`" is `WellLinkedTo (S_i) (A(S_i)) (B(S_i))` (l.376);
* "`𝓟_i` joins `B(S_i)` to `A(S_{i+1})`" means that every path of `𝓟_i` starts in `B(S_i)` and ends in
  `A(S_{i+1})`;
* "its paths meet the clusters only in their end vertices" means: every vertex that a path `Q` of
  `𝓟_i` shares with a cluster `S_h` (`0 ≤ h ≤ ℓ`) is the first or the last vertex of `Q`.
No range of `w` and `ℓ` is stated in the introduction; the formal definition has `w ≥ 1` and
`ℓ ≥ 0`, and this definition imposes no condition on `w` (see `sec_intro_stages.formal_defs`, which
compares the two for `w ≥ 1`). -/
def IsIntroWLPath (D : Digraph V) (p : WLData V) (w ℓ : ℕ) : Prop :=
  (∀ i, i ≤ ℓ → (p.S i).IsSubgraph D) ∧
  (∀ i j, i ≤ ℓ → j ≤ ℓ → i ≠ j → VDisjoint (p.S i) (p.S j)) ∧
  (∀ i, i < ℓ → IsLinkage D (p.P i) ∧ (p.P i).card = w) ∧
  (∀ i j, i < ℓ → j < ℓ → i ≠ j → Disjoint (linkVerts (p.P i)) (linkVerts (p.P j))) ∧
  (∀ i, i ≤ ℓ →
    p.A i ⊆ (p.S i).verts ∧ p.B i ⊆ (p.S i).verts ∧ Disjoint (p.A i) (p.B i) ∧
    (p.A i).card = w ∧ (p.B i).card = w ∧ WellLinkedTo (p.S i) (p.A i) (p.B i)) ∧
  (∀ i, i < ℓ → ∀ Q ∈ p.P i,
    IsXYPath (p.B i) (p.A (i + 1)) Q ∧
    ∀ h, h ≤ ℓ → ∀ v ∈ Q, v ∈ (p.S h).verts → StartsAt Q v ∨ EndsAt Q v)

/-- Lines 382-383 (`sec:intro-stages`): "We call `A(S_0)` and `B(S_ℓ)` the *outer interfaces* of the
path. The path is *good* if `B(S_ℓ)` is well-linked to `A(S_0)` in the whole digraph."

`IsIntroGoodWLPath D p w ℓ`: `p` is a path of well-linked sets of width `w` and length `ℓ` in the
wording of the introduction (`IsIntroWLPath`) and `B(S_ℓ)` is well-linked to `A(S_0)` in `D`
("the whole digraph"). -/
def IsIntroGoodWLPath (D : Digraph V) (p : WLData V) (w ℓ : ℕ) : Prop :=
  IsIntroWLPath D p w ℓ ∧ WellLinkedTo D (p.B ℓ) (p.A 0)

/-- Lines 386-387 (`sec:intro-stages`): "A *cycle of well-linked sets* of width `w` and length `ℓ`
consists of a path of well-linked sets of width `w` with the `ℓ` clusters `S_0,…,S_{ℓ-1}`, and of a
linkage of order `w` from `B(S_{ℓ-1})` to `A(S_0)`, called the *return linkage*. The paths of the
return linkage meet the path of well-linked sets only in their end vertices."

`IsIntroWLCycle D p w ℓ`: `ℓ ≥ 1`; the clusters `p.S 0, …, p.S (ℓ-1)` with their interfaces and the
linkages `p.P 0, …, p.P (ℓ-2)` form a path of well-linked sets of width `w` (and length `ℓ-1`, as it
has `ℓ` clusters) in the wording of the introduction (`IsIntroWLPath`); `p.P (ℓ-1)` is a
`B(S_{ℓ-1})`-`A(S_0)`-linkage of order `w` in `D` (the return linkage); and every vertex that a path of
the return linkage shares with the path of well-linked sets is the first or the last vertex of that
path.

Readings: "a path ... with the `ℓ` clusters" has length `ℓ-1` (a path of length `ℓ-1` has `ℓ`
clusters, l.379), so `ℓ ≥ 1` is needed for the clusters `S_0, …, S_{ℓ-1}` to exist (the formal
definition `def:wl-cycle` states `ℓ ≥ 1`); "the path of well-linked sets", as a subgraph, is its
union `D(𝓢,𝓟)` of the clusters and of the paths of its linkages (l.3506), which is
`p.part 0 (ℓ-1)`; "a linkage from `X` to `Y`" is an `X`-`Y`-linkage. -/
def IsIntroWLCycle (D : Digraph V) (p : WLData V) (w ℓ : ℕ) : Prop :=
  1 ≤ ℓ ∧ IsIntroWLPath D p w (ℓ - 1) ∧
  IsXYLinkage D (p.B (ℓ - 1)) (p.A 0) (p.P (ℓ - 1)) ∧ (p.P (ℓ - 1)).card = w ∧
  ∀ R ∈ p.P (ℓ - 1), ∀ v ∈ R, v ∈ (p.part 0 (ℓ - 1)).verts → StartsAt R v ∨ EndsAt R v

/-! ### A polynomial bound for the Directed Grid Theorem (lines 300 and 317) -/

/-- Lines 300 and 317 (`sec:intro`): the Directed Grid Theorem "states that there is a function
`f : ℕ → ℕ` such that, for every integer `k ≥ 2`, every digraph of directed treewidth at least `f(k)`
contains the cylindrical grid of order `k` as a butterfly minor" (line 300), and "In this paper we show
that `f` can be chosen to be a polynomial" (line 317).

`HasPolynomialDGT`: there is a polynomial `p` with real coefficients such that, for every integer
`k ≥ 2`, every digraph `D` with `dtw(D) ≥ p(k)` contains `G_k` (`cylGrid k`) as a butterfly minor.

Readings: "`f` can be chosen to be a polynomial" means that the theorem of line 300 holds with
`f(k) = p(k)` for a polynomial `p`. The coefficient ring is not fixed by the text; it does not matter:
the property is monotone in the threshold (a larger threshold also works), every polynomial with real
coefficients is bounded on `k ≥ 1` by the polynomial `C k^d` with natural coefficients, where `C` is the
sum of the absolute values of its coefficients rounded up and `d` its degree, and such a polynomial
takes natural values, as the `f : ℕ → ℕ` of line 300 does. `dtw(D) ≥ p(k)` is compared in `ℝ`
(`dtw` is integer-valued, `-1` for the digraph without vertices). The range `k ≥ 2`, the directed
treewidth `dtw` (`def:dtw`) and the butterfly minors (`def:butterfly`) are those of the theorem as the
paper states it at line 300. -/
def HasPolynomialDGT : Prop :=
  ∃ p : Polynomial ℝ, ∀ k : ℕ, 2 ≤ k → ∀ (V : Type) [DecidableEq V] (D : Digraph V),
    p.eval (k : ℝ) ≤ (dtw D : ℝ) → IsButterflyMinor (cylGrid k) D

/-! ### Webs and the questions 6.2 and 6.4 of [HKMM26b] (lines 328-329)

The notions of [HKMM26b] (M. Hatzel, S. Kreutzer, M. G. Milani, I. Muzi, *Cycles of Well-Linked Sets
II: an Elementary Bound for the Directed Grid Theorem*, arXiv:2602.11716v1;
copy consulted: the PDF and its LaTeX source `journal-final.tex`; printed page
numbers equal the page numbers of the PDF). In [HKMM26b], a walk is a sequence of vertices
`(v_0, …, v_ℓ)` with `ℓ ≥ 0` and consecutive vertices joined by arcs, a path is a walk without
repeated vertex, and "A *linkage* in `D` is a set `𝓛` of pairwise vertex-disjoint paths" (p.7):
these are the paper's walks, paths and linkages (`IsWalk`, `IsPath`, `IsLinkage`). Separators are
also the paper's: "A set `X ⊆ V(D)` is an `A`-`B`-*separator* if there are no `A`-`B`-paths in
`D - X`" (p.7; `IsSeparator`). -/

/-- [HKMM26b, Definition 2.10] (p.9), quoting [KK22, Definition 3.1] (Kawarabayashi and Kreutzer,
*The Directed Grid Theorem*, arXiv:1411.5681v3): "A *directed tree-decomposition* of a digraph `D` is a
triple `(T, β, γ)`, where `β : V(T) → 2^{V(D)}` and `γ : E(T) → 2^{V(D)}` are functions and `T` is an
arborescence such that (T1) `{β(t) : t ∈ V(T)}` is a partition of `V(D)` into (possibly empty) sets
and (T2) for every `e = (s, t) ∈ E(T)`, there is no closed directed walk in `D - γ(e)` containing a
vertex in `A` and a vertex in `B`, where `A = ⋃{β(t) : t ∈ V(T_t)}` and `B = V(D) ∖ A`." Arborescences
(p.9): "An *arborescence* `T` is an acyclic directed graph obtained from an undirected rooted tree by
orienting all edges away from the root. That is, `T` has a vertex `r_0`, called the root of `T`, with
the property that for every `r ∈ V(T)` there is a unique directed path from `r_0` to `r` in `T`. For
each `r ∈ V(T)`, we denote the subarborescence of `T` induced by the set of vertices in `T` reachable
from `r` by `T_r`."

Formalization: as `Paper.Defs.IsHKMMDecomp` (which formalizes the same definition for line 10077,
in the definitions of Sections 14 and 15); it is repeated here so that the definitions of the
introduction do not depend on those of Sections 4-15. `T` is an arborescence in the sense of `def:dtw`
(`IsArborescence`; for finite digraphs the two definitions agree), on vertices in `ℕ`; `β = Ω` and
`γ = Θ` take values in the subsets of `V(D)`; `V(T_t)` for an arc `e = (s, t)` is `subtreeBelow T e`.
"A partition of `V(D)` into (possibly empty) sets": the bags are subsets of `V(D)`, pairwise disjoint
and cover `V(D)`. A closed directed walk is a walk (`IsWalk`) whose first and last vertices coincide;
"containing a vertex in `A` and a vertex in `B`" is excluded by requiring that a closed walk of
`D - γ(e)` with a vertex in `A` has all its vertices of `D` in `A`. -/
def IsDirTreeDecompHKMM26b (D : Digraph V) (Y : Digraph ℕ) (Θ : ℕ × ℕ → Finset V)
    (Ω : ℕ → Finset V) : Prop :=
  (∃ r, IsArborescence Y r) ∧
  (∀ e ∈ Y.arcs, Θ e ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, Ω y ⊆ D.verts) ∧
  (∀ y ∈ Y.verts, ∀ y' ∈ Y.verts, y ≠ y' → Disjoint (Ω y) (Ω y')) ∧
  (∀ v ∈ D.verts, ∃ y ∈ Y.verts, v ∈ Ω y) ∧
  (∀ e ∈ Y.arcs, ∀ W, IsWalk (D.deleteVerts (Θ e)) W → W.head? = W.getLast? →
    (∃ a ∈ W, a ∈ (subtreeBelow Y e).biUnion Ω) →
      ∀ b ∈ W, b ∈ D.verts → b ∈ (subtreeBelow Y e).biUnion Ω)

/-- [HKMM26b, Definition 2.10] (p.9): "For `t ∈ V(T)` we define `Γ(t) := β(t) ∪ ⋃{γ(e) : e ∼ t}`,
where `e ∼ t` if `e` is incident to `t` [...]. The *width* of `(T, β, γ)` is the smallest integer `w`
such that `|Γ(t)| ≤ w + 1` for all `t ∈ V(T)`. The *directed treewidth* of `D` is the smallest integer
`w` such that `D` has a directed tree-decomposition of width `w`."

Formalization: the width of a decomposition is `max_t |Γ(t)| - 1` (`decompWidth`, an integer; `T` has a
vertex, its root), and `dtwHKMM26b D` is the infimum in `ℤ` of the widths of the directed
tree-decompositions of `D` (`IsDirTreeDecompHKMM26b`). Every digraph has such a decomposition (one
node whose bag is `V(D)`), and all widths are at least `-1`, so the infimum is a minimum; for the
digraph without vertices it is `-1`. This is the directed treewidth of the questions of [HKMM26b,
Section 6]; the paper notes (line 10077) that it is at most `dtw` (`def:dtw`). -/
noncomputable def dtwHKMM26b (D : Digraph V) : ℤ :=
  sInf {k : ℤ | ∃ Y Θ Ω, IsDirTreeDecompHKMM26b D Y Θ Ω ∧ decompWidth Y Θ Ω = k}

/-- [HKMM26b, Definition 2.15] (p.13): "Let `D` be a digraph. Two linkages `𝓗` and `𝓥` in `D`
constitute an `(|𝓗|,|𝓥|)`-*web* `(𝓗,𝓥)` if every path in `𝓥` intersects every path in `𝓗`."

Formalization: `𝓗` and `𝓥` are linkages of `D` (`IsLinkage`), and every path of `𝓥` has a vertex in
common with every path of `𝓗` ("intersects": the paths, regarded as subgraphs, have a common
vertex). -/
def IsWebHKMM26b (D : Digraph V) (𝓗 𝓥 : Finset (List V)) : Prop :=
  IsLinkage D 𝓗 ∧ IsLinkage D 𝓥 ∧ ∀ Q ∈ 𝓥, ∀ P ∈ 𝓗, ∃ x ∈ Q, x ∈ P

/-- [HKMM26b, Section 2, "Paths and walks"] (p.7): "Given two walks `W_1 := (x_1, x_2, …, x_j)` and
`W_2 := (y_1, y_2, …, y_k)` with `end(W_1) = start(W_2)`, we make use of the concatenation notation for
sequences and write `W_1 · W_2` for the walk `W_3 := (x_1, x_2, …, x_j, y_2, y_3, …, y_k)`. We say that
`W_1 · W_2` is a decomposition of `W_3`. If `W_1` or `W_2` is an empty sequence, then the result of
`W_1 · W_2` is the other walk".

`IsDecompHKMM26b W W₁ W₂`: `W = W₁ · W₂` is a decomposition of `W` into two paths (non-empty
sequences) whose common vertex is the last vertex of `W₁` and the first vertex of `W₂`; `concat` is
the concatenation of Section 3.1 of the paper (`W₁ ++ W₂.tail`), which is the operation quoted.
Reading: the pieces of a decomposition "into paths" (Definition 4.7) are paths, hence non-empty; in a
`2`-horizontal web with `𝓗` and `𝓥` non-empty, the non-emptiness conditions of Definition 4.7 force
all pieces to be non-empty anyway. -/
def IsDecompHKMM26b (W W₁ W₂ : List V) : Prop :=
  W₁ ≠ [] ∧ W₂ ≠ [] ∧ W₁.getLast? = W₂.head? ∧ W = concat W₁ W₂

/-- [HKMM26b, Definition 4.7] (p.22), for `c = 2`: "Let `(𝓗,𝓥)` be a web. We say that `(𝓗,𝓥)` is a
`c`-*horizontal web* if every path `H_i ∈ 𝓗` can be decomposed into paths
`H_i = H_i^1 · H_i^2 · … · H_i^c` and every path `V_j ∈ 𝓥` can be decomposed into paths
`V_j = V_j^1 · V_j^2 · … · V_j^c` such that `V_j^x ∩ H_i ⊆ H_i^{c-x} ∪ H_i^{c-x+1}` and
`V_j^x ∩ H_i^{c-x+1} ≠ ∅` for all `1 ≤ x ≤ c`, where for simplicity we define `H_i^0` to be empty."

`IsTwoHorizontalWebHKMM26b D 𝓗 𝓥`: `(𝓗,𝓥)` is a web in `D` (`IsWebHKMM26b`), and there are
decompositions `H = h₁(H) · h₂(H)` of the paths `H ∈ 𝓗` and `V' = v₁(V') · v₂(V')` of the paths
`V' ∈ 𝓥` (`IsDecompHKMM26b`) such that, for all `H ∈ 𝓗` and `V' ∈ 𝓥`:
* (`x = 1`) `V'^1 ∩ H ⊆ H^1 ∪ H^2` and `V'^1 ∩ H^2 ≠ ∅`;
* (`x = 2`) `V'^2 ∩ H ⊆ H^0 ∪ H^1 = H^1` and `V'^2 ∩ H^1 ≠ ∅`.

Readings: one decomposition is chosen for each path, and the conditions hold for all pairs of paths
("every path ... can be decomposed ... such that ... for all `1 ≤ x ≤ c`"); the decompositions are
given by functions `h₁, h₂, v₁, v₂` on lists, of which only the values on the paths of the web
matter. Intersections and inclusions of paths are taken on vertex sets: for the arcs, the
inclusions follow from those of the vertices, since an arc of `H` whose two ends lie on the subpath
`H^1` is an arc of `H^1`. The first condition for `x = 1` always holds (every vertex of `H` lies on
`H^1` or `H^2`); it is stated as in the source. -/
def IsTwoHorizontalWebHKMM26b (D : Digraph V) (𝓗 𝓥 : Finset (List V)) : Prop :=
  IsWebHKMM26b D 𝓗 𝓥 ∧
  ∃ h₁ h₂ v₁ v₂ : List V → List V,
    (∀ P ∈ 𝓗, IsDecompHKMM26b P (h₁ P) (h₂ P)) ∧
    (∀ Q ∈ 𝓥, IsDecompHKMM26b Q (v₁ Q) (v₂ Q)) ∧
    ∀ P ∈ 𝓗, ∀ Q ∈ 𝓥,
      ((∀ x ∈ v₁ Q, x ∈ P → x ∈ h₁ P ∨ x ∈ h₂ P) ∧ (∃ x ∈ v₁ Q, x ∈ h₂ P)) ∧
      ((∀ x ∈ v₂ Q, x ∈ P → x ∈ h₁ P) ∧ (∃ x ∈ v₂ Q, x ∈ h₁ P))

/-- [HKMM26b, Definition 2.5] (weak minimality, p.8): "A linkage `𝓛` in a digraph `D` is *weakly
`k`-minimal* with respect to a subgraph `H` of `D` if for every `L_1 · e · L_2 ∈ 𝓛` with
`e ∈ E(𝓛) ∖ E(H)` there is a `V(L_1)`-`V(L_2)`-separator of size at most `k-1` in `(𝓛 ∪ H) - e`."

`IsWeaklyMinimalHKMM26b 𝓛 H k`: for every path `P ∈ 𝓛` and every split `P = L₁ ++ L₂` into a prefix
`L₁` ending at a vertex `u` and a suffix `L₂` starting at a vertex `v` (so that `P = L₁ · e · L₂` for the
arc `e = (u, v)` of `P`), if `(u, v)` is not an arc of `H`, there is a set `X` of vertices of the
digraph `𝓛 ∪ H` with `|X| ≤ k - 1` that separates `V(L₁)` from `V(L₂)` in `(𝓛 ∪ H) - e`.

Readings:
* `𝓛 ∪ H` is the union of the paths of `𝓛` and of `H` (HKMM26b, p.7: "we write `D(X)` to mean the
  digraph obtained by taking the union of all digraphs in `X`"), `(linkGraph 𝓛).union H`.
* `L_1 · e · L_2`, with the arc `e = (u, v)` read as the walk `(u, v)`, is the path `L_1 ++ L_2` when
  `L_1` ends at `u` and `L_2` starts at `v`. The source's convention for empty sequences would also
  allow `L_1` or `L_2` to be empty; for such a decomposition the separator condition is about the
  empty set `V(L_1)` or `V(L_2)`, and it holds for `k ≥ 1` (the empty set separates) while for `k = 0`
  the condition for the non-empty decomposition of the same arc already fails; so the two readings
  define the same notion.
* "size at most `k - 1`" is `|X| + 1 ≤ k`, without truncated subtraction: for `k = 0` no set
  qualifies, so a linkage is weakly `0`-minimal with respect to `H` exactly when all its arcs are arcs
  of `H`.
* The separator is a subset of the vertex set of the digraph in which it separates, as in the source
  ("A set `X ⊆ V(D)`"). -/
def IsWeaklyMinimalHKMM26b (𝓛 : Finset (List V)) (H : Digraph V) (k : ℕ) : Prop :=
  ∀ P ∈ 𝓛, ∀ L₁ L₂ : List V, P = L₁ ++ L₂ → ∀ u v : V, L₁.getLast? = some u →
    L₂.head? = some v → (u, v) ∉ H.arcs →
      ∃ X : Finset V, X ⊆ ((linkGraph 𝓛).union H).verts ∧ X.card + 1 ≤ k ∧
        IsSeparator (((linkGraph 𝓛).union H).deleteArc (u, v)) L₁.toFinset L₂.toFinset X

/-- [HKMM26b, Question 6.2] (p.43; `journal-final.tex` l.3273-3275): "Are there polynomials `h, v` such
that every 2-horizontal web `(𝓗, 𝓥)` where `𝓗` is weakly `c`-minimal with respect to `𝓥` with
`|𝓗| ≥ h(w, ℓ, c)` and `|𝓥| ≥ v(w, ℓ, c)` contains a cycle of well-linked sets of length `ℓ` and width
`w`?"

`HKMM26bQuestion62Yes`: the answer is "yes": there are polynomials `h, v` in three variables with
real coefficients such that, for all integers `w, ℓ, c ≥ 1`, every digraph `D` and every `2`-horizontal
web `(𝓗,𝓥)` in `D` (`IsTwoHorizontalWebHKMM26b`) such that `𝓗` is weakly `c`-minimal with respect to
`𝓥` (that is, to the subgraph `D(𝓥)`, `linkGraph 𝓥`) and `|𝓗| ≥ h(w,ℓ,c)`, `|𝓥| ≥ v(w,ℓ,c)`, the
union `D(𝓗 ∪ 𝓥)` of the web contains a cycle of well-linked sets of width `w` and length `ℓ`.

Readings:
* "Cycle of well-linked sets" is [HKMM26b, Definition 3.15], in the form `IsWLCycleMod` (the
  conditions of a path of well-linked sets for all `ℓ` clusters and all `ℓ` linkages, with indices
  modulo `ℓ`; lines 3576-3578 of the paper), which the paper shows to be equivalent to its own
  `def:wl-cycle` (`Paper.Statements.def_wl_cycle.equiv_source`). The web "contains" it: its clusters
  and linkages lie in `D(𝓗 ∪ 𝓥)`.
* Widths and lengths are positive (`w, ℓ ≥ 1`, the range of `def:wl-cycle`), and `c ≥ 1`: the
  definition of weak `c`-minimality asks for separators "of size at most `c - 1`", read here with
  `c ≥ 1` (weak `0`-minimality is defined, see `IsWeaklyMinimalHKMM26b`, but the reading does not change
  the truth value). (Here `c = 0` would only strengthen the hypothesis: a weakly `0`-minimal `𝓗` is weakly
  `1`-minimal.)
* The polynomials are evaluated at `(w, ℓ, c)` (variables `0, 1, 2` of `MvPolynomial (Fin 3) ℝ`) and
  compared with the orders `|𝓗|`, `|𝓥|` in `ℝ`. The coefficient ring does not matter (as for
  `HasPolynomialDGT`): the property is monotone in the thresholds.

Remark on the hypothesis at `c = 1`: no `2`-horizontal web with `|𝓗| ≥ 2` and `|𝓥| ≥ 3`, or with
`|𝓗| ≥ 3` and `|𝓥| ≥ 2`, has `𝓗` weakly `1`-minimal with respect to `𝓥`
(`Paper.Checks.no_weakly_one_minimal_web`, `Paper.Checks.no_weakly_one_minimal_web'`). So at `c = 1`
the hypothesis can hold only with `|𝓗| ≤ 1`, `|𝓥| ≤ 1` or `|𝓗| = |𝓥| = 2`, and it holds for no web
once `h(w,ℓ,1) ≥ 2` and `v(w,ℓ,1) ≥ 3`. For larger `c` the hypothesis on the web can hold: for every `k`,
the cylindrical grid of order `2k` contains a `2`-horizontal web with `|𝓗| = |𝓥| = k` and `𝓗` minimal
with respect to `𝓥` ([HKMM26b], Observation 6.1, p.42), hence weakly `k`-minimal (Observation 2.6, p.8),
hence weakly `c`-minimal for every `c ≥ k` (a separator of size at most `k - 1` has size at most
`c - 1`); these webs have `|𝓥| = k ≤ c`.

Degenerate truth: as a whole, this proposition holds vacuously. No `2`-horizontal web with `𝓗` weakly
`c`-minimal with respect to `𝓥` has `|𝓥| ≥ 2c` and `|𝓗| ≥ 8c` (an argument checked during the validation
and not formalized), so the polynomials `ph = 8c` and `pv = 2c` satisfy the
proposition with no web meeting its hypotheses. Since the polynomials may depend on `c`, as in the source's
question, the answer "yes" to Question 6.2 as literally stated needs no grid theorem.
With the results of the paper, Question 6.2 also has the answer "yes" by the route of the cited remark: by [HKMM26b,
Observation 6.3] (p.43) a `2`-horizontal web has a haven of order `min(|𝓗|, |𝓥|)`, hence directed
treewidth at least `min(|𝓗|, |𝓥|) - 1`, and Stages 1 and 2 of the paper give a cycle of well-linked
sets of width `w` and length `ℓ` with polynomial bounds. -/
def HKMM26bQuestion62Yes : Prop :=
  ∃ ph pv : MvPolynomial (Fin 3) ℝ, ∀ w ℓ c : ℕ, 1 ≤ w → 1 ≤ ℓ → 1 ≤ c →
    ∀ (V : Type) [DecidableEq V] (D : Digraph V) (𝓗 𝓥 : Finset (List V)),
      IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 → IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c →
      MvPolynomial.eval ![(w : ℝ), (ℓ : ℝ), (c : ℝ)] ph ≤ (𝓗.card : ℝ) →
      MvPolynomial.eval ![(w : ℝ), (ℓ : ℝ), (c : ℝ)] pv ≤ (𝓥.card : ℝ) →
        ∃ p : WLData V, IsWLCycleMod (linkGraph (𝓗 ∪ 𝓥)) p w ℓ

/-- [HKMM26b, Question 6.4] (p.43; `journal-final.tex` l.3304-3306): "Is there a polynomial `w` such
that every digraph `D` with `dtw(D) ≥ w(h, v, c)` contains a 2-horizontal web `(𝓗, 𝓥)` where `𝓗` is
weakly `c`-minimal with respect to `𝓥` with `|𝓗| ≥ h` and `|𝓥| ≥ v`?"

`HKMM26bQuestion64Yes`: the answer is "yes": there is a polynomial `w` in three variables with real
coefficients such that, for all integers `h, v ≥ 0` and `c ≥ 1`, every digraph `D` with
`dtw(D) ≥ w(h, v, c)` contains a `2`-horizontal web `(𝓗,𝓥)` (`IsTwoHorizontalWebHKMM26b`) such that
`𝓗` is weakly `c`-minimal with respect to `𝓥` (`linkGraph 𝓥`), `|𝓗| ≥ h` and `|𝓥| ≥ v`.

Readings:
* `dtw` is the directed treewidth of [HKMM26b, Definition 2.10] (`dtwHKMM26b`), compared in `ℝ` with
  the value of the polynomial at `(h, v, c)`.
* `c ≥ 1`: the definition of weak `c`-minimality asks for separators "of size at most `c - 1`", read
  here with `c ≥ 1` (weak `0`-minimality is defined, see `IsWeaklyMinimalHKMM26b`). At `c = 0` the question has the answer "no": a weakly `0`-minimal `𝓗` has all its
  arcs in `𝓥`, so every path of `𝓗` meets at most one path of `𝓥` (a path with an arc has all its
  vertices on the path of `𝓥` that contains its arcs, since consecutive arcs share a vertex and the
  paths of `𝓥` are disjoint; a trivial path is one vertex); hence no `2`-horizontal web
  with `|𝓗| ≥ 1` and `|𝓥| ≥ 2` is weakly `0`-minimal, while there are digraphs of arbitrarily large
  directed treewidth.
* For `h = 0` or `v = 0` the conditions on the sizes are void; they are included as the source states
  no range.

**This property is false**, already for `c = 1` (so the restriction `c ≥ 1` does not help):
`Paper.Checks.sec_intro_webs_q64_false` proves `¬ HKMM26bQuestion64Yes`. No `2`-horizontal web with
`|𝓗| ≥ 2` and `|𝓥| ≥ 3`, or with `|𝓗| ≥ 3` and `|𝓥| ≥ 2`, has `𝓗` weakly `1`-minimal with respect to
`𝓥` (`Paper.Checks.no_weakly_one_minimal_web`, `Paper.Checks.no_weakly_one_minimal_web'`): for `k = 1`
the separator must be empty, and a walk along `𝓥`, `𝓗` and `𝓥` always joins the two sides of a
suitable arc of a path of `𝓗` (proof in `Paper.Checks`). But the bidirected complete digraph on `n`
vertices has `dtwHKMM26b ≥ n - 1` (`Paper.Checks.dtwHKMM26b_completeDigraph_ge`), so the case
`(h, v, c) = (2, 3, 1)` fails for every polynomial `w`. The source's own constructions give weak
`|𝓗|`-minimality ([HKMM26b], Observation 2.6, p.8: a minimal linkage `𝓛` "is weakly `|𝓛|`-minimal";
Observation 6.1, p.42, for the cylindrical grid), but the question states no restriction on `c`. The
definition keeps the question as the source states it.

This unrestricted form is not a claim of the paper: the paper (lines 328-329) restricts its answer to
Question 6.4 to the case `c ≥ h`, which is `HKMM26bQuestion64YesRestricted` (the claim
`Paper.Statements.sec_intro.webs_questions.q64`). The refutation shows why a restriction is needed:
the failing case `(h, v, c) = (2, 3, 1)` has `c < h`. -/
def HKMM26bQuestion64Yes : Prop :=
  ∃ pw : MvPolynomial (Fin 3) ℝ, ∀ h v c : ℕ, 1 ≤ c →
    ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      MvPolynomial.eval ![(h : ℝ), (v : ℝ), (c : ℝ)] pw ≤ (dtwHKMM26b D : ℝ) →
        ∃ 𝓗 𝓥 : Finset (List V), IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 ∧
          IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c ∧ h ≤ 𝓗.card ∧ v ≤ 𝓥.card

/-- Lines 328-329 (`sec:intro`), [HKMM26b, Question 6.4] restricted to the case `c ≥ h`. The paper:
"By a remark of [HKMM26b, Section 6], `thm:grid-main` also answers their questions 6.2 and 6.4 on
webs positively, where we restrict the answer to Question 6.4 to the case `c ≥ h`. This question asks
for a web with at least `h` horizontal paths, which form a weakly `c`-minimal linkage with respect to
its vertical paths (see [HKMM26b, Definition 2.5])." The question ([HKMM26b], p.43;
`journal-final.tex` l.3304-3306): "Is there a polynomial `w` such that every digraph `D` with
`dtw(D) ≥ w(h, v, c)` contains a 2-horizontal web `(𝓗, 𝓥)` where `𝓗` is weakly `c`-minimal with
respect to `𝓥` with `|𝓗| ≥ h` and `|𝓥| ≥ v`?"

`HKMM26bQuestion64YesRestricted`: the answer to Question 6.4 in the case `c ≥ h` is "yes": there is a
polynomial `w` in three variables with real coefficients such that, for all integers `h, v, c ≥ 0` with
`c ≥ h`, every digraph `D` with `dtw(D) ≥ w(h, v, c)` contains a `2`-horizontal web `(𝓗,𝓥)`
(`IsTwoHorizontalWebHKMM26b`) such that `𝓗` is weakly `c`-minimal with respect to `𝓥` (`linkGraph 𝓥`),
`|𝓗| ≥ h` and `|𝓥| ≥ v`. This is `HKMM26bQuestion64Yes` with its hypothesis `c ≥ 1` replaced by
`c ≥ h`; the notions are the same. The two ranges differ only in the triples with `c = h = 0`, which
are in this range and not in that of `HKMM26bQuestion64Yes`, and in the triples with `1 ≤ c < h`,
which are in that range and not in this one.

Readings:
* "We restrict the answer to Question 6.4 to the case `c ≥ h`": the quantifiers of the question are
  kept (one polynomial `w` for all triples `(h, v, c)`), and the triples range only over those with
  `c ≥ h`. The polynomial may still depend on all three variables.
* The second sentence (line 329) paraphrases the question and leaves out two of its conditions: that
  the web is `2`-horizontal and that `|𝓥| ≥ v`. The claim is that the question is answered, so the
  question is formalized as the source states it; the paraphrase is read as an incomplete description of
  the same question, not as another question. "With respect to its vertical paths" is with respect to
  the subgraph `D(𝓥)` (`linkGraph 𝓥`), as in the question; "Definition 2.5" is the definition of weak
  minimality of [HKMM26b] (`IsWeaklyMinimalHKMM26b`).
* The range of `c` is the one the paper states: every `c ≥ h`, with no other lower bound, so that
  `c = h = 0` is included. Weak `0`-minimality has the meaning that `IsWeaklyMinimalHKMM26b` gives it
  (no set has "size at most `-1`", so a linkage is weakly `0`-minimal with respect to `H` exactly when
  all its arcs are arcs of `H`); with `h = 0` the empty `𝓗` qualifies, vacuously. (For
  `HKMM26bQuestion64Yes` the range `c ≥ 1` is kept; see its docstring.)
* `dtw` is the directed treewidth of [HKMM26b, Definition 2.10] (`dtwHKMM26b`), compared in `ℝ` with
  the value of the polynomial at `(h, v, c)`; `h, v ≥ 0`, as in `HKMM26bQuestion64Yes`. "Positively"
  means that the answer is "yes".

The restriction excludes the refutation of the unrestricted question
(`Paper.Checks.sec_intro_webs_q64_false`, at `(h, v, c) = (2, 3, 1)`). The paper states this restricted
answer (line 328) and argues for it in the cylindrical grid at line 330 (the web of [HKMM26b,
Observation 6.1] with `h` of its horizontal paths); [HKMM26b] states it nowhere. The implication from a
polynomial bound for the Directed Grid Theorem is the claim
`Paper.Statements.sec_intro.webs_questions.q64_remark`. -/
def HKMM26bQuestion64YesRestricted : Prop :=
  ∃ pw : MvPolynomial (Fin 3) ℝ, ∀ h v c : ℕ, h ≤ c →
    ∀ (V : Type) [DecidableEq V] (D : Digraph V),
      MvPolynomial.eval ![(h : ℝ), (v : ℝ), (c : ℝ)] pw ≤ (dtwHKMM26b D : ℝ) →
        ∃ 𝓗 𝓥 : Finset (List V), IsTwoHorizontalWebHKMM26b D 𝓗 𝓥 ∧
          IsWeaklyMinimalHKMM26b 𝓗 (linkGraph 𝓥) c ∧ h ≤ 𝓗.card ∧ v ≤ 𝓥.card

/-! ### The web of [HKMM26b, Observation 6.1] (line 330)

Line 330: "If we keep only `h` horizontal paths of the web that they construct in a cylindrical
grid [HKMM26b, Observation 6.1], then these paths form a minimal linkage with respect to the
vertical paths, which is weakly `h`-minimal by [HKMM26b, Observation 2.6]." The web is the one
constructed in the proof of [HKMM26b, Observation 6.1]; it is defined below in the cylindrical grid
`G_{2k}` (`cylGrid (2 * k)`) of order `2k`, with `v_{i,j} = (i, j)` for the level `i ∈ [2k]` (the cycle
`C_i`) and the position `j ∈ [4k]` (the path `P_j`). The minimality of [HKMM26b, Definition 2.4] is the
paper's `def:minimal` (`IsMinimalWrt`): the two definitions have the same wording (see the docstring of
`Paper.Statements.sec_intro.webs_questions.obs61`), so the paper's notion is used. -/

/-- [HKMM26b, Observation 6.1] (M. Hatzel, S. Kreutzer, M. G. Milani, I. Muzi, arXiv:2602.11716v1,
Section 6, printed page 42; LaTeX source
`journal-final.tex` l.3247-3267), cited at line 330 for its construction. Verbatim:

"**Observation 6.1.** Every cylindrical grid of order `2k` contains a 2-horizontal web `(𝓗, 𝓥)` where
`𝓗` is minimal with respect to `𝓥` and `|𝓗| = k = |𝓥|`.

*Proof.* Let `C_1, C_2, …, C_{2k}` be the cycles and let `P_1, P_2, …, P_{4k}` be the paths of a
cylindrical grid of order `2k`. Let `𝓗 = {P_1, P_3, …, P_{2k-1}}` and let `𝓗_1 · 𝓗_2 = 𝓗` such that
`𝓗_2` contains the subpaths of `𝓗` intersecting `C_1, C_2, …, C_k` and `𝓗_1` contains the subpaths
of `𝓗` intersecting `C_{k+1}, C_{k+2}, …, C_{2k}`. Let `𝓥_1` be the subpaths of `C_1, C_2, …, C_k`
from `V(P_1)` to `V(P_{2k})`. Note that `𝓥_1` intersects all paths of `𝓗_2`. Construct `𝓥_2` as
follows. Let `𝓡` be the linkage from `End(𝓥_1)` to `⋃_{i=k+1}^{2k} V(C_i) ∩ V(P_{4k})`. This linkage
exists since we can use each of the `k` paths `P_{2k}, P_{2k+2}, …, P_{4k-2}` in order to reroute one
path from a vertex of `C_1, C_2, …, C_k` to a vertex of `C_{k+1}, C_{k+2}, …, C_{2k}`. We construct
`𝓥_2` by first taking `𝓡` and then the subpaths of `C_{k+1}, C_{k+2}, …, C_{2k}` from `P_{4k-2}` to
`P_{2k-1}`. Note that `𝓥_2` intersects all paths of `𝓗_1` without intersecting any path of `𝓗_2`.
Let `𝓥 = 𝓥_1 · 𝓥_2`. Hence, `(𝓗, 𝓥)` is a 2-horizontal web where `𝓗` is minimal with respect to
`𝓥`. Further, `|𝓗| = |𝓥| = k`."

`obs61Hor k t`, for `t ∈ [k]`: the `t`-th horizontal path of this web, the path `P_{2t}` of `G_{2k}`,
from `v_{2k,2t}` down to `v_{1,2t}`: `(2k, 2t), (2k-1, 2t), …, (1, 2t)`.

Readings of the construction (fixed from the source's text and its Figure 11):
* The grid is the paper's `G_{2k}`. The cylindrical grids of [HKMM26b, Definition 2.11] (p.10) have the
  orientation of the paper's `def:cyl-grid`: "if `i` is odd, then the cycles `C_1, C_2, …, C_k` occur
  on `P_i` in this order and, if `i` is even, then the cycles occur in the reverse order"; the paths
  appear on each cycle in the order `P_1, P_2, …`. All cylindrical grids of order `2k` are isomorphic
  to `G_{2k}` (l.3995-3998 of the paper).
* With this orientation, the text of the proof is inconsistent: the odd paths `P_1, P_3, …` meet
  `C_1, …, C_{2k}` in this order, so the part on `C_{k+1}, …, C_{2k}` that the text calls `𝓗_1` comes
  last on them, although `𝓗 = 𝓗_1 · 𝓗_2`; the paths `P_{2k}, P_{2k+2}, …, P_{4k-2}` of `𝓡`, being even,
  run from `C_{2k}` down to `C_1`, not up from `C_1, …, C_k` to `C_{k+1}, …, C_{2k}`; and `𝓡` ends on
  `P_{4k}`, so that `𝓥_2` continues "from `P_{4k-2}`" only if this is read as `P_{4k}`. Figure 11 of
  the source draws a consistent web without labels. The text becomes consistent if every path index
  is shifted by `+1` (modulo `4k`), the cycles keeping their numbers, which is the reading
  formalized: `𝓗 = {P_2, P_4, …, P_{2k}}`, `𝓗_1` the part on `C_{k+1}, …, C_{2k}` (first on these
  paths) and `𝓗_2` the part on `C_1, …, C_k`; `𝓥_1` runs on `C_p` from `P_2` to `P_{2k+1}`
  (`p ∈ [k]`); `𝓡` climbs on the odd paths `P_{2k+1}, P_{2k+3}, …, P_{4k-1}` and ends on
  `P_{4k+1} = P_1`; `𝓥_2` continues on `C_{k+p}` from `P_1` to `P_{2k}`. The other consistent repair,
  reversing the numbering of the cycles and keeping the path indices, gives a web that the automorphism
  `v_{i,j} ↦ v_{2k+1-i,j+1}` (positions modulo `4k`) of `G_{2k}` maps onto this one, so the two readings
  give the same claims. -/
def obs61Hor (k t : ℕ) : List (ℕ × ℕ) := (List.range' 0 (2 * k)).map fun s => (2 * k - s, 2 * t)

/-- [HKMM26b, Observation 6.1], the construction of its proof (quoted in the docstring of `obs61Hor`,
with the readings of the path indices): `obs61Ver k p`, for `p ∈ [k]`, is the `p`-th vertical path of
the web in `G_{2k}`. With `j_p = 4k + 1 - 2p` (an odd position, `2k + 1 ≤ j_p ≤ 4k - 1`), it is
* `(p, 2), (p, 3), …, (p, j_p)`: along the cycle `C_p` from `P_2` to `P_{j_p}`;
* `(p + 1, j_p), …, (k + p, j_p)`: up the odd path `P_{j_p}` to the cycle `C_{k+p}`;
* `(k + p, j_p + 1), …, (k + p, 4k)`, then `(k + p, 1), …, (k + p, 2k)`: along `C_{k+p}` through the arc
  `v_{k+p,4k} v_{k+p,1}`, to `P_{2k}`.
In the source's terms (with the path indices shifted by `+1`), the path of `𝓥_1` on `C_p` is the part
from `P_2` to `P_{2k+1}`, the path of `𝓡` that starts at its end runs on `C_p` to `P_{j_p}`, climbs
`P_{j_p}` and runs on `C_{k+p}` to `P_1`, and `𝓥_2` continues on `C_{k+p}` from `P_1` to `P_{2k}`.

Reading: the source does not say which path of `𝓡` uses which of the climbing paths ("we can use each
of the `k` paths ... in order to reroute one path"). The staircase pairing `C_p → P_{4k+1-2p} → C_{k+p}`
is taken: with one climbing path for each path of `𝓡`, it is the pairing for which the vertical paths
are pairwise disjoint (if the path that starts on `C_p` left its cycle at a position before that of the
path that starts on `C_q`, `q > p`, its climb would meet the part of the latter on `C_q`; similarly, the
paths must arrive on the upper cycles in the same order). The value for `p ∉ [k]` is not used. -/
def obs61Ver (k p : ℕ) : List (ℕ × ℕ) :=
  (List.range' 2 (4 * k - 2 * p)).map (fun j => (p, j)) ++
    (List.range' (p + 1) k).map (fun i => (i, 4 * k + 1 - 2 * p)) ++
    (List.range' (4 * k + 2 - 2 * p) (2 * p - 1)).map (fun j => (k + p, j)) ++
    (List.range' 1 (2 * k)).map (fun j => (k + p, j))

/-- [HKMM26b, Observation 6.1]: the set `𝓗` of the `k` horizontal paths `obs61Hor k t`, `t ∈ [k]`, of
the web constructed in its proof (see `obs61Hor`), in `G_{2k}`. -/
def obs61H (k : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.Icc 1 k).image (obs61Hor k)

/-- [HKMM26b, Observation 6.1]: the set `𝓥` of the `k` vertical paths `obs61Ver k p`, `p ∈ [k]`, of the
web constructed in its proof (see `obs61Ver`), in `G_{2k}`. -/
def obs61V (k : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.Icc 1 k).image (obs61Ver k)

end Paper.Defs
