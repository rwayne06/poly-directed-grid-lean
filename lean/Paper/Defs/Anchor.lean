import Paper.Defs.WellLinked
import Paper.Defs.PrelimWL

/-!
# Anchored linkages and the setting of the return lemma (Section 7, `sec:anchor`, main.tex lines
5317-5434)

Lines 5325-5327: "Throughout, let `A` be a fixed linked set of `D` (see `def:linked`). Anchoring, which
we define in `def:anchored`, always refers to `A`. We remark that the interfaces `A(S)` and `B(S)` of a
cluster `S` of a path of well-linked sets (see `def:wl-path`) have nothing to do with `A`."

In Lean the fixed set `A` is an explicit argument of `IsAnchored`; the standing assumption that `A` is a
linked set of `D` (with `A ⊆ V(D)`, from `def:linked`: "Let `X, Y ⊆ V(D)`") is a hypothesis of every
statement of Section 7 (`Paper.Statements.Anchor`), not part of the notion "anchored".

This file also contains notions that the paper uses in Section 7 and that the upstream files do not
provide: the counts "`Q` meets `k` paths of `𝓡`" and "`k` paths of `𝓨` meet `X`", and the sets `A₁`, `A₂`
of the proof of `lem:return`. The consistent restrictions of `rem:restrict` are
`Paper.Defs.IsConsistentRestriction` (`Paper.Defs.PrelimWL`).
-/

namespace Paper.Defs

variable {V : Type} [DecidableEq V]

/-- `def:anchored` (lines 5330-5331), the heads: "pairwise disjoint paths, one from a vertex of `A` to
each start of `𝓡` ... For `v ∈ st(𝓡)`, the path of the first kind that ends at `v` is called the head at
`v`".

Formalization: `IsHeadFamily D A R head` says that for every start `v ∈ st(𝓡)`, `head v` is a path of
`D` that starts at a vertex of `A` and ends at `v`, and that the heads at distinct starts have no common
vertex ("pairwise disjoint"; disjointness is vertex-disjointness, Section 3.1). Readings: the heads are
paths of the ambient digraph `D`; trivial paths are allowed (property (H2) uses them); there is exactly
one head per start ("one ... to each start", "the path of the first kind that ends at `v`"), which is
why the heads are given as a function of the start. Only the values of `head` on `st(𝓡)` matter. -/
def IsHeadFamily (D : Digraph V) (A : Finset V) (R : Finset (List V)) (head : V → List V) : Prop :=
  (∀ v ∈ starts R, IsPath D (head v) ∧ (∃ a ∈ A, StartsAt (head v) a) ∧ EndsAt (head v) v) ∧
  ∀ u ∈ starts R, ∀ v ∈ starts R, u ≠ v → Disjoint (head u).toFinset (head v).toFinset

/-- `def:anchored` (lines 5330-5331), the tails: "pairwise disjoint paths, one from each end of `𝓡` to a
vertex of `A`. ... for `v ∈ en(𝓡)`, the path of the second kind that starts at `v` is called the tail at
`v`".

Formalization: as for `IsHeadFamily`, with `tail v` a path of `D` from `v` to a vertex of `A`, for every
end `v ∈ en(𝓡)`, and tails at distinct ends vertex-disjoint. -/
def IsTailFamily (D : Digraph V) (A : Finset V) (R : Finset (List V)) (tail : V → List V) : Prop :=
  (∀ v ∈ ends R, IsPath D (tail v) ∧ StartsAt (tail v) v ∧ ∃ a ∈ A, EndsAt (tail v) a) ∧
  ∀ u ∈ ends R, ∀ v ∈ ends R, u ≠ v → Disjoint (tail u).toFinset (tail v).toFinset

/-- `def:anchored` (lines 5329-5333): "We say that a linkage `𝓡` is anchored if there are pairwise
disjoint paths, one from a vertex of `A` to each start of `𝓡`, and pairwise disjoint paths, one from each
end of `𝓡` to a vertex of `A`. For `v ∈ st(𝓡)`, the path of the first kind that ends at `v` is called the
head at `v`, and for `v ∈ en(𝓡)`, the path of the second kind that starts at `v` is called the tail at
`v`. Apart from these two disjointness conditions, nothing is assumed about how the heads, the tails, and
the paths of `𝓡` meet each other."

Formalization: `IsAnchored D A R` says that `R` is a linkage of `D` ("a linkage `𝓡`"), that it has a
family of heads (`IsHeadFamily`) and that it has a family of tails (`IsTailFamily`). Anchoring refers to
the set `A` (line 5326); that `A` is a linked set of `D` is the standing assumption of Section 7 and is
not used by the notion itself. No condition relates the heads, the tails and the paths of `R` (line
5332). The empty linkage is anchored. -/
def IsAnchored (D : Digraph V) (A : Finset V) (R : Finset (List V)) : Prop :=
  IsLinkage D R ∧ (∃ head, IsHeadFamily D A R head) ∧ ∃ tail, IsTailFamily D A R tail

/-- "`Q` meets `k` paths of `𝓡`" (lines 5412, 5574-5576, 5823; "meet" means having a common
vertex, Section 3.1): `meetCount Q R` is the number of paths of `R` that have a common vertex with the
path (or list of vertices) `Q`. -/
def meetCount (Q : List V) (R : Finset (List V)) : ℕ :=
  (R.filter (fun R' => ∃ v ∈ Q, v ∈ R')).card

/-- "`k` paths of `𝓨` meet `X`" (`lem:return`, line 5355: "at least `W` paths of `𝓨` meet `A(S₁)`"):
`meetSetCount X Y` is the number of paths of `Y` that contain a vertex of the vertex set `X`. -/
def meetSetCount (X : Finset V) (Y : Finset (List V)) : ℕ :=
  (Y.filter (fun Q => ∃ v ∈ Q, v ∈ X)).card

/-- The hypotheses of `lem:return` (lines 5353-5357), together with the standing assumption of Section 7
(line 5325): "Throughout, let `A` be a fixed linked set of `D`. ... Let `w ≥ 1` be an integer, and let
`W = 4w`. Let `S₁,…,S_m`, with `m ≥ 3`, be the clusters and `𝓟₁,…,𝓟_{m-1}` the linkages of a path of
well-linked sets of width `W` in `D`. Let `𝓨` be an anchored linkage (see `def:anchored`) such that at
least `W` paths of `𝓨` meet `A(S₁)` and at least `W` paths of `𝓨` meet `B(S_m)`."

Formalization: `A ⊆ V(D)` and `A` is a linked set of `D` (`def:linked`); `1 ≤ w`; `3 ≤ m`; `p` is a
path of well-linked sets of width `4w` in `D` with clusters `p.S 1, …, p.S m` and linkages
`p.P 1, …, p.P (m-1)` (`IsWLPath D p (4 * w) 1 m`); `Y` is an anchored linkage; at least `4w` paths of
`Y` contain a vertex of `A(S₁)`, and at least `4w` paths of `Y` contain a vertex of `B(S_m)`. The
sentence "Nothing is assumed about how `𝓨`, its heads, and its tails meet the path of well-linked sets"
(line 5357) adds no hypothesis. -/
def IsReturnSetting (D : Digraph V) (A : Finset V) (w m : ℕ) (p : WLData V)
    (Y : Finset (List V)) : Prop :=
  A ⊆ D.verts ∧ IsLinkedSet D A ∧ 1 ≤ w ∧ 3 ≤ m ∧ IsWLPath D p (4 * w) 1 m ∧ IsAnchored D A Y ∧
  4 * w ≤ meetSetCount (p.A 1) Y ∧ 4 * w ≤ meetSetCount (p.B m) Y

/-- The sets `A₁` and `A₂` of the proof of `lem:return` (lines 5382, 5384): `reachableFromIn D Z U A` is
the set of the vertices of `A` that are reachable from `U` in `D - Z` ("the set `A₁` of the vertices of
`A` that are reachable from `U` in `D-Z`"), that is, the vertices `a ∈ A` such that `D - Z` contains a
path from a vertex of `U` to `a`. -/
noncomputable def reachableFromIn (D : Digraph V) (Z U A : Finset V) : Finset V :=
  open Classical in A.filter (fun a => ∃ u ∈ U, Reachable (D.deleteVerts Z) u a)

/-- The set `A₂` of the proof of `lem:return` (line 5384): "a set `A₂` of ... vertices of `A` from which
`V` is reachable in `D-Z`". `reachingIn D Z X A` is the set of the vertices `a ∈ A` such that `D - Z`
contains a path from `a` to a vertex of `X`. -/
noncomputable def reachingIn (D : Digraph V) (Z X A : Finset V) : Finset V :=
  open Classical in A.filter (fun a => ∃ x ∈ X, Reachable (D.deleteVerts Z) a x)

end Paper.Defs
