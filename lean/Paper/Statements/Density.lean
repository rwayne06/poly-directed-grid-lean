import Paper.Defs.Density

/-!
# Statements of Section 6, the density theorem (`sec:density`, `main.tex` lines 4815-5316)

One `def … : Prop` for each claim of the section: the parameter facts after `eq:dense-params`, the
items of `rem:dense-D`, `thm:density` and the steps of its proof, `cor:timed-dense` and the steps of
its proof, the caption claims of `fig:residual-clock`, `obs:dens-rows`, and `cor:acyclic` and the
steps of its proof.

Conventions (see `Paper.Defs.Density`): the parameters are real-valued functions of `(w₀, L, δ)`;
`w₀ ≥ 1` and `L ≥ 3` are natural numbers; `δ` is real with `IsDensDelta δ` (`δ > 0`, `1/δ ∈ ℤ`).
Rows are `T`, columns `C` (the paper's `𝓥`), as finite sets of lists. A path of well-linked sets "of
length `L-2`" has clusters `S₁, …, S_{L-1}` (indices `1, …, L-1` of a `WLData`).
The steps of the proof of `thm:density` after the choice of the slots are stated for the data
`S : thm_density.Setup V` with `S.Valid` (the hypotheses of the theorem, `Kn = K`, the slots chosen
as in the proof, and the exceptional sets of (G3)).
-/

namespace Paper.Statements

open Paper.Defs

/-! ## Parameters (lines 4829-4860) -/

/-- `eq:dense-params`, `eq:gamma` and line 4843: "`ν = ε/K = 1/(2^9 L^2 a^2)`,
`h₁ = 2^{11} w₀ L^2/ν^2 = 2^{29} w₀ L^6 a^4`, `n_* = 16 w₀ h₁/ν = 2^{42} w₀^2 L^8 a^6`,
`h_M = 8 w₀ n_*/ν = 2^{54} w₀^3 L^{10} a^8`, ... `γ = 32K/ν = 2^{23} L^4 a^3`. The closed forms follow
from `1/ν = K/ε = 2^9 L^2 a^2`."

The parameters are defined by their first expressions (`densNu`, `densH1`, ...); this claim states
the closed forms and the identity `1/ν = K/ε = 2^9 L^2 a^2`, for every `(w₀, L, δ)` with `w₀ ≥ 1`,
`L ≥ 3`, `δ > 0`, `1/δ ∈ ℤ` ("which hold for every `(w₀,L,δ)` as above", line 4844). -/
def eq_dense_params.closed_forms : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    1 / densNu w0 L δ = densK w0 L δ / densEps w0 L δ ∧
    densK w0 L δ / densEps w0 L δ = 2 ^ 9 * (L : ℝ) ^ 2 * densA w0 L δ ^ 2 ∧
    densNu w0 L δ = 1 / (2 ^ 9 * (L : ℝ) ^ 2 * densA w0 L δ ^ 2) ∧
    densH1 w0 L δ = 2 ^ 29 * (w0 : ℝ) * (L : ℝ) ^ 6 * densA w0 L δ ^ 4 ∧
    densNStar w0 L δ = 2 ^ 42 * (w0 : ℝ) ^ 2 * (L : ℝ) ^ 8 * densA w0 L δ ^ 6 ∧
    densHM w0 L δ = 2 ^ 54 * (w0 : ℝ) ^ 3 * (L : ℝ) ^ 10 * densA w0 L δ ^ 8 ∧
    densGamma w0 L δ = 2 ^ 23 * (L : ℝ) ^ 4 * densA w0 L δ ^ 3

/-- Lines 4844-4845: "We use the following facts, which hold for every `(w₀,L,δ)` as above. Since
`4/δ` and `2^{11} w₀ L` are integers, so is `a`, and `a ≥ 2^{11} w₀ L`." -/
def sec_density.a_integer : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    (∃ n : ℤ, densA w0 L δ = n) ∧ 2 ^ 11 * (w0 : ℝ) * L ≤ densA w0 L δ

/-- Line 4846: "Hence, by their closed forms, `K`, `1/ν`, `h₁`, `n_*`, `h_M`, and `γ` are positive
integers, and `0 < ν ≤ 1`." "Positive integer" is formalized as "equal to a positive natural
number". -/
def sec_density.params_pos_int : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    (∃ n : ℕ, 0 < n ∧ densK w0 L δ = n) ∧ (∃ n : ℕ, 0 < n ∧ 1 / densNu w0 L δ = n) ∧
    (∃ n : ℕ, 0 < n ∧ densH1 w0 L δ = n) ∧ (∃ n : ℕ, 0 < n ∧ densNStar w0 L δ = n) ∧
    (∃ n : ℕ, 0 < n ∧ densHM w0 L δ = n) ∧ (∃ n : ℕ, 0 < n ∧ densGamma w0 L δ = n) ∧
    0 < densNu w0 L δ ∧ densNu w0 L δ ≤ 1

/-- Line 4847: "These numbers are polynomially bounded in `w₀`, `L`, and `1/δ`, since
`a ≤ 4/δ + 2^{11} w₀ L`."

Reading: "polynomially bounded" is made explicit as what the sentence proves: `a ≤ B` with
`B = 4/δ + 2^{11} w₀ L` (a polynomial in `w₀`, `L`, `1/δ`), and each of `K`, `1/ν`, `h₁`, `n_*`, `h_M`,
`γ` is at most its closed form with `a` replaced by `B`. -/
def sec_density.params_poly : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    densA w0 L δ ≤ 4 / δ + 2 ^ 11 * (w0 : ℝ) * L ∧
    densK w0 L δ ≤ 2 ^ 9 * (L : ℝ) ^ 2 * (4 / δ + 2 ^ 11 * (w0 : ℝ) * L) ∧
    1 / densNu w0 L δ ≤ 2 ^ 9 * (L : ℝ) ^ 2 * (4 / δ + 2 ^ 11 * (w0 : ℝ) * L) ^ 2 ∧
    densH1 w0 L δ ≤ 2 ^ 29 * (w0 : ℝ) * (L : ℝ) ^ 6 * (4 / δ + 2 ^ 11 * (w0 : ℝ) * L) ^ 4 ∧
    densNStar w0 L δ ≤ 2 ^ 42 * (w0 : ℝ) ^ 2 * (L : ℝ) ^ 8 * (4 / δ + 2 ^ 11 * (w0 : ℝ) * L) ^ 6 ∧
    densHM w0 L δ ≤ 2 ^ 54 * (w0 : ℝ) ^ 3 * (L : ℝ) ^ 10 * (4 / δ + 2 ^ 11 * (w0 : ℝ) * L) ^ 8 ∧
    densGamma w0 L δ ≤ 2 ^ 23 * (L : ℝ) ^ 4 * (4 / δ + 2 ^ 11 * (w0 : ℝ) * L) ^ 3

/-- Line 4848: "Moreover, since `a ≥ 4/δ`, we have `ε ≤ δ/4`." -/
def sec_density.eps_le_delta : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ → densEps w0 L δ ≤ δ / 4

/-- Line 4849: "We also have `160ε ≤ 160/(2^{11} w₀ L) ≤ 1/(8 w₀ L) = ρ`." -/
def sec_density.eps_le_rho : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    160 * densEps w0 L δ ≤ 160 / (2 ^ 11 * (w0 : ℝ) * L) ∧
    160 / (2 ^ 11 * (w0 : ℝ) * L) ≤ 1 / (8 * (w0 : ℝ) * L) ∧
    1 / (8 * (w0 : ℝ) * L) = densRho w0 L

/-- Line 4850: "Finally, `Kε = 2^9 L^2` and `Kν = ε`." -/
def sec_density.K_eps_nu : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    densK w0 L δ * densEps w0 L δ = 2 ^ 9 * (L : ℝ) ^ 2 ∧ densK w0 L δ * densNu w0 L δ = densEps w0 L δ

/-- `eq:nstar` (lines 4851-4854): "By comparing monomials, and since `n_* = (16w₀/ν)h₁`, we obtain
`w₀ ≤ K`, `4h₁ ≤ n_*`, `4w₀ ≤ n_*`." -/
def eq_nstar : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
    (w0 : ℝ) ≤ densK w0 L δ ∧ 4 * densH1 w0 L δ ≤ densNStar w0 L δ ∧ 4 * (w0 : ℝ) ≤ densNStar w0 L δ

/-- Line 4860: "By the facts above, applied to `(w',L,δ')`, the numbers `a(w',δ')`, `1/ν(w',δ')`,
`n_*(w',δ')`, `h_M(w',δ')`, and `γ(w',δ')` are positive integers that are polynomially bounded in
`w'`, `L`, and `1/δ'`."

Here `w' ≥ 1` is an integer and `δ' > 0` with `1/δ'` an integer (line 4857); `L ≥ 3` is the integer
"fixed by the context" (the standing hypothesis of the section). The parameters at `(w', L, δ')` are
`densA w' L δ'`, etc. "Polynomially bounded" is made explicit as in `sec_density.params_poly`, with
`B' = 4/δ' + 2^{11} w' L`. -/
def sec_density.params_at_facts : Prop :=
  ∀ (w' L : ℕ) (δ' : ℝ), 1 ≤ w' → 3 ≤ L → IsDensDelta δ' →
    (∃ n : ℕ, 0 < n ∧ densA w' L δ' = n) ∧ (∃ n : ℕ, 0 < n ∧ 1 / densNu w' L δ' = n) ∧
    (∃ n : ℕ, 0 < n ∧ densNStar w' L δ' = n) ∧ (∃ n : ℕ, 0 < n ∧ densHM w' L δ' = n) ∧
    (∃ n : ℕ, 0 < n ∧ densGamma w' L δ' = n) ∧
    densA w' L δ' ≤ 4 / δ' + 2 ^ 11 * (w' : ℝ) * L ∧
    1 / densNu w' L δ' ≤ 2 ^ 9 * (L : ℝ) ^ 2 * (4 / δ' + 2 ^ 11 * (w' : ℝ) * L) ^ 2 ∧
    densNStar w' L δ' ≤ 2 ^ 42 * (w' : ℝ) ^ 2 * (L : ℝ) ^ 8 * (4 / δ' + 2 ^ 11 * (w' : ℝ) * L) ^ 6 ∧
    densHM w' L δ' ≤ 2 ^ 54 * (w' : ℝ) ^ 3 * (L : ℝ) ^ 10 * (4 / δ' + 2 ^ 11 * (w' : ℝ) * L) ^ 8 ∧
    densGamma w' L δ' ≤ 2 ^ 23 * (L : ℝ) ^ 4 * (4 / δ' + 2 ^ 11 * (w' : ℝ) * L) ^ 3

/-! ## `rem:dense-D` (lines 4879-4899) -/

/-- `rem:dense-D`(a) (`item:dense-superset`), proof of the item, lines 4881-4884: "Suppose that (D1)
holds for a linkage `𝓧`, and let `𝓧' ⊇ 𝓧` be a linkage. Since the paths of `𝓧'` are disjoint, the
`w` paths named in (D1) for `A(S₁)` meet `A(S₁)` in `w` distinct vertices. As `|A(S₁)| = w`, these
vertices form `A(S₁)`, and so these paths are exactly the paths of `𝓧'` that meet `A(S₁)`. The same
holds for `B(S_p)`."

Formalization: for a path of well-linked sets `p` of width `w` with clusters `S_a, …, S_b` (in some
digraph `F`) and linkages `X ⊆ X'` of a digraph `G`, every set `X₁ ⊆ X` of `w` paths each with exactly
one vertex in `A(S_a)` (paths named in (D1)) is the set of the paths of `X'` meeting `A(S_a)`; and the
same for `B(S_b)`. -/
def item_dense_superset.named_paths : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V) (p : WLData V) (w a b : ℕ)
    (X X' : Finset (List V)),
    IsWLPath F p w a b → IsLinkage G X → IsLinkage G X' → X ⊆ X' →
    (∀ X₁ ⊆ X, X₁.card = w → (∀ P ∈ X₁, (P.toFinset ∩ p.A a).card = 1) →
      X₁ = X'.filter (fun P => ¬ Disjoint P.toFinset (p.A a))) ∧
    (∀ X₂ ⊆ X, X₂.card = w → (∀ P ∈ X₂, (P.toFinset ∩ p.B b).card = 1) →
      X₂ = X'.filter (fun P => ¬ Disjoint P.toFinset (p.B b)))

/-- `rem:dense-D`(a) (`item:dense-superset`), proof of the item, line 4885: "Hence, (D1) holds for
`𝓧'` with the same named paths, and so (D2) holds for `𝓧'` whenever it holds for `𝓧`." -/
def item_dense_superset.D1_D2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V) (p : WLData V) (w a b : ℕ)
    (X X' : Finset (List V)),
    IsWLPath F p w a b → IsLinkage G X → IsLinkage G X' → X ⊆ X' → EnteredD1 p w a b X →
    EnteredD1 p w a b X' ∧ (EnteredD2 p a b X → EnteredD2 p a b X')

/-- `rem:dense-D`(a) (`item:dense-superset`), proof of the item, line 4886: "Moreover, if (D3) holds
for a linkage `𝓨`, then it holds for every linkage `𝓨' ⊇ 𝓨`." -/
def item_dense_superset.D3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V) (p : WLData V) (w a b : ℕ)
    (Y Y' : Finset (List V)),
    IsWLPath F p w a b → IsLinkage G Y → IsLinkage G Y' → Y ⊆ Y' → MissedD3 p w a b Y →
    MissedD3 p w a b Y'

/-- `rem:dense-D`(a) (`item:dense-superset`), line 4887: "Therefore, a path of well-linked sets that
is entered along `𝓧` and missed by `𝓨` is also entered along `𝓧'` and missed by every linkage
`𝓨' ⊇ 𝓨`." (`𝓧' ⊇ 𝓧` is the linkage of line 4881.) -/
def item_dense_superset : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V) (p : WLData V) (w a b : ℕ)
    (X X' Y Y' : Finset (List V)),
    IsWLPath F p w a b → IsLinkage G X → IsLinkage G X' → X ⊆ X' →
    IsLinkage G Y → IsLinkage G Y' → Y ⊆ Y' →
    IsEnteredMissed p w a b X Y → IsEnteredMissed p w a b X' Y'

/-- `rem:dense-D`(a) (`item:dense-superset`), consequence of the item, lines 4888-4889: "In
particular, consider linkages `𝓣' ⊆ 𝓣` and `𝓥`. If a path of well-linked sets in `D(𝓣' ∪ 𝓥)` is
entered along one of `𝓣'` and `𝓥` and missed by the other, then it lies in `D(𝓣 ∪ 𝓥)` and is entered
along one of `𝓣` and `𝓥` and missed by the other."

Formalization: `T` and `C` (the paper's `𝓥`) are linkages of a digraph `D` and `T' ⊆ T`; the path has
clusters `S_a, …, S_b`. -/
def item_dense_superset.sub : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T T' C : Finset (List V)) (p : WLData V)
    (w a b : ℕ),
    IsLinkage D T → IsLinkage D C → T' ⊆ T → IsWLPath (linkGraph (T' ∪ C)) p w a b →
    (IsEnteredMissed p w a b T' C ∨ IsEnteredMissed p w a b C T') →
    IsWLPath (linkGraph (T ∪ C)) p w a b ∧
      (IsEnteredMissed p w a b T C ∨ IsEnteredMissed p w a b C T)

/-- `rem:dense-D`(b) (`item:dense-extension`), line 4892, the justification of the item: "Indeed, all
intersections of the path of well-linked sets with these paths remain unchanged."

Formalization: for paths `P ∈ Z` extended to `χ P`, where `P` is a contiguous segment (`<:+:`, a subpath)
of `χ P` and every vertex of `χ P` that is not on `P` lies outside `V(D(𝓢,𝓟))`, the vertices of `χ P`
in `V(D(𝓢,𝓟)) = (p.part a b).verts` are exactly those of `P`. Stated for one family `Z` with extension
map `χ`; `rem:dense-D`(b) applies it to `(𝓧, φ)` and to `(𝓨, ψ)` (see `item_dense_extension`). The
other hypotheses of `rem:dense-D`(b) (linkages, disjoint extensions) are not needed for this sentence
and are omitted.

Reading: "intersections" is read on vertex sets. Elsewhere the paper intersects paths and subgraphs as
subgraphs, with arcs as well as vertices (for instance in `lem:s3-parts` (iii)). Here only the vertex
sets matter: (D1) counts the vertices of a path in an interface, (D2) is about the vertices that come
before or after them, and (D3) asks whether a path meets the union `D(𝓢,𝓟)`. These are the conditions
this sentence justifies, and they depend on the intersections only through their vertices. The arc
form holds as well and adds nothing: an arc of `χ P` that is not an arc of `P` has an end on `χ P`
outside `P`, and such an end lies outside `V(D(𝓢,𝓟))`, so that arc is not an arc of `D(𝓢,𝓟)`. -/
def item_dense_extension.inter : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (p : WLData V) (w a b : ℕ) (Z : Finset (List V))
    (χ : List V → List V),
    IsWLPath F p w a b → (∀ P ∈ Z, P <:+: χ P) →
    (∀ P ∈ Z, ∀ v ∈ χ P, v ∉ P → v ∉ (p.part a b).verts) →
    ∀ P ∈ Z, (χ P).toFinset ∩ (p.part a b).verts = P.toFinset ∩ (p.part a b).verts

/-- `rem:dense-D`(b) (`item:dense-extension`), lines 4890-4892: "Suppose that the paths of `𝓧` and of
`𝓨` are extended so that the extended paths of each linkage are pairwise disjoint, each old path is a
subpath of its extension, and all added vertices lie outside the path of well-linked sets. Then
(D1)-(D3) are preserved. Indeed, all intersections of the path of well-linked sets with these paths
remain unchanged."

Formalization: the extensions are given by maps `φ` (on `X`) and `ψ` (on `Y`); the extended linkages are
`X.image φ` and `Y.image ψ`. Hypotheses: the extended paths are paths of a digraph `G'`; extensions of
distinct paths of one linkage are disjoint; each old path is a contiguous segment (`<:+:`, a subpath)
of its extension; every vertex of an extension that is not on the old path lies outside
`V(D(𝓢,𝓟))`. Conclusion: (D1) and (D2) for `X` carry over to the extension of `X`, and (D3) for `Y`
carries over to the extension of `Y`. -/
def item_dense_extension : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G G' : Digraph V) (p : WLData V) (w a b : ℕ)
    (X Y : Finset (List V)) (φ ψ : List V → List V),
    IsWLPath F p w a b → IsLinkage G X → IsLinkage G Y →
    (∀ P ∈ X, IsPath G' (φ P)) → (∀ P ∈ Y, IsPath G' (ψ P)) →
    (∀ P ∈ X, ∀ P' ∈ X, P ≠ P' → Disjoint (φ P).toFinset (φ P').toFinset) →
    (∀ P ∈ Y, ∀ P' ∈ Y, P ≠ P' → Disjoint (ψ P).toFinset (ψ P').toFinset) →
    (∀ P ∈ X, P <:+: φ P) → (∀ P ∈ Y, P <:+: ψ P) →
    (∀ P ∈ X, ∀ v ∈ φ P, v ∉ P → v ∉ (p.part a b).verts) →
    (∀ P ∈ Y, ∀ v ∈ ψ P, v ∉ P → v ∉ (p.part a b).verts) →
    (EnteredD1 p w a b X → EnteredD1 p w a b (X.image φ)) ∧
    (EnteredD2 p a b X → EnteredD2 p a b (X.image φ)) ∧
    (MissedD3 p w a b Y → MissedD3 p w a b (Y.image ψ))

/-- `rem:dense-D`(c) (`item:dense-ends`), lines 4893-4894: "If (D1) and (D2) hold, then the prefixes
ending at `A(S₁)` and the suffixes starting at `B(S_p)` of the paths of `𝓧` together form a linkage, and
they meet the path of well-linked sets only at these endpoints."

Formalization: the prefixes `P[st(P), c]` (`densPrefixTo P c`) for `P ∈ X` and `c ∈ V(P) ∩ A(S_a)`, and
the suffixes `P[c, en(P)]` (`densSuffixFrom P c`) for `P ∈ X` and `c ∈ V(P) ∩ B(S_b)`, together form a
linkage of the digraph `G` of `X`; a prefix meets `V(D(𝓢,𝓟))` only in its end `c`, a suffix only in its
start `c`. -/
def item_dense_ends : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V) (p : WLData V) (w a b : ℕ) (X : Finset (List V)),
    IsWLPath F p w a b → IsLinkage G X → EnteredD1 p w a b X → EnteredD2 p a b X →
    IsLinkage G (X.biUnion (fun P => (P.toFinset ∩ p.A a).image (densPrefixTo P)) ∪
      X.biUnion (fun P => (P.toFinset ∩ p.B b).image (densSuffixFrom P))) ∧
    (∀ P ∈ X, ∀ c ∈ P.toFinset ∩ p.A a, ∀ v ∈ densPrefixTo P c, v ∈ (p.part a b).verts → v = c) ∧
    (∀ P ∈ X, ∀ c ∈ P.toFinset ∩ p.B b, ∀ v ∈ densSuffixFrom P c, v ∈ (p.part a b).verts → v = c)

/-- `rem:dense-D`(c), line 4896: "If one path contains both an input `c` in `A(S₁)` and an output `b`
in `B(S_p)`, then `c ≠ b`, since the interfaces are disjoint." Formalization: no vertex lies in both
`A(S_a)` and `B(S_b)` (the interfaces of one cluster are disjoint if `a = b`, and the clusters are
disjoint if `a < b`). -/
def item_dense_ends.ne : Prop :=
  ∀ (V : Type) [DecidableEq V] (F : Digraph V) (p : WLData V) (w a b : ℕ) (c c' : V),
    IsWLPath F p w a b → c ∈ p.A a → c' ∈ p.B b → c ≠ c'

/-- `rem:dense-D`(c), line 4897: "Moreover, `c` precedes `b` on this path, since otherwise the part of
this path after `b` would contain `c`, which is a vertex of the path of well-linked sets, contrary to
(D2)." -/
def item_dense_ends.precedes : Prop :=
  ∀ (V : Type) [DecidableEq V] (F G : Digraph V) (p : WLData V) (w a b : ℕ) (X : Finset (List V))
    (P : List V) (c c' : V),
    IsWLPath F p w a b → IsLinkage G X → EnteredD1 p w a b X → EnteredD2 p a b X → P ∈ X →
    c ∈ P → c ∈ p.A a → c' ∈ P → c' ∈ p.B b → Precedes P c c'

/-- `rem:dense-D`(c), line 4898: "Therefore, the prefix of this path to `c` and its suffix from `b` are
disjoint." -/
def item_dense_ends.disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (G : Digraph V) (P : List V) (c c' : V),
    IsPath G P → Precedes P c c' → Disjoint (densPrefixTo P c).toFinset (densSuffixFrom P c').toFinset

/-! ## `thm:density` (lines 4910-4925) -/

/-- `thm:density` (The density theorem), lines 4910-4925: "Let `w₀ ≥ 1` and `L ≥ 3` be integers, let
`δ > 0` be such that `1/δ` is an integer, let the parameters be as in (eq:dense-params) at
`(w₀,L,δ)`, and let `ξ ≥ 0` be a real number. Let `𝓣` (the rows) and `𝓥` (the columns) be linkages in a
digraph, where a row and a column may share vertices and arcs, and let `r = |𝓣|` and `h = |𝓥|`. Let `t`
(the time) be an integer function on `V(𝓣 ∪ 𝓥)`. A hit of a row and a column is a common vertex of
the two, and the time of a hit is the time of this vertex. For a set `J` of integers, let `Π(J)` be
the set of the pairs in `𝓣 × 𝓥` that have a hit of time in `J`. Suppose that: (G1) `t` is
non-decreasing along every row; (G2) `|Π({i})| ≤ ν r h` for every integer `i`; (G3) `t` is
non-decreasing along every column, or, for every integer `i`, there is a set `X_i` of at most `ξ`
vertices such that, for every column that avoids `X_i`, its vertices of time at most `i` form a suffix
of it; (G4) `r ≥ n_*` and `h ≥ 8(w₀ r + ξ(K+1))/ν`; and (G5) at least `δ r h` pairs in `𝓣 × 𝓥` have a
hit. Then `D(𝓣 ∪ 𝓥)` contains a path of well-linked sets of width `w₀` and length `L-2` that is entered
along one of `𝓣` and `𝓥` and missed by the other (see `def:entered`)."

Formalization: `C` is the set of columns `𝓥`; `t : V → ℤ` is total (only its values on `V(𝓣 ∪ 𝓥)`
matter); `Π(J)` is `hitPairs T C t J`; "pairs that have a hit" is `meetPairs T C`; the exceptional sets
`X_i` are finite sets of elements of the vertex type (a set with elements outside the digraph can be
shrunk to its vertices); the inequalities are between reals; the conclusion is `HasEnteredEither`
(clusters `S₁, …, S_{L-1}`). -/
def thm_density : Prop :=
  ∀ (w0 L : ℕ) (δ ξ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ → 0 ≤ ξ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T C : Finset (List V)) (t : V → ℤ),
    IsLinkage D T → IsLinkage D C →
    (∀ R ∈ T, NondecAlong t R) →
    (∀ i : ℤ, ((hitPairs T C t {i}).card : ℝ) ≤ densNu w0 L δ * T.card * C.card) →
    ((∀ Q ∈ C, NondecAlong t Q) ∨
      ∀ i : ℤ, ∃ X : Finset V, (X.card : ℝ) ≤ ξ ∧
        ∀ Q ∈ C, Disjoint Q.toFinset X → SublevelIsSuffix t i Q) →
    (densNStar w0 L δ ≤ T.card ∧
      8 * ((w0 : ℝ) * T.card + ξ * (densK w0 L δ + 1)) / densNu w0 L δ ≤ C.card) →
    δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) →
    HasEnteredEither (linkGraph (T ∪ C)) w0 (L - 2) T C

/-! ### Steps of the proof of `thm:density`: slots and retained columns (lines 4945-4966) -/

/-- Proof of `thm:density`, lines 4946-4947: "Let `d = ξ(K+1)`. By (G4), we have `w₀r + d ≤ νh/8`, so
`d ≤ h/8` and `n_* ≤ r ≤ h`." -/
def thm_density.d_bound : Prop :=
  ∀ (w0 L : ℕ) (δ ξ : ℝ) (V : Type) [DecidableEq V] (D : Digraph V) (T C : Finset (List V))
    (t : V → ℤ), DensityHyp w0 L δ ξ D T C t →
    (w0 : ℝ) * T.card + ξ * (densK w0 L δ + 1) ≤ densNu w0 L δ * C.card / 8 ∧
    ξ * (densK w0 L δ + 1) ≤ (C.card : ℝ) / 8 ∧
    densNStar w0 L δ ≤ T.card ∧ (T.card : ℝ) ≤ C.card

/-- Proof of `thm:density`, lines 4948-4949: "For a set `J` of integers, let `e(J) = |Π(J)|/(rh)`. Note
that `e` is monotone and subadditive." (Subadditive: `e(J ∪ J') ≤ e(J) + e(J')`.) -/
def thm_density.e_mono_subadd : Prop :=
  ∀ (V : Type) [DecidableEq V] (T C : Finset (List V)) (t : V → ℤ) (J J' : Set ℤ),
    (J ⊆ J' → thm_density.e T C t J ≤ thm_density.e T C t J') ∧
    thm_density.e T C t (J ∪ J') ≤ thm_density.e T C t J + thm_density.e T C t J'

/-- Proof of `thm:density`, lines 4952-4953: "We choose ... successively, the least `τ_i` for which
the slot `J_i = (τ_{i-1}, τ_i]` satisfies `e(J_i) ≥ ν`. By the minimality of `τ_i` and by (G2), we have
`ν ≤ e(J_i) < 2ν`." Formalization: for any `τprev` and the least `τ` with `e((τprev, τ]) ≥ ν`. -/
def thm_density.slot_bounds : Prop :=
  ∀ (w0 L : ℕ) (δ ξ : ℝ) (V : Type) [DecidableEq V] (D : Digraph V) (T C : Finset (List V))
    (t : V → ℤ), DensityHyp w0 L δ ξ D T C t →
    ∀ τprev τ : ℤ, thm_density.IsLeastEnd T C t (densNu w0 L δ) τprev τ →
      densNu w0 L δ ≤ thm_density.e T C t (Set.Ioc τprev τ) ∧
      thm_density.e T C t (Set.Ioc τprev τ) < 2 * densNu w0 L δ

/-- Proof of `thm:density`, lines 4954-4955: "Indeed, before each choice, the set `J` of the remaining
times satisfies `e(J) ≥ δ − 2Kν ≥ 2ε ≥ ν`, by subadditivity, (G5), and `Kν = ε ≤ δ/4`."

Formalization: before the choice of `τ_i` (`1 ≤ i ≤ K`), when `τ₀` is below all times and
`τ₁, …, τ_{i-1}` have been chosen as least ends, the set of the remaining times is
`(τ_{i-1}, ∞) = Set.Ioi (τ (i-1))`. -/
def thm_density.slots_remaining : Prop :=
  ∀ (w0 L : ℕ) (δ ξ : ℝ) (V : Type) [DecidableEq V] (D : Digraph V) (T C : Finset (List V))
    (t : V → ℤ), DensityHyp w0 L δ ξ D T C t →
    ∀ Kn : ℕ, (Kn : ℝ) = densK w0 L δ → ∀ (τ : ℕ → ℤ) (i : ℕ), 1 ≤ i → i ≤ Kn →
      (∀ v ∈ linkVerts (T ∪ C), τ 0 < t v) →
      (∀ j : ℕ, 1 ≤ j → j < i → thm_density.IsLeastEnd T C t (densNu w0 L δ) (τ (j - 1)) (τ j)) →
      δ - 2 * densK w0 L δ * densNu w0 L δ ≤ thm_density.e T C t (Set.Ioi (τ (i - 1))) ∧
      2 * densEps w0 L δ ≤ δ - 2 * densK w0 L δ * densNu w0 L δ ∧
      densNu w0 L δ ≤ 2 * densEps w0 L δ

/-- Proof of `thm:density`, lines 4952-4954: "We choose an integer `τ₀` below all times and then,
successively, the least `τ_i` for which the slot `J_i = (τ_{i-1}, τ_i]` satisfies `e(J_i) ≥ ν`. ...
All `K` slots exist." Formalization: for the natural number `Kn = K`, such `τ₀, …, τ_K` exist
(`IsSlotSeq`; "below" read as strictly below). -/
def thm_density.slots_exist : Prop :=
  ∀ (w0 L : ℕ) (δ ξ : ℝ) (V : Type) [DecidableEq V] (D : Digraph V) (T C : Finset (List V))
    (t : V → ℤ), DensityHyp w0 L δ ξ D T C t →
    ∀ Kn : ℕ, (Kn : ℝ) = densK w0 L δ →
      ∃ τ : ℕ → ℤ, thm_density.IsSlotSeq T C t (densNu w0 L δ) Kn τ

/-- Proof of `thm:density`, line 4956: "Summing the bounds `e(J_i) < 2ν` over the `K` slots and using
`Kν = ε`, we obtain `∑_{i=1}^K e(J_i) < 2ε`." -/
def thm_density.slot_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∑ i ∈ Finset.Icc 1 S.Kn, S.e (S.J i) < 2 * S.ε

/-- Proof of `thm:density`, lines 4958-4964: "If the time is non-decreasing along every column, then
we retain all columns. Otherwise, we retain the columns that avoid `⋃_{i=0}^K X_{τ_i}` ... Let `𝓥'` be
the set of retained columns, so that `𝓥' = 𝓥` in the first case. Since the columns are pairwise
disjoint, at most `d` of them are discarded, and so `|𝓥 ∖ 𝓥'| ≤ d`, `(7/8)h ≤ |𝓥'| ≤ h`."
(`𝓥' = S.Vr`; the inclusion `𝓥' ⊆ 𝓥` is by definition.) -/
def thm_density.retained : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    S.Vr ⊆ S.C ∧ ((S.C \ S.Vr).card : ℝ) ≤ S.d ∧ 7 / 8 * S.h ≤ S.Vr.card ∧ (S.Vr.card : ℝ) ≤ S.h

/-- Proof of `thm:density`, lines 4965-4966 and 4988: "At each boundary `τ_i`, the sublevel set of a
row or a column is the set of its vertices of time at most `τ_i`. On a retained column, it is a prefix
in the first case and a suffix in the second." Together with "the sublevel sets at the slot boundaries
are nested prefixes on the rows" (line 4988), which follows from (G1). -/
def thm_density.sublevel : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ j ≤ S.Kn,
    (∀ R ∈ S.T, IsPrefixSet R (S.sublevel j R)) ∧
    ∀ Q ∈ S.Vr, (S.first → IsPrefixSet Q (S.sublevel j Q)) ∧
      (¬ S.first → IsSuffixSet Q (S.sublevel j Q))

/-- Proof of `thm:density`, line 4988: "To prove (O1) and (O2), note that the sublevel sets at the slot
boundaries are nested prefixes on the rows, and, on the retained columns, nested prefixes in the first
case and nested suffixes in the second." The nesting (the prefix and suffix properties are
`thm_density.sublevel`): for `0 ≤ i ≤ j ≤ K`, the sublevel set at `τ_i` of a row or a retained column
is contained in the sublevel set at `τ_j`. -/
def thm_density.sublevel_nested : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ i j : ℕ, i ≤ j → j ≤ S.Kn →
    ∀ x ∈ S.T ∪ S.Vr, S.sublevel i x ⊆ S.sublevel j x

/-- Proof of `thm:density`, lines 4968-4976: "In the forward orientation, the lines are `𝓐 = 𝓣`, the
crossers are `𝓑 = 𝓥'`, and `(r_A,r_B) = (r,h)`. In the second orientation, the lines are `𝓐 = 𝓥'`, the
crossers are `𝓑 = 𝓣`, and `(r_A,r_B) = (h,r)`. In either orientation, we have `|𝓐| ≤ r_A`,
`(7/8)r_B ≤ |𝓑| ≤ r_B`, `r_A r_B = rh`, `r_B ≥ n_*`, and, for every set `J` of integers, at most
`e(J) r_A r_B` line-crosser pairs have a hit of time in `J`." (`fwd = true` is the forward
orientation.) -/
def thm_density.orientation_bounds : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    ((S.lines fwd).card : ℝ) ≤ S.rA fwd ∧ 7 / 8 * S.rB fwd ≤ (S.cross fwd).card ∧
    ((S.cross fwd).card : ℝ) ≤ S.rB fwd ∧ S.rA fwd * S.rB fwd = S.r * S.h ∧ S.nStar ≤ S.rB fwd ∧
    ∀ J : Set ℤ, ((hitPairs (S.lines fwd) (S.cross fwd) S.t J).card : ℝ) ≤ S.e J * S.rA fwd * S.rB fwd

/-! ### Steps: the properties (O1)-(O3) (lines 4982-4994) -/

/-- Proof of `thm:density`, (O1), lines 4984 and 4988-4989: "for `0 ≤ i < j ≤ K`, the vertices of a
line or crosser with time in `(τ_i, τ_j]` form a subpath of it, possibly empty". The lines and the
crossers of both orientations are the paths of `𝓣 ∪ 𝓥'`. -/
def thm_density.O1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ i j : ℕ, i < j → j ≤ S.Kn → ∀ x ∈ S.T ∪ S.Vr,
      IsEmptyOrSubpath x (x.toFinset.filter (fun v => S.τ i < S.t v ∧ S.t v ≤ S.τ j))

/-- Proof of `thm:density`, (O2), line 4990: "The windows are pairwise disjoint, since the slots are".
Formalization: for distinct slot indices `i, i' ∈ [K]`, the slots `J_i` and `J_{i'}` are disjoint, and
so are the windows `I_i` and `I_{i'}`. -/
def thm_density.windows_disjoint : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ i ∈ Finset.Icc 1 S.Kn, ∀ i' ∈ Finset.Icc 1 S.Kn, i ≠ i' →
      Disjoint (S.J i) (S.J i') ∧ Disjoint (S.window i) (S.window i')

/-- Proof of `thm:density`, (O2), line 4991: "Moreover, the difference of two nested prefixes comes
after the smaller prefix, and the difference of two nested suffixes comes before the smaller suffix."

Formalization: for a path `Q` and prefixes `X ⊆ X'` of `Q` (`IsPrefixSet`), every vertex of `X` precedes
every vertex of `X' ∖ X` on `Q`; for suffixes `X ⊆ X'` of `Q` (`IsSuffixSet`), every vertex of `X' ∖ X`
precedes every vertex of `X`. ("Comes after" and "comes before" are read with the strict order
`Precedes` of line 3233; the vertices compared are distinct, since one lies in `X` and the other does
not.) -/
def thm_density.nested_diff_order : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q : List V) (X X' : Finset V), IsPath D Q → X ⊆ X' →
    (IsPrefixSet Q X → IsPrefixSet Q X' → ∀ u ∈ X, ∀ v ∈ X' \ X, Precedes Q u v) ∧
    (IsSuffixSet Q X → IsSuffixSet Q X' → ∀ u ∈ X' \ X, ∀ v ∈ X, Precedes Q u v)

/-- Proof of `thm:density`, (O2), lines 4985 and 4990-4992: "the windows, in this order, and the
non-empty parts `𝓠_i` of the crossers in these windows form a windowed web (see `def:windowed`) on the
lines". The web `S.web fwd` has the windows in the chosen order (lines 4978-4981) and lives in the
digraph `D` of the theorem. -/
def thm_density.O2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    IsWindowedWeb S.D (S.web fwd)

/-- Proof of `thm:density`, (O3), line 4993: "Finally, the union of the lines and the crossers lies in
`D(𝓣 ∪ 𝓥)`, and one of `𝓐` and `𝓑` is contained in `𝓣` and the other in `𝓥`."

Formalization: `D(𝓐 ∪ 𝓑)` is a subgraph of `D(𝓣 ∪ 𝓥)`, and `𝓐 ⊆ 𝓣` and `𝓑 ⊆ 𝓥`, or `𝓐 ⊆ 𝓥` and
`𝓑 ⊆ 𝓣`. -/
def thm_density.O3_union : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    (linkGraph (S.lines fwd ∪ S.cross fwd)).IsSubgraph (linkGraph (S.T ∪ S.C)) ∧
    ((S.lines fwd ⊆ S.T ∧ S.cross fwd ⊆ S.C) ∨ (S.lines fwd ⊆ S.C ∧ S.cross fwd ⊆ S.T))

/-- Proof of `thm:density`, (O3), lines 4986 and 4993-4994: "it suffices to find, in the union of the
lines and the crossers, a path of well-linked sets that is entered along the lines and missed by the
crossers. ... the union of the lines and the crossers lies in `D(𝓣 ∪ 𝓥)`, and one of `𝓐` and `𝓑` is
contained in `𝓣` and the other in `𝓥`. Therefore, (O3) follows from `rem:dense-D`(a)."

Formalization: a path of well-linked sets of width `w₀` with clusters `S₁, …, S_{L-1}` in a subgraph
`F` of `D(𝓐 ∪ 𝓑)`, entered along `𝓐` and missed by `𝓑`, gives the conclusion of the theorem. -/
def thm_density.O3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (F : Digraph V) (p : WLData V),
      F.IsSubgraph (linkGraph (S.lines fwd ∪ S.cross fwd)) →
      IsWLPath F p S.w0 1 (S.L - 1) →
      IsEnteredMissed p S.w0 1 (S.L - 1) (S.lines fwd) (S.cross fwd) →
      HasEnteredEither (linkGraph (S.T ∪ S.C)) S.w0 (S.L - 2) S.T S.C

/-! ### Steps: weights, breaks, ranges, pieces (lines 4996-5023) -/

/-- Proof of `thm:density`, lines 4998-5002: "For a line `x`, let the weight `m_x(i)` of slot `J_i` on
`x` be the number of crossers meeting `x` in this slot, divided by `r_B`. By the preceding bound on
line-crosser pairs, we have `∑_x ∑_{i=1}^K m_x(i) ≤ r_A ∑_{i=1}^K e(J_i) < 2ε r_A`." -/
def thm_density.weight_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    ∑ x ∈ S.lines fwd, ∑ i ∈ Finset.Icc 1 S.Kn, S.weight fwd x i ≤
      S.rA fwd * ∑ i ∈ Finset.Icc 1 S.Kn, S.e (S.J i) ∧
    S.rA fwd * ∑ i ∈ Finset.Icc 1 S.Kn, S.e (S.J i) < 2 * S.ε * S.rA fwd

/-- Proof of `thm:density`, lines 5003-5007: "On each line, we scan the slots in increasing order of
`i`, starting with a running sum of zero. If adding `m_x(i)` would make the sum at least `ρ`, then we
declare `i` a break and reset the sum to zero. Otherwise, we add `m_x(i)` to the sum. Each break
completes a block of slots of total weight at least `ρ`, and these blocks are pairwise disjoint."

Formalization (for one line, with arbitrary non-negative weights `m 1, …, m K` and `ρ > 0`): the
block completed by a break `i` is `breakBlock B i`, the slots after the previous break up to `i`
(`B` the set of breaks); (1) every block has total weight at least `ρ`; (2) the blocks of distinct
breaks are disjoint; (3) the consequence used in the next sentence,
`ρ · (number of breaks) ≤ ∑_{i=1}^K m(i)`. -/
def thm_density.breaks_block : Prop :=
  ∀ (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ), 0 < ρ → (∀ i ∈ Finset.Icc 1 K, 0 ≤ m i) →
    (∀ i ∈ thm_density.greedyBreaks ρ m K,
      ρ ≤ ∑ j ∈ thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i, m j) ∧
    (∀ i ∈ thm_density.greedyBreaks ρ m K, ∀ i' ∈ thm_density.greedyBreaks ρ m K, i ≠ i' →
      Disjoint (thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i)
        (thm_density.breakBlock (thm_density.greedyBreaks ρ m K) i')) ∧
    ρ * (thm_density.greedyBreaks ρ m K).card ≤ ∑ i ∈ Finset.Icc 1 K, m i

/-- Proof of `thm:density`, lines 5007-5010: "Consequently, the number of line-break pairs is at most
`(1/ρ) ∑_{x,i} m_x(i) < 2ε r_A/ρ ≤ r_A/80`." -/
def thm_density.breaks : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    ((∑ x ∈ S.lines fwd, (S.brk fwd x).card : ℕ) : ℝ) ≤
      1 / S.ρ * ∑ x ∈ S.lines fwd, ∑ i ∈ Finset.Icc 1 S.Kn, S.weight fwd x i ∧
    1 / S.ρ * ∑ x ∈ S.lines fwd, ∑ i ∈ Finset.Icc 1 S.Kn, S.weight fwd x i < 2 * S.ε * S.rA fwd / S.ρ ∧
    2 * S.ε * S.rA fwd / S.ρ ≤ S.rA fwd / 80

/-- Proof of `thm:density`, lines 5011-5012: "The ranges of a line are its maximal non-empty runs of
slots that contain no break, each taken together with the line. Each line has at most one more range
than breaks, and every range has total weight less than `ρ`."

Formalization (for one line, with weights `m 1, …, m K ≥ 0` and `ρ > 0`): the number of maximal runs
(`runRanges`) of the greedy scan is at most the number of breaks plus one, and the weights over every
run sum to less than `ρ`. -/
def thm_density.ranges : Prop :=
  ∀ (ρ : ℝ) (m : ℕ → ℝ) (K : ℕ), 0 < ρ → (∀ i ∈ Finset.Icc 1 K, 0 ≤ m i) →
    (thm_density.runRanges K (thm_density.greedyBreaks ρ m K)).card ≤
      (thm_density.greedyBreaks ρ m K).card + 1 ∧
    ∀ Λ ∈ thm_density.runRanges K (thm_density.greedyBreaks ρ m K),
      ∑ i ∈ Finset.Icc Λ.1 Λ.2, m i < ρ

/-- Proof of `thm:density`, line 5068: "Since every line without a break has one range". Formalization
(the ranges of a line are the maximal runs `runRanges K brk`, line 5011): for `K ≥ 1` slots and no
break, the only maximal run is `[1, K]`. (`K ≥ 1` holds in the proof, since `K ≥ w₀ ≥ 1` by
(eq:nstar).) -/
def thm_density.range_nobreak : Prop :=
  ∀ K : ℕ, 1 ≤ K → thm_density.runRanges K ∅ = {(1, K)}

/-- Proof of `thm:density`, lines 5013-5014: "The piece of a range `Λ` on `x` is the part of `x` with
time in `⋃_{i∈Λ} J_i`. By (O1), it is a subpath of `x`, and we ignore empty pieces." -/
def thm_density.piece_subpath : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    ∀ xΛ ∈ S.allRanges fwd, S.piece xΛ.1 xΛ.2 = [] ∨ IsSubpath xΛ.1 (S.piece xΛ.1 xΛ.2)

/-- `eq:dens-piece`, lines 5015-5018: "By counting the crossers that meet a piece over the slots of its
range, we see that at most `ρ r_B` crossers have a hit on each piece." -/
def eq_dens_piece : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    ∀ xΛ ∈ S.allRanges fwd,
      (((S.cross fwd).filter (fun b => ∃ v ∈ S.piece xΛ.1 xΛ.2, v ∈ b)).card : ℝ) ≤ S.ρ * S.rB fwd

/-- Proof of `thm:density`, lines 5020-5023: "The pieces are pairwise disjoint and form another
windowed web with the same crossers. Indeed, the part of a piece of `x` in the window `I_i` is exactly
`x[i]` if its range contains `i`, and it is empty otherwise. Thus, within a window, replacing the lines
by their pieces preserves the order in which each crosser first meets the lines, which we call the
first-hit order. Moreover, at most one piece of each original line meets the window."

Formalization: (1) the web of pieces is a windowed web (in particular the pieces form a linkage);
(2) the part of the piece of `(x, Λ)` in the `k`-th window (slot `order k`) is `x[k]` if `order k ∈ Λ`
and empty otherwise; (3) for a crosser `q` of the `k`-th window and two ranges containing its slot,
`q` sees the pair of pieces iff it sees the pair of lines; (4) two pieces of one line that meet the
same window are equal (same run); (5) tacitly, the union of the web of pieces lies in the union of the
lines and the crossers (used with (O3)). -/
def thm_density.pieces_web : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    IsWindowedWeb S.D (S.pieceWeb fwd) ∧
    (∀ xΛ ∈ S.allRanges fwd, ∀ k ∈ Finset.Icc 1 S.Kn,
      (S.pieceWeb fwd).piece (S.piece xΛ.1 xΛ.2) k =
        if S.order fwd k ∈ Finset.Icc xΛ.2.1 xΛ.2.2 then (S.web fwd).piece xΛ.1 k else []) ∧
    (∀ k ∈ Finset.Icc 1 S.Kn, ∀ q ∈ (S.web fwd).Q k, ∀ xΛ ∈ S.allRanges fwd,
      ∀ xΛ' ∈ S.allRanges fwd,
      S.order fwd k ∈ Finset.Icc xΛ.2.1 xΛ.2.2 → S.order fwd k ∈ Finset.Icc xΛ'.2.1 xΛ'.2.2 →
      (WindowedWeb.Sees q (S.piece xΛ.1 xΛ.2) (S.piece xΛ'.1 xΛ'.2) ↔
        WindowedWeb.Sees q xΛ.1 xΛ'.1)) ∧
    (∀ x ∈ S.lines fwd, ∀ k ∈ Finset.Icc 1 S.Kn, ∀ Λ ∈ S.rangesOf fwd x, ∀ Λ' ∈ S.rangesOf fwd x,
      (∃ v ∈ S.piece x Λ, v ∈ (S.web fwd).I k) → (∃ v ∈ S.piece x Λ', v ∈ (S.web fwd).I k) →
      Λ = Λ') ∧
    (S.pieceWeb fwd).unionGraph.IsSubgraph (linkGraph (S.lines fwd ∪ S.cross fwd))

/-! ### Steps: covering a slot (lines 5025-5040) -/

/-- Proof of `thm:density`, lines 5025-5030: "We fix an orientation, a set `𝓨` of lines or pieces, a
number `y ≥ |𝓨|` with `y > 0`, and a slot `J = J_i`. We apply `lem:prune` to the window `i` and the set
`𝓨`, and obtain the sets `Y(q)` and `Y^-(q)` for each `q ∈ 𝓠_i`. Whenever `Y^-(q)` contains at least
`νy/16` elements that are not yet covered, we record all these elements as one set and mark them as
covered. When this process stops, the recorded sets partition the final covered set `C(J)`, each of
them is the set of a chain, and there are at most `16|C(J)|/(νy)` of them. Moreover, every set
`Y^-(q) ∖ C(J)` then has size less than `νy/16`."

Formalization: for any windowed web `W` (of the lines or of the pieces), window `k`, set `𝓨` of lines
of `W`, `y ≥ |𝓨|`, `y > 0`, `ν > 0`, and any order `ord` of the crossers of the window (the paper
does not fix the order), the run `greedyCover` gives (`C(J)`, recorded pairs `(q, Z)`). The recorded
sets cover exactly `C(J)`, are pairwise disjoint and non-empty, belong to distinct crossers, are
contained in `Y^-(q)`, and `(k, q, Z)` is a chain; their number is at most `16|C(J)|/(νy)`; and
`|Y^-(q) ∖ C(J)| < νy/16` for every crosser `q`. -/
def thm_density.cover_chains : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w0 k : ℕ)
    (Ycal : Finset (List V)) (y ν : ℝ) (ord : List (List V)),
    1 ≤ w0 → IsWindowedWeb D W → k ∈ W.windows → Ycal ⊆ W.A → (Ycal.card : ℝ) ≤ y → 0 < y →
    0 < ν → ord.Nodup → ord.toFinset = W.Q k →
    let res := thm_density.greedyCover (ν * y / 16) (W.pruned w0 k Ycal) ord
    (∀ a, a ∈ res.1 ↔ ∃ qZ ∈ res.2, a ∈ qZ.2) ∧
    res.2.Pairwise (fun r r' => Disjoint r.2 r'.2) ∧
    (res.2.map Prod.fst).Nodup ∧
    (∀ qZ ∈ res.2, qZ.2.Nonempty ∧ qZ.2 ⊆ W.pruned w0 k Ycal qZ.1 ∧
      W.IsChain w0 ⟨k, qZ.1, qZ.2⟩) ∧
    (res.2.length : ℝ) ≤ 16 * res.1.card / (ν * y) ∧
    ∀ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ res.1).card : ℝ) < ν * y / 16

/-- Proof of `thm:density`, lines 5031-5036: "Since `|𝓠_i| ≤ r_B`, the number of uncovered incidences,
that is, of pairs `(z,q)` with `q ∈ 𝓠_i` and `z ∈ Y(q) ∖ C(J)`, is at most
`∑_{q∈𝓠_i} |Y(q) ∖ C(J)| ≤ ∑_{q∈𝓠_i} |Y^-(q) ∖ C(J)| + (w₀−1)|𝓨|^2 ≤ νyr_B/16 + w₀y^2`."

Formalization: in the setting of `cover_chains`, for a number `r_B ≥ |𝓠_k|`. -/
def thm_density.uncovered : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (W : WindowedWeb V) (w0 k : ℕ)
    (Ycal : Finset (List V)) (y ν rB : ℝ) (ord : List (List V)),
    1 ≤ w0 → IsWindowedWeb D W → k ∈ W.windows → Ycal ⊆ W.A → (Ycal.card : ℝ) ≤ y → 0 < y →
    0 < ν → ord.Nodup → ord.toFinset = W.Q k → ((W.Q k).card : ℝ) ≤ rB →
    let Cv := (thm_density.greedyCover (ν * y / 16) (W.pruned w0 k Ycal) ord).1
    ∑ q ∈ W.Q k, ((WindowedWeb.metLines Ycal q \ Cv).card : ℝ) ≤
      ∑ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ Cv).card : ℝ) + ((w0 : ℝ) - 1) * (Ycal.card : ℝ) ^ 2 ∧
    ∑ q ∈ W.Q k, ((W.pruned w0 k Ycal q \ Cv).card : ℝ) + ((w0 : ℝ) - 1) * (Ycal.card : ℝ) ^ 2 ≤
      ν * y * rB / 16 + w0 * y ^ 2

/-- `eq:dens-cover`, lines 5037-5040: "Equivalently, at most `νyr_B/16 + w₀y^2` pairs in
`(𝓨 ∖ C(J)) × 𝓑` have a hit of time in `J`."

Formalization: for the covering `S.cover fwd pc 𝓨 y i (ord i)` of the slot `i` in the web of lines
(`pc = false`) or of pieces (`pc = true`) of the orientation `fwd`, with `𝓨` a set of lines of that
web and `0 < y`, `|𝓨| ≤ y`. -/
def eq_dens_cover : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd pc : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)) (i : ℕ),
      Ycal ⊆ (S.webOf fwd pc).A → (Ycal.card : ℝ) ≤ y → 0 < y → S.IsEnum fwd pc ord →
      i ∈ Finset.Icc 1 S.Kn →
      ((hitPairs (Ycal \ (S.cover fwd pc Ycal y i (ord i)).1) (S.cross fwd) S.t (S.J i)).card : ℝ) ≤
        S.ν * y * S.rB fwd / 16 + S.w0 * y ^ 2

/-! ### Steps: one of the two coverings is large (lines 5042-5093) -/

/-- Proof of `thm:density`, lines 5043-5049: "First, we cover every slot in the forward orientation with
`𝓨 = 𝓣` and `y = r`. Let `R_i = C(J_i)` and `f_i = |R_i|/r`. By the lower bound `e(J_i) ≥ ν`, the bound
on the number of discarded columns, and (eq:dens-cover), at least `νrh − dr − νrh/16 − w₀r^2 ≥ (3/4)νrh`
pairs of `Π(J_i)` lie in `R_i × 𝓥'`, where the inequality follows from `w₀r + d ≤ νh/8`. In
particular, every `f_i` is positive." (`R_i = S.Rfwd ord i`.) -/
def thm_density.forward_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord → ∀ i ∈ Finset.Icc 1 S.Kn,
      S.ν * S.r * S.h - S.d * S.r - S.ν * S.r * S.h / 16 - S.w0 * S.r ^ 2 ≤
        ((hitPairs (S.Rfwd ord i) S.Vr S.t (S.J i)).card : ℝ) ∧
      3 / 4 * S.ν * S.r * S.h ≤ S.ν * S.r * S.h - S.d * S.r - S.ν * S.r * S.h / 16 - S.w0 * S.r ^ 2 ∧
      0 < S.f (S.Rfwd ord) i

/-- Proof of `thm:density`, lines 5051-5056: "If `∑_i f_i ≥ 5L`, then this is the covering we need.
Otherwise, let `Φ = ∑_i 1/f_i`. By the Cauchy-Schwarz inequality, and since `Kν = ε` and
`Kε = 2^9 L^2`, we have `νΦ ≥ νK^2/∑_i f_i > 2^9 L/5 > 1`." -/
def thm_density.cauchy_schwarz : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L →
      S.ν * (S.Kn : ℝ) ^ 2 / ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i ≤ S.ν * S.Φ (S.Rfwd ord) ∧
      2 ^ 9 * (S.L : ℝ) / 5 < S.ν * (S.Kn : ℝ) ^ 2 / ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i ∧
      1 < 2 ^ 9 * (S.L : ℝ) / 5

/-- Proof of `thm:density`, lines 5057-5062: "For `p ∈ 𝓥'`, we define its normalized incidence in slot
`i` by `α_i(p) = |{R ∈ R_i | (R,p) ∈ Π(J_i)}|/|R_i|`. Then `0 ≤ α_i(p) ≤ 1`. Moreover, dividing the
bound on the number of pairs of `Π(J_i)` in `R_i × 𝓥'` by `|R_i|` and summing over `i`, we obtain
`∑_{p,i} α_i(p) ≥ (3/4)νhΦ`." -/
def thm_density.alpha : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      (∀ i ∈ Finset.Icc 1 S.Kn, ∀ p : List V,
        0 ≤ S.alpha (S.Rfwd ord) i p ∧ S.alpha (S.Rfwd ord) i p ≤ 1) ∧
      3 / 4 * S.ν * S.h * S.Φ (S.Rfwd ord) ≤
        ∑ p ∈ S.Vr, ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i p

/-- Proof of `thm:density`, lines 5064-5066: "We now use the ranges in the second orientation. To a
range `Λ`, whose line we denote by `p_Λ ∈ 𝓥'`, we assign the score `ζ(Λ) = ∑_{i∈Λ} α_i(p_Λ)`. Since each
`α_i(p)` is at most one and there are at most `h/80` line-break pairs in this orientation, the scores of
all ranges sum to at least `∑_{p,i} α_i(p) − h/80`." -/
def thm_density.score_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∑ p ∈ S.Vr, ∑ i ∈ Finset.Icc 1 S.Kn, S.alpha (S.Rfwd ord) i p - S.h / 80 ≤
        ∑ xΛ ∈ S.allRanges false, S.score (S.Rfwd ord) xΛ

/-- Proof of `thm:density`, lines 5067-5068: "There are at most `|𝓥'| + h/80 ≤ 81h/80` ranges. Since
every line without a break has one range, and since `h ≥ n_* ≥ 4h₁` by (eq:nstar), there are also at
least `|𝓥'| − h/80 ≥ h/4 ≥ h₁` ranges." (Ranges of the second orientation.) -/
def thm_density.range_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ((S.allRanges false).card : ℝ) ≤ S.Vr.card + S.h / 80 ∧
    (S.Vr.card : ℝ) + S.h / 80 ≤ 81 * S.h / 80 ∧
    (S.Vr.card : ℝ) - S.h / 80 ≤ (S.allRanges false).card ∧
    S.h / 4 ≤ (S.Vr.card : ℝ) - S.h / 80 ∧ S.h1 ≤ S.h / 4

/-- Proof of `thm:density`, line 5070: "We choose `h₁` ranges of largest score. Their mean score is at
least the mean score of all ranges". Formalization: for a set `chosen` of `h₁` ranges of largest score
(`IsChosen`), the mean score `(1/h₁) ∑_{Λ chosen} ζ(Λ)` of the chosen ranges is at least the mean score
of all ranges of the second orientation. (In the case `∑_i f_i < 5L` of the proof, as for
`thm_density.chosen_mean`.) -/
def thm_density.chosen_top_mean : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
        1 / ((S.allRanges false).card : ℝ) * ∑ xΛ ∈ S.allRanges false, S.score (S.Rfwd ord) xΛ ≤
          1 / S.h1 * ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ

/-- Proof of `thm:density`, lines 5069-5075: "We choose `h₁` ranges of largest score. Their mean score
is at least the mean score of all ranges, and so, as `νΦ > 1`,
`(1/h₁) ∑_{Λ chosen} ζ(Λ) ≥ ((3/4)νΦ − 1/80)/(81/80) ≥ (1/2)νΦ`." (In the case `∑_i f_i < 5L`, where `Φ`
is defined.) -/
def thm_density.chosen_mean : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
        (3 / 4 * S.ν * S.Φ (S.Rfwd ord) - 1 / 80) / (81 / 80) ≤
          1 / S.h1 * ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ ∧
        1 / 2 * S.ν * S.Φ (S.Rfwd ord) ≤ (3 / 4 * S.ν * S.Φ (S.Rfwd ord) - 1 / 80) / (81 / 80)

/-- Proof of `thm:density`, lines 5077-5079: "Now we cover every slot in the second orientation, with
the non-empty pieces of the chosen ranges as `𝓨` and with `y = h₁`. ... Since `r ≥ n_* = 16w₀h₁/ν`,
we deduce from (eq:dens-cover) that each slot has at most `νrh₁/8` uncovered incidences."

Formalization: for a set `chosen` of `h₁` ranges of the second orientation (`chosen ⊆ allRanges false`,
`|chosen| = h₁`; the chosen ranges of line 5069 are such a set), `𝓨` the non-empty pieces of the chosen
ranges (`chosenPieces chosen`), any order of examination `ord2` of the crossers in the web of pieces,
and a slot `i ∈ [K]`: the uncovered incidences of the slot, in the form of `eq:dens-cover` (the pairs
of `(𝓨 ∖ C_i) × 𝓑` with a hit of time in `J_i`, where `𝓑 = S.cross false = 𝓣` is the set of crossers of
the second orientation and `C_i = S.C2 chosen ord2 i`), number at most `νrh₁/8`. The second conjunct is
the arithmetic of the deduction: the bound `νh₁r_B/16 + w₀h₁^2` of `eq:dens-cover` with `y = h₁` and
`r_B = r` is at most `νrh₁/8`. -/
def thm_density.second_uncovered : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ chosen : Finset (List V × (ℕ × ℕ)), chosen ⊆ S.allRanges false → (chosen.card : ℝ) = S.h1 →
    ∀ ord2 : ℕ → List (List V), S.IsEnum false true ord2 → ∀ i ∈ Finset.Icc 1 S.Kn,
      ((hitPairs (S.chosenPieces chosen \ S.C2 chosen ord2 i) (S.cross false) S.t (S.J i)).card : ℝ) ≤
        S.ν * S.r * S.h1 / 8 ∧
      S.ν * S.h1 * S.r / 16 + S.w0 * S.h1 ^ 2 ≤ S.ν * S.r * S.h1 / 8

/-- Proof of `thm:density`, lines 5080-5081: "Consider a fixed slot `i`. The chosen ranges containing
`i` contribute to the left-hand side of the next inequality precisely their incidences with the rows in
`R_i`, each weighted by `1/|R_i|`."

Formalization: for a chosen range `Λ` (line `p_Λ`) containing the slot `i`, `α_i(p_Λ)` (the term of `Λ`
on the left-hand side) is the number of rows `R ∈ R_i` that form an incidence of the slot with the piece
of `Λ`, divided by `|R_i|`. An incidence is, as in `eq:dens-cover` for the second covering, a pair of
`𝓨 × 𝓑` with a hit of time in `J_i`, where `𝓨` is the set of non-empty pieces of the chosen ranges
(`chosenPieces chosen`) and `𝓑 = 𝓣` is the set of crossers of the second orientation. (Here `R_i` is
`Rfwd ord i`, the covered set of the forward covering of the slot `i`.) -/
def thm_density.slot_alpha_contrib : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
      ∀ i ∈ Finset.Icc 1 S.Kn, ∀ xΛ ∈ chosen, i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 →
        S.alpha (S.Rfwd ord) i xΛ.1 =
          (((S.Rfwd ord i).filter (fun R' => (S.piece xΛ.1 xΛ.2, R') ∈
              hitPairs (S.chosenPieces chosen) (S.cross false) S.t (S.J i))).card : ℝ) /
            (S.Rfwd ord i).card

/-- Proof of `thm:density`, line 5082: "The covered pieces contribute at most `|C_i|`".

Formalization: the sum of `α_i(p_Λ)` over the chosen ranges `Λ` containing the slot `i` whose piece lies
in the covered set `C_i = S.C2 chosen ord2 i` of the second covering is at most `|C_i|`. -/
def thm_density.slot_alpha_covered : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
      ∀ ord2 : ℕ → List (List V), S.IsEnum false true ord2 → ∀ i ∈ Finset.Icc 1 S.Kn,
        ∑ xΛ ∈ chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 ∧
            S.piece xΛ.1 xΛ.2 ∈ S.C2 chosen ord2 i), S.alpha (S.Rfwd ord) i xΛ.1 ≤
          ((S.C2 chosen ord2 i).card : ℝ)

/-- Proof of `thm:density`, line 5082: "and the uncovered incidences contribute at most
`νh₁/(8f_i)`."

Formalization: the sum of `α_i(p_Λ)` over the chosen ranges `Λ` containing the slot `i` whose piece does
not lie in `C_i = S.C2 chosen ord2 i` (their incidences are the uncovered incidences of the slot) is at
most `νh₁/(8f_i)`. -/
def thm_density.slot_alpha_uncovered : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
      ∀ ord2 : ℕ → List (List V), S.IsEnum false true ord2 → ∀ i ∈ Finset.Icc 1 S.Kn,
        ∑ xΛ ∈ chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2 ∧
            S.piece xΛ.1 xΛ.2 ∉ S.C2 chosen ord2 i), S.alpha (S.Rfwd ord) i xΛ.1 ≤
          S.ν * S.h1 / (8 * S.f (S.Rfwd ord) i)

/-- Proof of `thm:density`, lines 5080-5087: "Consider a fixed slot `i`. The chosen ranges containing
`i` contribute to the left-hand side of the next inequality precisely their incidences with the rows in
`R_i`, each weighted by `1/|R_i|`. The covered pieces contribute at most `|C_i|`, and the uncovered
incidences contribute at most `νh₁/(8f_i)`. Hence, `∑_{Λ chosen, i∈Λ} α_i(p_Λ) ≤ |C_i| + νh₁/(8f_i)`."
(`C_i = S.C2 chosen ord2 i`.) -/
def thm_density.slot_alpha_bound : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
      ∀ ord2 : ℕ → List (List V), S.IsEnum false true ord2 → ∀ i ∈ Finset.Icc 1 S.Kn,
        ∑ xΛ ∈ chosen.filter (fun xΛ => i ∈ Finset.Icc xΛ.2.1 xΛ.2.2), S.alpha (S.Rfwd ord) i xΛ.1 ≤
          ((S.C2 chosen ord2 i).card : ℝ) + S.ν * S.h1 / (8 * S.f (S.Rfwd ord) i)

/-- Proof of `thm:density`, lines 5088-5093: "Summing over `i` and dividing by `h₁`, we obtain
`∑_i b_i ≥ (1/h₁) ∑_{Λ chosen} ζ(Λ) − (ν/8)Φ ≥ (3/8)νΦ > 5L`." Here `b_i = |C_i|/h₁` (line 5078).
(In the case `∑_i f_i < 5L`.) -/
def thm_density.second_sum : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L →
      ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
      ∀ ord2 : ℕ → List (List V), S.IsEnum false true ord2 →
        1 / S.h1 * ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ - S.ν / 8 * S.Φ (S.Rfwd ord) ≤
          ∑ i ∈ Finset.Icc 1 S.Kn, ((S.C2 chosen ord2 i).card : ℝ) / S.h1 ∧
        3 / 8 * S.ν * S.Φ (S.Rfwd ord) ≤
          1 / S.h1 * ∑ xΛ ∈ chosen, S.score (S.Rfwd ord) xΛ - S.ν / 8 * S.Φ (S.Rfwd ord) ∧
        5 * (S.L : ℝ) < 3 / 8 * S.ν * S.Φ (S.Rfwd ord)

/-! ### Steps: construction of the path (lines 5095-5121) -/

/-- Proof of `thm:density`, lines 5095-5098: "In both cases, we have `y ≥ h₁`, since `y = h₁` or
`y = r ≥ n_* ≥ 4h₁` by (eq:nstar)." Formalization: `h₁ ≤ r` (the case `y = h₁` is trivial). -/
def thm_density.y_ge_h1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → S.h1 ≤ S.r

/-- Proof of `thm:density`, lines 5095-5099: "If `∑_i f_i ≥ 5L`, then we use the forward covering, with
`y = r` and `C_i = R_i`. Otherwise, we use the second covering, with `y = h₁`. ... Moreover, the sum
`Σ = ∑_i |C_i|/y` satisfies `Σ ≥ 5L`."

Formalization: `Σ` is `S.covSum fwd 𝓨 y ord`. In the forward covering (`𝓨 = 𝓣`, `y = r`, the
covering `Rfwd` of the order `ord`), `Σ = ∑_i f_i`, and `Σ ≥ 5L` when `∑_i f_i ≥ 5L`. In the second
covering (case `∑_i f_i < 5L`; `𝓨` the non-empty pieces of chosen ranges `IsChosen`, `y = h₁`, an order
`ord2` of the crossers of the web of pieces), `Σ = ∑_i b_i` with `b_i = |C_i|/h₁` (line 5078), and
`Σ ≥ 5L` (by lines 5088-5093). -/
def thm_density.sigma_ge : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ ord : ℕ → List (List V), S.IsEnum true false ord →
      (5 * (S.L : ℝ) ≤ ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i →
        S.covSum true S.T S.r ord = ∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i ∧
        5 * (S.L : ℝ) ≤ S.covSum true S.T S.r ord) ∧
      (∑ i ∈ Finset.Icc 1 S.Kn, S.f (S.Rfwd ord) i < 5 * S.L →
        ∀ chosen : Finset (List V × (ℕ × ℕ)), S.IsChosen (S.Rfwd ord) chosen →
        ∀ ord2 : ℕ → List (List V), S.IsEnum false true ord2 →
          S.covSum false (S.chosenPieces chosen) S.h1 ord2 =
            ∑ i ∈ Finset.Icc 1 S.Kn, ((S.C2 chosen ord2 i).card : ℝ) / S.h1 ∧
          5 * (S.L : ℝ) ≤ S.covSum false (S.chosenPieces chosen) S.h1 ord2)

/-- Proof of `thm:density`, lines 5100-5105: "In the forward covering, we replace every line in a
recorded set for the window `i` by its piece whose range contains `i`, and we delete the line if `i` is
a break. Since a line belongs to at most one recorded set per window, there are at most `y/80`
deletions in total. In the second covering, the elements are already pieces whose ranges contain their
windows. The recorded sets are still sets of chains, since the replacements preserve the first-hit
order and deleting elements preserves the chain condition. These sets are pairwise disjoint within each
window, and together they use at most `2y` pieces, namely at most `y + y/80` in the forward case and at
most `y` in the second. Moreover, within a window, these pieces lie on distinct original lines."

Formalization, for the covering of `IsCovering fwd 𝓨 y ord` and its chains `Ch = S.covChains …`: the
deletions number at most `y/80` (forward case); `Ch` with the set of all pieces used satisfies the
hypotheses of `lem:levels` with `y' = 2y` (chains of the web of pieces, each piece in at most one chain
of each window, at most `2y` pieces); at most `y + y/80` (forward) or `y` (second) pieces are used;
`PiecesOK` (pieces of ranges containing their windows, distinct lines within a window); and the
counts used next: `|Ch|` is at most the number of recorded sets, and the sum of the sizes of the chains
is at least `∑_i |C_i| − y/80` ("Counting the recorded sets and the deletions", line 5107). -/
def thm_density.replace : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)),
      S.IsCovering fwd Ycal y ord →
      (fwd = true →
        (S.deletions true (fun i => (S.cover true false Ycal y i (ord i)).1) : ℝ) ≤ y / 80) ∧
      WindowedWeb.IsLevelsInput (S.pieceWeb fwd) S.w0 (S.covChains fwd Ycal y ord)
        ((S.covChains fwd Ycal y ord).biUnion WebChain.Y) (2 * y) ∧
      (((S.covChains fwd Ycal y ord).biUnion WebChain.Y).card : ℝ) ≤
        (if fwd then y + y / 80 else y) ∧
      S.PiecesOK fwd (S.covChains fwd Ycal y ord) ∧
      ((S.covChains fwd Ycal y ord).card : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).2.length : ℝ) ∧
      ∑ i ∈ Finset.Icc 1 S.Kn, ((S.cover fwd (!fwd) Ycal y i (ord i)).1.card : ℝ) - y / 80 ≤
        (WindowedWeb.chainSizeSum (S.covChains fwd Ycal y ord) : ℝ)

/-- Proof of `thm:density`, lines 5099 and 5107-5111: "Moreover, the sum `Σ = ∑_i |C_i|/y` satisfies
`Σ ≥ 5L`. ... Counting the recorded sets and the deletions, we find that the number `M` of chains and
the sum `s` of their sizes satisfy `M ≤ 16Σ/ν`, `s ≥ (Σ − 1/80)y ≥ (9/10)Σy ≥ 4Ly`."

Formalization: for the covering used (`IsCovering`), with `Σ = S.covSum …` assumed `≥ 5L` (this is how
the covering is chosen, lines 5051 and 5092-5093), `M = |Ch|` and `s = chainSizeSum Ch`. -/
def thm_density.M_s : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)),
      S.IsCovering fwd Ycal y ord → 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord →
      ((S.covChains fwd Ycal y ord).card : ℝ) ≤ 16 * S.covSum fwd Ycal y ord / S.ν ∧
      (S.covSum fwd Ycal y ord - 1 / 80) * y ≤
        (WindowedWeb.chainSizeSum (S.covChains fwd Ycal y ord) : ℝ) ∧
      9 / 10 * S.covSum fwd Ycal y ord * y ≤ (S.covSum fwd Ycal y ord - 1 / 80) * y ∧
      4 * (S.L : ℝ) * y ≤ 9 / 10 * S.covSum fwd Ycal y ord * y

/-- Proof of `thm:density`, lines 5112-5119: "We apply `lem:levels` with `y' = 2y`. The first inequality
in its hypothesis holds since `s ≥ 4Ly`, and the second follows from `h₁ = 2^{11}w₀L^2/ν^2 ≤ y`:
`2w₀L^2(2y)M^2 ≤ (1024w₀L^2/ν^2) yΣ^2 = (1/2)h₁yΣ^2 ≤ (1/2)y^2Σ^2 < s^2`."

Formalization: with `M = |Ch|`, `s = chainSizeSum Ch` and `Σ = covSum` as in `M_s`; the first
conjunct is the first inequality of `lem:levels` (`s ≥ 2Ly'`). -/
def thm_density.levels_hyp : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)),
      S.IsCovering fwd Ycal y ord → 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord →
      2 * (S.L : ℝ) * (2 * y) ≤ (WindowedWeb.chainSizeSum (S.covChains fwd Ycal y ord) : ℝ) ∧
      2 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 * (2 * y) * ((S.covChains fwd Ycal y ord).card : ℝ) ^ 2 ≤
        1024 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 / S.ν ^ 2 * y * S.covSum fwd Ycal y ord ^ 2 ∧
      1024 * (S.w0 : ℝ) * (S.L : ℝ) ^ 2 / S.ν ^ 2 * y * S.covSum fwd Ycal y ord ^ 2 =
        1 / 2 * S.h1 * y * S.covSum fwd Ycal y ord ^ 2 ∧
      1 / 2 * S.h1 * y * S.covSum fwd Ycal y ord ^ 2 ≤
        1 / 2 * y ^ 2 * S.covSum fwd Ycal y ord ^ 2 ∧
      1 / 2 * y ^ 2 * S.covSum fwd Ycal y ord ^ 2 <
        (WindowedWeb.chainSizeSum (S.covChains fwd Ycal y ord) : ℝ) ^ 2

/-- Proof of `thm:density`, lines 5120-5121: "Thus, by `lem:levels,lem:seqpath`, we obtain a path of
well-linked sets of width `w₀` and length `L−2` in the chosen orientation. We use the notation `k_i`,
`U_i`, `S_i`, and `𝓟_i` of the construction before `lem:seqpath`."

Formalization: for the covering used (`IsCovering`, with `Σ ≥ 5L`) and its chains
`Ch = S.covChains …`: by `lem:levels` (and the choice of the sets `U_i`, line 4759) there are states
`s 0, …, s L` of chains of `Ch` forming a sequence, and sets `U_i`, as in the construction before
`lem:seqpath` (`SeqSetting`); and, by `lem:seqpath`, the clusters `S_1, …, S_{L-1}` and the linkages
`𝓟_1, …, 𝓟_{L-2}` of this construction (`seqPath`) form a path of well-linked sets of width `w₀` and
length `L-2` (clusters indexed `1, …, L-1`) in the union of the lines and the crossers of the chosen
orientation, where the lines are the pieces (`(S.pieceWeb fwd).unionGraph`). -/
def thm_density.path : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ycal : Finset (List V)) (y : ℝ) (ord : ℕ → List (List V)),
      S.IsCovering fwd Ycal y ord → 5 * (S.L : ℝ) ≤ S.covSum fwd Ycal y ord →
      ∃ (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
        S.SeqSetting fwd (S.covChains fwd Ycal y ord) s U ∧
        IsWLPath (S.pieceWeb fwd).unionGraph (S.seqPath fwd s U) S.w0 1 (S.L - 1)

/-! ### Steps: verification of (D1)-(D3) (lines 5123-5139) -/

/-- Proof of `thm:density`, lines 5125-5126: "Every path of a linkage `𝓟_i` runs along a piece `b` from
`b[k_i]` to `b[k_{i+1}]`. Since every vertex of a piece lies in a window of its range, and the piece
passes through the windows in their order, the vertices of such a path lie in the windows from `k_i` to
`k_{i+1}`."

Formalization: for `1 ≤ i ≤ L-2`, every vertex of a path of `𝓟_i` (the subpath of a piece `b ∈ U_{i+1}`
from the last vertex of `b[k_i]` to the first vertex of `b[k_{i+1}]`, by the construction before
`lem:seqpath`) lies in a window `I_k` of the web with `k_i ≤ k ≤ k_{i+1}` (window indices in the order
of (O2)). -/
def thm_density.gap_windows : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U → ∀ i ∈ Finset.Ico 1 (S.L - 1), ∀ Q ∈ (S.seqPath fwd s U).P i,
        ∀ v ∈ Q, ∃ k ∈ Finset.Icc (s i).c.k (s (i + 1)).c.k, v ∈ (S.web fwd).I k

/-- Proof of `thm:density`, lines 5123-5127: "By `lem:seqpath`(i), every cluster lies in its window.
Every path of a linkage `𝓟_i` runs along a piece `b` from `b[k_i]` to `b[k_{i+1}]`. Since every vertex of
a piece lies in a window of its range, and the piece passes through the windows in their order, the
vertices of such a path lie in the windows from `k_i` to `k_{i+1}`. Hence, all vertices of the resulting
path of well-linked sets lie in the windows from `k₁` to `k_{L−1}`, in the order of (O2)."

Formalization: every vertex of the union `D(𝓢,𝓟)` (clusters `S₁, …, S_{L-1}`) lies in a window `I_k` of
the web with `k₁ ≤ k ≤ k_{L-1}` (window indices in the order of (O2)). -/
def thm_density.windows_span : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U →
      ∀ v ∈ ((S.seqPath fwd s U).part 1 (S.L - 1)).verts,
        ∃ k ∈ Finset.Icc (s 1).c.k (s (S.L - 1)).c.k, v ∈ (S.web fwd).I k

/-- Proof of `thm:density`, line 5128: "For a piece `z ∈ U₁` on an original line `x`, we have
`z[k₁] = x[k₁]`, and the first vertex of `x[k₁]` is the corresponding input of `S₁`." Together with the
symmetric statement used at line 5130 ("Symmetrically, on the original line of a piece in `U_L`, ... the
corresponding output of `S_{L−1}`").

Formalization: for `z ∈ U₁` and a line `x` of the orientation that shares a vertex with `z` (the original
line of `z`), the part of `z` in the window `k₁` (in the web of pieces) equals the part `x[k₁]` of `x` (in
the web of lines), and `x[k₁]` has a first vertex, which lies in `A(S₁)`; for `z ∈ U_L` and its line `x`,
`z[k_{L-1}] = x[k_{L-1}]`, and `x[k_{L-1}]` has a last vertex, which lies in `B(S_{L-1})`. The existence
of the first (last) vertex is part of the statement: the definite article ("the first vertex of `x[k₁]`")
presupposes it, and the paper has it from line 4762 of the construction before `lem:seqpath`, whose
notation the proof uses (line 5121): "for every line `a ∈ U_i ∪ U_{i+1}`, the subpath `a[k_i]` is
non-empty" (the claim `sec_chains_clusters.pieces_nonempty`, in the web of pieces, with `i = 1` for `U₁`
and `i = L-1` for `U_L`). -/
def thm_density.D1_inputs : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U →
      (∀ z ∈ U 1, ∀ x ∈ S.lines fwd, (∃ v ∈ z, v ∈ x) →
        (S.pieceWeb fwd).piece z (s 1).c.k = (S.web fwd).piece x (s 1).c.k ∧
        ∃ c, ((S.web fwd).piece x (s 1).c.k).head? = some c ∧ c ∈ (S.seqPath fwd s U).A 1) ∧
      (∀ z ∈ U S.L, ∀ x ∈ S.lines fwd, (∃ v ∈ z, v ∈ x) →
        (S.pieceWeb fwd).piece z (s (S.L - 1)).c.k = (S.web fwd).piece x (s (S.L - 1)).c.k ∧
        ∃ c, ((S.web fwd).piece x (s (S.L - 1)).c.k).getLast? = some c ∧
          c ∈ (S.seqPath fwd s U).B (S.L - 1))

/-- Proof of `thm:density`, lines 5128-5131: "For a piece `z ∈ U₁` on an original line `x`, we have
`z[k₁] = x[k₁]`, and the first vertex of `x[k₁]` is the corresponding input of `S₁`. By (O2), every
earlier vertex of `x` lies in a window before `k₁` or in no window. Symmetrically, on the original line
of a piece in `U_L`, every vertex after the corresponding output of `S_{L−1}` lies in a window after
`k_{L−1}` or in no window. Since the pieces in `U₁` lie on distinct original lines, and so do the pieces
in `U_L`, we obtain (D1) from `lem:seqpath`(ii)."

Formalization: (D1) for the lines `𝓐`, and the two statements on earlier and later vertices, for every
line `x` and every vertex of `x` in `A(S₁)` (resp. `B(S_{L-1})`). -/
def thm_density.D1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U →
      EnteredD1 (S.seqPath fwd s U) S.w0 1 (S.L - 1) (S.lines fwd) ∧
      (∀ x ∈ S.lines fwd, ∀ c ∈ (S.seqPath fwd s U).A 1, c ∈ x → ∀ u, Precedes x u c →
        (∃ k ∈ Finset.Icc 1 S.Kn, k < (s 1).c.k ∧ u ∈ (S.web fwd).I k) ∨
        (∀ k ∈ Finset.Icc 1 S.Kn, u ∉ (S.web fwd).I k)) ∧
      (∀ x ∈ S.lines fwd, ∀ c ∈ (S.seqPath fwd s U).B (S.L - 1), c ∈ x → ∀ u, Precedes x c u →
        (∃ k ∈ Finset.Icc 1 S.Kn, (s (S.L - 1)).c.k < k ∧ u ∈ (S.web fwd).I k) ∨
        (∀ k ∈ Finset.Icc 1 S.Kn, u ∉ (S.web fwd).I k))

/-- Proof of `thm:density`, line 5132: "Since the windows are pairwise disjoint, these earlier and later
vertices do not lie on the path of well-linked sets, which proves (D2)." -/
def thm_density.D2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U → EnteredD2 (S.seqPath fwd s U) 1 (S.L - 1) (S.lines fwd)

/-- Proof of `thm:density`, line 5134: "For (D3), note that at most `w₀L` pieces occur in
`U₁ ∪ ⋯ ∪ U_L`." Formalization: in the setting of the verification of (D1)-(D3) (`SeqSetting`), the union
of the sets `U 1, …, U L` has at most `w₀ L` elements. -/
def thm_density.D3_pieces : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U → ((Finset.Icc 1 S.L).biUnion U).card ≤ S.w0 * S.L

/-- Proof of `thm:density`, line 5135: "By (eq:dens-piece), at most `w₀Lρr_B = r_B/8` paths of `𝓑` meet
them." Formalization: the crossers that meet a piece of `U₁ ∪ ⋯ ∪ U_L` (share a vertex with
`V(U₁ ∪ ⋯ ∪ U_L)`, the union of the vertex sets of these pieces) number at most `w₀ L ρ r_B`, and
`w₀ L ρ r_B = r_B/8`. -/
def thm_density.D3_meet : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U →
      (((S.cross fwd).filter (fun b =>
          ¬ Disjoint b.toFinset (linkVerts ((Finset.Icc 1 S.L).biUnion U)))).card : ℝ) ≤
          S.w0 * S.L * S.ρ * S.rB fwd ∧
        (S.w0 : ℝ) * S.L * S.ρ * S.rB fwd = S.rB fwd / 8

/-- Proof of `thm:density`, lines 5136-5137: "Every other path of `𝓑` misses the constructed path.
Indeed, such a path misses these pieces, and it misses the crossers in the clusters, since each of these
crossers lies on a path of `𝓑` that meets one of these pieces, and the paths of `𝓑` are pairwise
disjoint." Formalization: every crosser that meets no piece of `U₁ ∪ ⋯ ∪ U_L` (has no vertex in
`V(U₁ ∪ ⋯ ∪ U_L)`) has no vertex in the union `D(𝓢,𝓟)` of the constructed path of well-linked sets
(clusters `S₁, …, S_{L-1}`). -/
def thm_density.D3_others_miss : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U →
      (S.cross fwd).filter (fun b => Disjoint b.toFinset (linkVerts ((Finset.Icc 1 S.L).biUnion U))) ⊆
        (S.cross fwd).filter (fun P => Disjoint P.toFinset ((S.seqPath fwd s U).part 1 (S.L - 1)).verts)

/-- Proof of `thm:density`, line 5138: "Since `|𝓑| ≥ 7r_B/8`, and since `r_B ≥ n_* ≥ 4w₀` by
(eq:nstar), at least `7r_B/8 − r_B/8 = 3r_B/4 ≥ w₀` paths of `𝓑` miss the constructed path".
Formalization: the computation of this sentence, `7r_B/8 − r_B/8 = 3r_B/4` and `w₀ ≤ 3r_B/4`, in either
orientation. -/
def thm_density.D3_count : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid → ∀ fwd : Bool,
    7 * S.rB fwd / 8 - S.rB fwd / 8 = 3 * S.rB fwd / 4 ∧ (S.w0 : ℝ) ≤ 3 * S.rB fwd / 4

/-- Proof of `thm:density`, lines 5134-5138: "For (D3), note that at most `w₀L` pieces occur in
`U₁ ∪ ⋯ ∪ U_L`. By (eq:dens-piece), at most `w₀Lρr_B = r_B/8` paths of `𝓑` meet them. Every other path of
`𝓑` misses the constructed path. Indeed, such a path misses these pieces, and it misses the crossers in
the clusters, since each of these crossers lies on a path of `𝓑` that meets one of these pieces, and the
paths of `𝓑` are pairwise disjoint. Since `|𝓑| ≥ 7r_B/8`, and since `r_B ≥ n_* ≥ 4w₀` by (eq:nstar), at
least `7r_B/8 − r_B/8 = 3r_B/4 ≥ w₀` paths of `𝓑` miss the constructed path, which proves (D3)." -/
def thm_density.D3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S : thm_density.Setup V), S.Valid →
    ∀ (fwd : Bool) (Ch : Finset (WebChain V)) (s : ℕ → WebState V) (U : ℕ → Finset (List V)),
      S.SeqSetting fwd Ch s U → MissedD3 (S.seqPath fwd s U) S.w0 1 (S.L - 1) (S.cross fwd)

/-! ## `cor:timed-dense` (lines 5145-5151) and its proof (lines 5253-5281) -/

/-- `cor:timed-dense`, lines 5145-5151: "Let `w₀ ≥ 1` and `L ≥ 3` be integers, let `δ > 0` be such that
`1/δ` is an integer, and let the parameters be as in (eq:dense-params) and (eq:gamma) at `(w₀,L,δ)`. Let
`𝓠` be a linkage, and let `𝓡` be a `𝓠`-minimal linkage of order `c`. Let `𝓣` and `𝓥` consist of subpaths
of distinct members of `𝓡` and `𝓠`, respectively. Suppose that `|𝓣| ≥ n_*`, `|𝓥| ≥ γc`, and at least
`δ|𝓣||𝓥|` pairs in `𝓣 × 𝓥` meet. Then `D(𝓣 ∪ 𝓥)` contains a path of well-linked sets of width `w₀` and
length `L−2` that is entered along one of `𝓣` and `𝓥` and missed by the other (see `def:entered`)."

Formalization: `𝓡, 𝓠` are linkages of a digraph `D` with `𝓡` `𝓠`-minimal (`IsMinimalPair D R Q`),
`|𝓡| = c`; `SubpathsOfDistinct T R` and `SubpathsOfDistinct C Q`; "pairs ... meet" is `meetPairs`. -/
def cor_timed_dense : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T C : Finset (List V)) (c : ℕ),
    IsMinimalPair D R Q → R.card = c → SubpathsOfDistinct T R → SubpathsOfDistinct C Q →
    densNStar w0 L δ ≤ T.card → densGamma w0 L δ * c ≤ C.card →
    δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) →
    HasEnteredEither (linkGraph (T ∪ C)) w0 (L - 2) T C

/-- Proof of `cor:timed-dense`, line 5280 (tacit): "Hence, `thm:density` applies to `𝓣`, `𝓥`, and `t`"
requires `𝓣` and `𝓥` to be linkages; they are, since they consist of subpaths of distinct members of the
linkages `𝓡` and `𝓠`. -/
def cor_timed_dense.linkages : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T C : Finset (List V)),
    IsMinimalPair D R Q → SubpathsOfDistinct T R → SubpathsOfDistinct C Q →
    IsLinkage D T ∧ IsLinkage D C

/-- Proof of `cor:timed-dense`, lines 5255-5259: "we consider the chain of cuts `Ω_i` of the residual
digraph `𝓝` of `𝓡` and `D(𝓠)` given by `lem:chain-of-cuts`. We extend this chain by the empty set below
its index range and by `V(𝓝)` above it. Let `t(v)` be the first index `i` with `v^+ ∈ Ω_i`. ... Since
the cuts are nested, we have `{v | t(v) ≤ i} = Bef(Ω_i)`."

Formalization: for a chain of cuts `Ω 0, …, Ω M` (`IsCutChain`), the extended chain `Om` consists of
nested cuts (tacit: `∅` and `V(𝓝)` are cuts), and `{v ∈ V(Γ) | t(v) ≤ i} = Bef(Ω_i)` for every integer
`i` (the time is defined on `V(Γ)`, `Γ = D(𝓡 ∪ D(𝓠))`). -/
def cor_timed_dense.time_def : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R : Finset (List V)) (M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → IsCutChain R (linkGraph Q) M Ω →
    (∀ i : ℤ, IsCut R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)) ∧
    (∀ i j : ℤ, i ≤ j → cor_timed_dense.Om R Q M Ω i ⊆ cor_timed_dense.Om R Q M Ω j) ∧
    ∀ i : ℤ, (linkUnion R (linkGraph Q)).verts.filter (fun v => cor_timed_dense.tm R Q M Ω v ≤ i) =
      befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)

/-- Proof of `cor:timed-dense`, line 5260: "By `lem:order-at-cut`, these sets meet every path of `𝓡` in
a prefix, and every subpath of a path of `𝓠` that avoids `X_i = X(Ω_i)` in a suffix, where
`|X_i| ≤ c`." -/
def cor_timed_dense.prefix_suffix : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R : Finset (List V)) (c M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → R.card = c → IsCutChain R (linkGraph Q) M Ω → ∀ i : ℤ,
      (∀ P ∈ R, IsPrefixSet P (P.toFinset ∩ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i))) ∧
      (∀ P ∈ Q, ∀ P' : List V, IsSubpath P P' →
        Disjoint P'.toFinset (xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)) →
        IsSuffixSet P' (P'.toFinset ∩ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i))) ∧
      (xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)).card ≤ c

/-- Proof of `cor:timed-dense`, line 5261: "The same holds for the paths of `𝓣` and for the paths of `𝓥`
that avoid `X_i`, since they are subpaths of paths of `𝓡` and `𝓠`, respectively." -/
def cor_timed_dense.subpaths : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T C : Finset (List V)) (c M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → R.card = c → SubpathsOfDistinct T R → SubpathsOfDistinct C Q →
    IsCutChain R (linkGraph Q) M Ω → ∀ i : ℤ,
      (∀ P ∈ T, IsPrefixSet P (P.toFinset ∩ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i))) ∧
      (∀ P ∈ C, Disjoint P.toFinset (xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)) →
        IsSuffixSet P (P.toFinset ∩ befSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)))

/-- Proof of `cor:timed-dense`, line 5262: "Hence, `t` satisfies (G1) and (G3) of `thm:density` with
`ξ = c`." Formalization: (G1) for the rows `𝓣`, and the second alternative of (G3) with `X_i = X(Ω_i)`
and `ξ = c`. -/
def cor_timed_dense.G1_G3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T C : Finset (List V)) (c M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → R.card = c → SubpathsOfDistinct T R → SubpathsOfDistinct C Q →
    IsCutChain R (linkGraph Q) M Ω →
    (∀ P ∈ T, NondecAlong (cor_timed_dense.tm R Q M Ω) P) ∧
    ∀ i : ℤ, ((xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)).card : ℝ) ≤ c ∧
      ∀ P ∈ C, Disjoint P.toFinset (xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω i)) →
        SublevelIsSuffix (cor_timed_dense.tm R Q M Ω) i P

/-- Proof of `cor:timed-dense`, lines 5264-5267: "Let `(u,v) ∉ E(𝓠)` be an arc of a row. By
`lem:chain-of-cuts`, there is an index `j` with `u^+ ∈ Ω_j` and `v^- ∉ Ω_j`. Since `(v^+,v^-)` is an arc
of type (N1) of the residual digraph and `Ω_j` is a cut, we also have `v^+ ∉ Ω_j`, and hence
`t(u) ≤ j < t(v)`." (Rows are the paths of `𝓣`; the chain of cuts is that of `lem:chain-of-cuts`.) -/
def cor_timed_dense.row_arc_raises : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T : Finset (List V)) (M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → SubpathsOfDistinct T R →
    IsCutChain R (linkGraph Q) M Ω → SeparatesRowArcs R (linkGraph Q) M Ω →
    ∀ P ∈ T, ∀ e ∈ (listGraph P).arcs, e ∉ (linkGraph Q).arcs →
      cor_timed_dense.tm R Q M Ω e.1 < cor_timed_dense.tm R Q M Ω e.2

/-- Proof of `cor:timed-dense`, lines 5268-5269: "Thus, every arc of a segment of a row on which `t` is
constant belongs to `𝓠`. Such a segment meets at most one path of `𝓠`, and hence at most one path of
`𝓥`." (A segment is a subpath of a row of `𝓣`.) -/
def cor_timed_dense.constant_segment : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T C : Finset (List V)) (M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → SubpathsOfDistinct T R → SubpathsOfDistinct C Q →
    IsCutChain R (linkGraph Q) M Ω → SeparatesRowArcs R (linkGraph Q) M Ω →
    ∀ P ∈ T, ∀ σ : List V, IsSubpath P σ →
      (∀ u ∈ σ, ∀ v ∈ σ, cor_timed_dense.tm R Q M Ω u = cor_timed_dense.tm R Q M Ω v) →
      (∀ e ∈ (listGraph σ).arcs, e ∈ (linkGraph Q).arcs) ∧
      (Q.filter (fun P' => ∃ v ∈ σ, v ∈ P')).card ≤ 1 ∧
      (C.filter (fun P' => ∃ v ∈ σ, v ∈ P')).card ≤ 1

/-- Proof of `cor:timed-dense`, line 5270: "By (G1), the vertices of time `i` on a row form such a
segment, and therefore `|Π({i})| ≤ r` for every `i`." -/
def cor_timed_dense.Pi_le_r : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R T C : Finset (List V)) (M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → SubpathsOfDistinct T R → SubpathsOfDistinct C Q →
    IsCutChain R (linkGraph Q) M Ω → SeparatesRowArcs R (linkGraph Q) M Ω →
    ∀ i : ℤ, (hitPairs T C (cor_timed_dense.tm R Q M Ω) {i}).card ≤ T.card

/-- Proof of `cor:timed-dense`, lines 5272-5277: "Since `r = |𝓣| ≤ |𝓡| = c`, and since `w₀ ≤ K` by
(eq:nstar), we have `8(w₀r + c(K+1))/ν ≤ 24Kc/ν ≤ γc ≤ h`. Together with `r ≥ n_*`, this proves
(G4)." (The last sentence is the combination with the hypothesis `|𝓣| ≥ n_*`.) -/
def cor_timed_dense.G4 : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
  ∀ (V : Type) [DecidableEq V] (R T C : Finset (List V)) (c : ℕ),
    R.card = c → SubpathsOfDistinct T R → densGamma w0 L δ * c ≤ C.card →
    (T.card : ℝ) ≤ c ∧
    8 * ((w0 : ℝ) * T.card + c * (densK w0 L δ + 1)) / densNu w0 L δ ≤
      24 * densK w0 L δ * c / densNu w0 L δ ∧
    24 * densK w0 L δ * c / densNu w0 L δ ≤ densGamma w0 L δ * c ∧
    densGamma w0 L δ * c ≤ C.card

/-- Proof of `cor:timed-dense`, line 5278: "Moreover, `νh ≥ 1` by the same display, so the bound
`|Π({i})| ≤ r` implies (G2)." Formalization: from `r ≥ n_*` and the display
`8(w₀r + c(K+1))/ν ≤ h`, and the bound `|Π({i})| ≤ r`. -/
def cor_timed_dense.G2 : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
  ∀ (V : Type) [DecidableEq V] (T C : Finset (List V)) (t : V → ℤ) (c : ℕ),
    densNStar w0 L δ ≤ T.card →
    8 * ((w0 : ℝ) * T.card + c * (densK w0 L δ + 1)) / densNu w0 L δ ≤ C.card →
    (∀ i : ℤ, (hitPairs T C t {i}).card ≤ T.card) →
    1 ≤ densNu w0 L δ * C.card ∧
    ∀ i : ℤ, ((hitPairs T C t {i}).card : ℝ) ≤ densNu w0 L δ * T.card * C.card

/-! ## `fig:residual-clock` (lines 5153-5251), caption claims -/

/-- `fig:residual-clock`, caption: "The rows `R₁ = (a₁,…,a₅)` and `R₂ = (b₁,…,b₅)` (blue) form a
`𝓠`-minimal linkage `𝓡`, where `𝓠` consists of the columns `Q₁ = (f₁,a₄,c₁,b₂,g₁)`, `Q₂ = (a₂,a₃,d₂)`,
and `Q₃ = (h₁,b₄,e₁,a₁)` (orange)." In the digraph `D(𝓡 ∪ 𝓠)` of the figure, `𝓡` and `𝓠` are linkages
and `𝓡` is `𝓠`-minimal. -/
def fig_residual_clock.Q_minimal : Prop :=
  IsMinimalPair Paper.Defs.fig_residual_clock.D Paper.Defs.fig_residual_clock.R
    Paper.Defs.fig_residual_clock.Q

/-- `fig:residual-clock`, caption: "The arc `(a₂,a₃)` belongs to `R₁` and to `Q₂` (drawn doubled)". -/
def fig_residual_clock.shared_arc : Prop :=
  (2, 3) ∈ (listGraph Paper.Defs.fig_residual_clock.R1).arcs ∧
    (2, 3) ∈ (listGraph Paper.Defs.fig_residual_clock.Q2).arcs

/-- `fig:residual-clock`, caption: "and `D(𝓡 ∪ 𝓠)` contains the cycle
`a₁,a₂,a₃,a₄,c₁,b₂,b₃,b₄,e₁,a₁`, so it has no topological order." -/
def fig_residual_clock.cycle : Prop :=
  IsCycle Paper.Defs.fig_residual_clock.D [1, 2, 3, 4, 11, 7, 8, 9, 13] ∧
    ¬ ∃ t : ℕ → ℕ, IsTopologicalOrder Paper.Defs.fig_residual_clock.D t

/-- `fig:residual-clock`, caption: "The hits are black": the common vertices of a row and a column are
`a₁, a₂, a₃, a₄, b₂, b₄` (the black vertices of the drawing). -/
def fig_residual_clock.hits : Prop :=
  linkVerts Paper.Defs.fig_residual_clock.R ∩ linkVerts Paper.Defs.fig_residual_clock.Q =
    {1, 2, 3, 4, 7, 9}

/-- `fig:residual-clock`, caption: "The time comes from a chain of cuts `∅ = Ω₀ ⊆ ⋯ ⊆ Ω₉ = V(𝓝)` of the
residual digraph `𝓝` of `𝓡` and `D(𝓠)` as in `lem:chain-of-cuts`. Each vertex `v` is drawn above its
time `t(v)`, the first index `i` with `v^+ ∈ Ω_i`."

Formalization: the chain `Ω` (see `Paper.Defs.fig_residual_clock.Ω` for the reading) is a chain of cuts
with the separation property of `lem:chain-of-cuts`, and the first index of every vertex is its drawn
time. -/
def fig_residual_clock.chain : Prop :=
  IsCutChain Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q) 9
      Paper.Defs.fig_residual_clock.Ω ∧
    SeparatesRowArcs Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q) 9
      Paper.Defs.fig_residual_clock.Ω ∧
    ∀ v ∈ Paper.Defs.fig_residual_clock.D.verts,
      cor_timed_dense.tm Paper.Defs.fig_residual_clock.R Paper.Defs.fig_residual_clock.Q 9
        Paper.Defs.fig_residual_clock.Ω v = Paper.Defs.fig_residual_clock.t v

/-- `fig:residual-clock`, caption: "Every arc of a row raises the time, as the proof of
`cor:timed-dense` shows for the arcs outside `𝓠`." -/
def fig_residual_clock.row_arcs_raise : Prop :=
  ∀ e ∈ (linkGraph Paper.Defs.fig_residual_clock.R).arcs,
    Paper.Defs.fig_residual_clock.t e.1 < Paper.Defs.fig_residual_clock.t e.2

/-- `fig:residual-clock`, caption: "Every arc of a column keeps or lowers the time, except the arc
`(a₂,a₃)`, which raises it." -/
def fig_residual_clock.column_arcs : Prop :=
  (∀ e ∈ (linkGraph Paper.Defs.fig_residual_clock.Q).arcs, e ≠ (2, 3) →
    Paper.Defs.fig_residual_clock.t e.2 ≤ Paper.Defs.fig_residual_clock.t e.1) ∧
  Paper.Defs.fig_residual_clock.t 2 < Paper.Defs.fig_residual_clock.t 3

/-- `fig:residual-clock`, caption: "The set `{v | t(v) ≤ 3} = Bef(Ω₃)` (gray) meets each row in a
prefix and each column that avoids `X(Ω₃) = {a₃}` (purple ring) in a suffix, as in
`lem:order-at-cut`." -/
def fig_residual_clock.bef3 : Prop :=
  befSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
      (Paper.Defs.fig_residual_clock.Ω 3) =
    Paper.Defs.fig_residual_clock.D.verts.filter (fun v => Paper.Defs.fig_residual_clock.t v ≤ 3) ∧
  xSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
      (Paper.Defs.fig_residual_clock.Ω 3) = {3} ∧
  (∀ P ∈ Paper.Defs.fig_residual_clock.R, IsPrefixSet P (P.toFinset ∩
    befSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
      (Paper.Defs.fig_residual_clock.Ω 3))) ∧
  (∀ P ∈ Paper.Defs.fig_residual_clock.Q, Disjoint P.toFinset
      (xSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
        (Paper.Defs.fig_residual_clock.Ω 3)) →
    IsSuffixSet P (P.toFinset ∩
      befSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
        (Paper.Defs.fig_residual_clock.Ω 3)))

/-- `fig:residual-clock`, caption: "It meets `Q₂` in `{a₂,d₂}`, which is not a suffix: the cut `Ω₃`
contains `a₂^+`, and hence also `a₃^-` by the arc `(a₂^+,a₃^-)` of type (N4), but it does not contain
`a₃^+`." -/
def fig_residual_clock.Q2_not_suffix : Prop :=
  Paper.Defs.fig_residual_clock.Q2.toFinset ∩
      befSet Paper.Defs.fig_residual_clock.R (linkGraph Paper.Defs.fig_residual_clock.Q)
        (Paper.Defs.fig_residual_clock.Ω 3) = {2, 12} ∧
  ¬ IsSuffixSet Paper.Defs.fig_residual_clock.Q2 {2, 12} ∧
  auxPos 2 ∈ Paper.Defs.fig_residual_clock.Ω 3 ∧
  (auxPos 2, auxNeg 3) ∈ resN4 (linkGraph Paper.Defs.fig_residual_clock.Q) ∧
  auxNeg 3 ∈ Paper.Defs.fig_residual_clock.Ω 3 ∧ auxPos 3 ∉ Paper.Defs.fig_residual_clock.Ω 3

/-- `fig:residual-clock`, caption: "By the same argument, an arc `(x,y)` of a column, whether or not it
lies on a row, raises the time only if `y ∈ X(Ω_{t(x)})`."

Formalization (general, in the setting of the caption): for a minimal pair `𝓡, 𝓠` and a chain of cuts
as in `lem:chain-of-cuts` with the time `t` of `cor:timed-dense`, every arc `(x,y)` of `D(𝓠)` with
`t(x) < t(y)` has `y ∈ X(Ω_{t(x)})`. -/
def fig_residual_clock.raise_only_if_X : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R : Finset (List V)) (M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → IsCutChain R (linkGraph Q) M Ω → SeparatesRowArcs R (linkGraph Q) M Ω →
    ∀ e ∈ (linkGraph Q).arcs, cor_timed_dense.tm R Q M Ω e.1 < cor_timed_dense.tm R Q M Ω e.2 →
      e.2 ∈ xSet R (linkGraph Q) (cor_timed_dense.Om R Q M Ω (cor_timed_dense.tm R Q M Ω e.1))

/-- `fig:residual-clock`, caption: "In this case, `y` is a hit, since `X(Ω_{t(x)}) ⊆ V(𝓡)` by
`lem:order-at-cut`(iii)." Formalization (general, as `raise_only_if_X`): the head `y` lies on a row and
on a column. -/
def fig_residual_clock.raised_head_hit : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (Q R : Finset (List V)) (M : ℕ)
    (Ω : ℕ → Finset (V × Bool)),
    IsMinimalPair D R Q → IsCutChain R (linkGraph Q) M Ω → SeparatesRowArcs R (linkGraph Q) M Ω →
    ∀ e ∈ (linkGraph Q).arcs, cor_timed_dense.tm R Q M Ω e.1 < cor_timed_dense.tm R Q M Ω e.2 →
      e.2 ∈ linkVerts R ∧ e.2 ∈ linkVerts Q

/-- `fig:residual-clock`, caption: "As in the proof of `cor:timed-dense`, the vertices of time at most
`i` meet the rows and the columns as the gray set does, for every threshold `i`. Hence, the time `t`
satisfies (G1) and the second alternative of (G3) of `thm:density` with `X_i = X(Ω_i)`." (Rows `𝓡`,
columns `𝓠`, `Ω_i` the extended chain.) -/
def fig_residual_clock.G1_G3 : Prop :=
  (∀ i : ℤ,
    (∀ P ∈ Paper.Defs.fig_residual_clock.R,
      IsPrefixSet P (P.toFinset.filter (fun v => Paper.Defs.fig_residual_clock.t v ≤ i))) ∧
    ∀ P ∈ Paper.Defs.fig_residual_clock.Q,
      Disjoint P.toFinset (xSet Paper.Defs.fig_residual_clock.R
        (linkGraph Paper.Defs.fig_residual_clock.Q)
        (cor_timed_dense.Om Paper.Defs.fig_residual_clock.R Paper.Defs.fig_residual_clock.Q 9
          Paper.Defs.fig_residual_clock.Ω i)) →
      SublevelIsSuffix Paper.Defs.fig_residual_clock.t i P) ∧
  (∀ P ∈ Paper.Defs.fig_residual_clock.R, NondecAlong Paper.Defs.fig_residual_clock.t P)

/-! ## `obs:dens-rows` (lines 5286-5290) -/

/-- `obs:dens-rows`, line 5289, the proof of the observation: "Indeed, the mean number of columns met by
these rows is at least the mean over all rows." Formalization: for the kept rows `T'`
(`IsTopRows T C T' n`, `1 ≤ n ≤ |𝓣|`), the mean of `colDeg C P` (the number of columns met by `P`) over
`P ∈ T'` is at least its mean over `P ∈ T`. -/
def obs_dens_rows.mean : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T C T' : Finset (List V)) (n : ℕ),
    IsLinkage D T → IsLinkage D C → 1 ≤ n → n ≤ T.card → IsTopRows T C T' n →
    1 / (T.card : ℝ) * ∑ P ∈ T, (colDeg C P : ℝ) ≤ 1 / (n : ℝ) * ∑ P ∈ T', (colDeg C P : ℝ)

/-- `obs:dens-rows`, lines 5286-5290: "Let `𝓣` and `𝓥` be linkages, and let `n` be an integer with
`1 ≤ n ≤ |𝓣|`. If we keep only the `n` rows of `𝓣` that meet the most columns of `𝓥`, then we retain at
least `n/|𝓣|` times the original number of pairs in `𝓣 × 𝓥` that meet. Indeed, the mean number of
columns met by these rows is at least the mean over all rows." (The kept rows are any `T'` with
`IsTopRows T C T' n`; the last sentence is the proof.) -/
def obs_dens_rows : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T C T' : Finset (List V)) (n : ℕ),
    IsLinkage D T → IsLinkage D C → 1 ≤ n → n ≤ T.card → IsTopRows T C T' n →
    (n : ℝ) / T.card * (meetPairs T C).card ≤ (meetPairs T' C).card

/-! ## `cor:acyclic` (lines 5295-5300) and its proof (lines 5302-5312) -/

/-- `cor:acyclic`, lines 5295-5300: "Let `w₀ ≥ 1` and `L ≥ 3` be integers, let `δ > 0` be such that `1/δ`
is an integer, and let the parameters be as in (eq:dense-params) at `(w₀,L,δ)`. Let `𝓣` and `𝓥` be
linkages in a digraph such that `D(𝓣 ∪ 𝓥)` is acyclic, where a path of `𝓣` and a path of `𝓥` may share
vertices and arcs. Suppose that `|𝓣| ≥ n_*` and `|𝓥| ≥ h_M`, and that at least `δ|𝓣||𝓥|` pairs in
`𝓣 × 𝓥` meet. Then `D(𝓣 ∪ 𝓥)` contains a path of well-linked sets of width `w₀` and length `L−2` that is
entered along one of `𝓣` and `𝓥` and missed by the other (see `def:entered`)." -/
def cor_acyclic : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T C : Finset (List V)),
    IsLinkage D T → IsLinkage D C → IsAcyclic (linkGraph (T ∪ C)) →
    densNStar w0 L δ ≤ T.card → densHM w0 L δ ≤ C.card →
    δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) →
    HasEnteredEither (linkGraph (T ∪ C)) w0 (L - 2) T C

/-- Proof of `cor:acyclic`, lines 5303-5304 and 5309: "let `𝓣'` consist of the `r = n_*` rows of `𝓣` that
meet the most columns. By `obs:dens-rows`, the mean number of columns met by a row of `𝓣'` is at least
`δh`." and "Finally, (G5) follows from the lower bound on the mean number of columns met by a row of
`𝓣'`." (Both conclusions.) -/
def cor_acyclic.rows : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ →
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T C T' : Finset (List V)) (n : ℕ),
    IsLinkage D T → IsLinkage D C → densNStar w0 L δ ≤ T.card →
    δ * T.card * C.card ≤ ((meetPairs T C).card : ℝ) →
    (n : ℝ) = densNStar w0 L δ → IsTopRows T C T' n →
    δ * C.card ≤ ((meetPairs T' C).card : ℝ) / T'.card ∧
    δ * T'.card * C.card ≤ ((meetPairs T' C).card : ℝ)

/-- Proof of `cor:acyclic`, line 5305: "We choose an injective topological numbering of the acyclic
digraph `D(𝓣' ∪ 𝓥)` as the time `t`." Formalization: such a numbering exists (with values in `ℕ`), for
`𝓣' ⊆ 𝓣` (tacitly, `D(𝓣' ∪ 𝓥)` is acyclic as a subgraph of `D(𝓣 ∪ 𝓥)`). -/
def cor_acyclic.time : Prop :=
  ∀ (V : Type) [DecidableEq V] (T C T' : Finset (List V)),
    T' ⊆ T → IsAcyclic (linkGraph (T ∪ C)) → ∃ t : V → ℕ, IsTopologicalOrder (linkGraph (T' ∪ C)) t

/-- Proof of `cor:acyclic`, line 5306: "This time is increasing along both linkages, so (G1) and (G3) of
`thm:density` hold." Formalization: for a topological numbering of `D(𝓣' ∪ 𝓥)`, the time is
increasing along every path of `𝓣'` and of `𝓥` (`t x < t y` whenever `x` precedes `y` on the path;
first conjunct), and hence non-decreasing along every path of `𝓣'` ((G1)) and of `𝓥` ((G3) by its
first alternative). -/
def cor_acyclic.G1_G3 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T' C : Finset (List V)) (t : V → ℕ),
    IsLinkage D T' → IsLinkage D C → IsTopologicalOrder (linkGraph (T' ∪ C)) t →
    (∀ P ∈ T' ∪ C, ∀ x y, Precedes P x y → t x < t y) ∧
    (∀ P ∈ T', NondecAlong (fun v => (t v : ℤ)) P) ∧ (∀ P ∈ C, NondecAlong (fun v => (t v : ℤ)) P)

/-- Proof of `cor:acyclic`, line 5307: "Since `h ≥ h_M = 8w₀r/ν`, (G4) holds with `ξ = 0`, and moreover
`1 ≤ νrh`." (Here `r = n_*`.) -/
def cor_acyclic.G4 : Prop :=
  ∀ (w0 L : ℕ) (δ : ℝ), 1 ≤ w0 → 3 ≤ L → IsDensDelta δ → ∀ r h : ℝ,
    r = densNStar w0 L δ → densHM w0 L δ ≤ h →
    densHM w0 L δ = 8 * w0 * r / densNu w0 L δ ∧
    (densNStar w0 L δ ≤ r ∧ 8 * ((w0 : ℝ) * r + 0 * (densK w0 L δ + 1)) / densNu w0 L δ ≤ h) ∧
    1 ≤ densNu w0 L δ * r * h

/-- Proof of `cor:acyclic`, line 5308: "Since the numbering is injective, at most one pair has a hit of
any given time, and hence (G2) holds as well." Formalization: `|Π({i})| ≤ 1` for every `i`, and hence
`|Π({i})| ≤ νrh` when `1 ≤ νrh`. -/
def cor_acyclic.G2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (D : Digraph V) (T' C : Finset (List V)) (t : V → ℕ) (ν : ℝ),
    IsLinkage D T' → IsLinkage D C → IsTopologicalOrder (linkGraph (T' ∪ C)) t →
    1 ≤ ν * T'.card * C.card →
    ∀ i : ℤ, (hitPairs T' C (fun v => (t v : ℤ)) {i}).card ≤ 1 ∧
      ((hitPairs T' C (fun v => (t v : ℤ)) {i}).card : ℝ) ≤ ν * T'.card * C.card

end Paper.Statements
