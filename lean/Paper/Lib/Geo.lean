import Paper.Defs.Geo
import Paper.Defs.WellLinked
import Paper.Lib.Linkages
import Paper.Lib.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Helpers for the proofs of Section 9 (`sec:geo`)

General facts used by the proofs in `Paper.Proofs.Geo`. No claim of the paper is stated here
unconditionally: `prefix_props` and `suffix_props` (initial and final segments of a path are paths)
restate the well-definedness of subpaths, `sec_prelim_digraphs.subpath_wd`, and take that claim as
their first argument. The other helpers are:

* the `ω`-length of lists: `cons`, `append`, comparison of a sublist and of a list without repetition
  contained in another list, when `ω ≥ 0`;
* membership in the finite set of paths `pathsOf`, and the elementary bounds of a minimum over a
  finite set (a distance is at most the value of every admissible path, and at least every common
  lower bound of these values);
* lists without repetition: the initial and final segments at the two ends of a traversed arc, the
  filter of a list by membership in one of its infixes;
* telescoping of a function along a walk, acyclicity of a digraph along whose arcs a function strictly
  increases;
* the existence of a subset of a given size of the elements with the largest values of a function;
* the linear program of the proof of `lem:geosystem` depends only on the weights of the paths of the
  sets `𝒬_κ`.
-/

set_option linter.unusedSectionVars false

namespace Paper.Lib.Geo

open Paper.Defs Paper.Lib

variable {V : Type} [DecidableEq V]

/-! ### `ω`-lengths of lists -/

@[simp] theorem omegaLength_nil (ω : V → ℝ) : omegaLength ω [] = 0 := rfl

@[simp] theorem omegaLength_cons (ω : V → ℝ) (a : V) (W : List V) :
    omegaLength ω (a :: W) = ω a + omegaLength ω W := by
  simp [omegaLength]

@[simp] theorem omegaLength_append (ω : V → ℝ) (W₁ W₂ : List V) :
    omegaLength ω (W₁ ++ W₂) = omegaLength ω W₁ + omegaLength ω W₂ := by
  simp [omegaLength]

@[simp] theorem omegaLength_singleton (ω : V → ℝ) (a : V) : omegaLength ω [a] = ω a := by
  simp [omegaLength]

/-- The `ω`-length of a sublist is at most that of the list, if `ω ≥ 0` on the list. -/
theorem omegaLength_le_of_sublist {ω : V → ℝ} {l₁ l₂ : List V} (h : l₁.Sublist l₂)
    (hω : ∀ x ∈ l₂, 0 ≤ ω x) : omegaLength ω l₁ ≤ omegaLength ω l₂ := by
  unfold omegaLength
  apply List.Sublist.sum_le_sum (h.map ω)
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact hω x hx

/-- The `ω`-length of a list without repetition, all of whose entries are entries of `l₂`, is at most
that of `l₂`, if `ω ≥ 0` on `l₂`. -/
theorem omegaLength_le_of_nodup_subset {ω : V → ℝ} {l₁ l₂ : List V} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) (hω : ∀ x ∈ l₂, 0 ≤ ω x) : omegaLength ω l₁ ≤ omegaLength ω l₂ := by
  obtain ⟨l, hp, hs⟩ := hnd.subperm (fun x hx => hsub x hx)
  have : omegaLength ω l = omegaLength ω l₁ := by
    unfold omegaLength; exact (hp.map ω).sum_eq
  rw [← this]
  exact omegaLength_le_of_sublist hs hω

/-- The `ω`-length of a list is at least `ω(x)` for each entry `x`, if `ω ≥ 0` on the list. -/
theorem le_omegaLength_of_mem {ω : V → ℝ} {l : List V} {x : V} (hx : x ∈ l)
    (hω : ∀ y ∈ l, 0 ≤ ω y) : ω x ≤ omegaLength ω l := by
  have := omegaLength_le_of_sublist (List.singleton_sublist.2 hx) hω
  simpa using this

/-! ### Paths and the elementary bounds of the distances -/

theorem mem_pathsOf {G : Digraph V} {Q : List V} : Q ∈ pathsOf G ↔ IsPath G Q :=
  Set.Finite.mem_toFinset _

/-- A distance from `S` is at most the `ω`-length of every path from a vertex of `S` to `v`. -/
theorem distFrom_le {G : Digraph V} {ω : V → ℝ} {S : Finset V} {v : V} {Q : List V}
    (hQ : IsPath G Q) (hs : ∃ s ∈ S, StartsAt Q s) (hv : EndsAt Q v) :
    distFrom G ω S v ≤ ((omegaLength ω Q : ℝ) : WithTop ℝ) := by
  classical
  unfold distFrom
  apply Finset.min_le
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨Q, ⟨mem_pathsOf.2 hQ, hs, hv⟩, rfl⟩

/-- A distance to `T` is at most `ω(Q) - ω(v)` for every path `Q` from `v` to a vertex of `T`. -/
theorem distTo_le {G : Digraph V} {ω : V → ℝ} {T : Finset V} {v : V} {Q : List V}
    (hQ : IsPath G Q) (hv : StartsAt Q v) (ht : ∃ t ∈ T, EndsAt Q t) :
    distTo G ω v T ≤ ((omegaLength ω Q - ω v : ℝ) : WithTop ℝ) := by
  classical
  unfold distTo
  apply Finset.min_le
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨Q, ⟨mem_pathsOf.2 hQ, hv, ht⟩, rfl⟩

/-- `d_ω(S,T)` is at most the `ω`-length of every `S`-`T`-path. -/
theorem distST_le {G : Digraph V} {ω : V → ℝ} {S T : Finset V} {Q : List V}
    (hQ : IsPath G Q) (hst : IsXYPath S T Q) :
    distST G ω S T ≤ ((omegaLength ω Q : ℝ) : WithTop ℝ) := by
  classical
  unfold distST
  apply Finset.min_le
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨Q, ⟨mem_pathsOf.2 hQ, hst⟩, rfl⟩

/-- A common lower bound of the `ω`-lengths of the paths from `S` to `v` is at most `d_ω(S,v)`. -/
theorem le_distFrom {G : Digraph V} {ω : V → ℝ} {S : Finset V} {v : V} {m : WithTop ℝ}
    (h : ∀ Q, IsPath G Q → (∃ s ∈ S, StartsAt Q s) → EndsAt Q v →
      m ≤ ((omegaLength ω Q : ℝ) : WithTop ℝ)) :
    m ≤ distFrom G ω S v := by
  classical
  unfold distFrom
  apply Finset.le_min
  intro b hb
  simp only [Finset.mem_image, Finset.mem_filter] at hb
  obtain ⟨Q, ⟨hQ, hs, hv⟩, rfl⟩ := hb
  exact h Q (mem_pathsOf.1 hQ) hs hv

/-- A common lower bound of the numbers `ω(Q) - ω(v)` is at most `d_ω(v,T)`. -/
theorem le_distTo {G : Digraph V} {ω : V → ℝ} {T : Finset V} {v : V} {m : WithTop ℝ}
    (h : ∀ Q, IsPath G Q → StartsAt Q v → (∃ t ∈ T, EndsAt Q t) →
      m ≤ ((omegaLength ω Q - ω v : ℝ) : WithTop ℝ)) :
    m ≤ distTo G ω v T := by
  classical
  unfold distTo
  apply Finset.le_min
  intro b hb
  simp only [Finset.mem_image, Finset.mem_filter] at hb
  obtain ⟨Q, ⟨hQ, hs, hv⟩, rfl⟩ := hb
  exact h Q (mem_pathsOf.1 hQ) hs hv

/-- A common lower bound of the `ω`-lengths of the `S`-`T`-paths is at most `d_ω(S,T)`. -/
theorem le_distST {G : Digraph V} {ω : V → ℝ} {S T : Finset V} {m : WithTop ℝ}
    (h : ∀ Q, IsPath G Q → IsXYPath S T Q → m ≤ ((omegaLength ω Q : ℝ) : WithTop ℝ)) :
    m ≤ distST G ω S T := by
  classical
  unfold distST
  apply Finset.le_min
  intro b hb
  simp only [Finset.mem_image, Finset.mem_filter] at hb
  obtain ⟨Q, ⟨hQ, hst⟩, rfl⟩ := hb
  exact h Q (mem_pathsOf.1 hQ) hst

/-- A vertex length is non-negative on every entry of a walk of `G`. -/
theorem nonneg_of_walk {G : Digraph V} {ω : V → ℝ} (hω : IsVertexLength G ω) {W : List V}
    (hW : IsWalk G W) : ∀ x ∈ W, 0 ≤ ω x :=
  fun x hx => le_of_lt (hω x (IsWalk.mem_verts hW hx))

/-! ### Initial and final segments of a path -/

/-- The initial segment `Q[st(Q), x]` of a path `Q` starting at `a` is a path from `a` to `x`.
This is the well-definedness of subpaths (line 3234), so it takes that claim
(`Paper.Statements.sec_prelim_digraphs.subpath_wd`) as its first argument and is derived from it. -/
theorem prefix_props (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {G : Digraph V}
    {Q : List V} {a x : V} (hQ : IsPath G Q) (ha : StartsAt Q a) (hx : x ∈ Q) :
    IsPath G (subpath Q a x) ∧ StartsAt (subpath Q a x) a ∧ EndsAt (subpath Q a x) x := by
  have hor : a = x ∨ Precedes Q a x := by
    by_cases h : a = x
    · exact Or.inl h
    · exact Or.inr (StartsAt.precedes ha hx h)
  obtain ⟨h1, h2, h3, -⟩ := hC V G Q a x hQ (StartsAt.mem ha) hor
  exact ⟨h1, h2, h3⟩

/-- The final segment `Q[x, en(Q)]` of a path `Q` ending at `b` is a path from `x` to `b`.
This is the well-definedness of subpaths (line 3234), so it takes that claim
(`Paper.Statements.sec_prelim_digraphs.subpath_wd`) as its first argument and is derived from it. -/
theorem suffix_props (hC : Paper.Statements.sec_prelim_digraphs.subpath_wd) {G : Digraph V}
    {Q : List V} {b x : V} (hQ : IsPath G Q) (hb : EndsAt Q b) (hx : x ∈ Q) :
    IsPath G (subpath Q x b) ∧ StartsAt (subpath Q x b) x ∧ EndsAt (subpath Q x b) b := by
  have hor : x = b ∨ Precedes Q x b := by
    by_cases h : x = b
    · exact Or.inl h
    · exact Or.inr (EndsAt.precedes hb hx h)
  obtain ⟨h1, h2, h3, -⟩ := hC V G Q x b hQ hx hor
  exact ⟨h1, h2, h3⟩

/-- A vertex of `D(𝒬)` lies on a member of `𝒬`. -/
theorem exists_mem_of_mem_linkGraph_verts {𝒬 : Finset (List V)} {t : V}
    (ht : t ∈ (linkGraph 𝒬).verts) : ∃ P ∈ 𝒬, t ∈ P := by
  rw [linkGraph_verts] at ht
  exact mem_linkVerts.1 ht

/-- The `ω`-length of `concat P₁ P₂` when `P₂` starts at `x`. -/
theorem omegaLength_concat {ω : V → ℝ} {P₁ P₂ : List V} {x : V} (h : StartsAt P₂ x) :
    omegaLength ω (concat P₁ P₂) = omegaLength ω P₁ + (omegaLength ω P₂ - ω x) := by
  rw [concat_eq]
  conv_rhs => rw [StartsAt.eq_cons h]
  rw [omegaLength_append, omegaLength_cons]; ring

/-! ### Lists without repetition -/

/-- For a list without repetition and an arc `(u,v)` traversed by it, the initial segment up to `v`
is the initial segment up to `u` followed by `v`. -/
theorem take_idxOf_of_mem_listArcs {Q : List V} {u v : V} (hQ : Q.Nodup)
    (h : (u, v) ∈ listArcs Q) :
    Q.take (Q.idxOf v + 1) = Q.take (Q.idxOf u + 1) ++ [v] ∧
      Q.drop (Q.idxOf u) = u :: Q.drop (Q.idxOf v) := by
  obtain ⟨s, t, hst⟩ := mem_listArcs_iff_infix.1 h
  subst hst
  have hnd := hQ
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hnd ⊢
  have hu : u ∉ s := by
    intro hu
    exact (List.nodup_append.1 hnd).2.2 u hu u (by simp) rfl
  have hv : v ∉ s := by
    intro hv
    exact (List.nodup_append.1 hnd).2.2 v hv v (by simp) rfl
  have huv : u ≠ v := by
    have := (List.nodup_append.1 hnd).2.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at this
    exact this.1.1
  have hiu : (s ++ u :: v :: t).idxOf u = s.length := by
    rw [List.idxOf_append_of_notMem hu]; simp
  have hiv : (s ++ u :: v :: t).idxOf v = s.length + 1 := by
    rw [List.idxOf_append_of_notMem hv]; simp [huv]
  rw [hiu, hiv]
  constructor
  · have e1 : s.take (s.length + 1 + 1) = s := List.take_of_length_le (by omega)
    have e2 : s.take (s.length + 1) = s := List.take_of_length_le (by omega)
    rw [List.take_append, List.take_append, e1, e2]
    have e3 : s.length + 1 + 1 - s.length = 2 := by omega
    have e4 : s.length + 1 - s.length = 1 := by omega
    rw [e3, e4]; simp
  · simp [List.drop_append]

/-- For an entry `x` of a list, the initial segment up to `x` and the final segment from `x` together
count every entry once and `x` twice. -/
theorem omegaLength_take_add_drop {ω : V → ℝ} {Q : List V} {x : V} (hx : x ∈ Q) :
    omegaLength ω (Q.take (Q.idxOf x + 1)) + omegaLength ω (Q.drop (Q.idxOf x)) =
      omegaLength ω Q + ω x := by
  have hlt := List.idxOf_lt_length_of_mem hx
  have hget : Q[Q.idxOf x] = x := List.getElem_idxOf hlt
  have h1 : Q.take (Q.idxOf x + 1) = Q.take (Q.idxOf x) ++ [x] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, hget]; rfl
  have h2 : Q = Q.take (Q.idxOf x) ++ Q.drop (Q.idxOf x) := (List.take_append_drop _ _).symm
  rw [h1, omegaLength_append, omegaLength_singleton]
  conv_rhs => rw [h2, omegaLength_append]
  ring

/-- The entries of a list without repetition that lie in one of its infixes are exactly this
infix. -/
theorem filter_mem_infix {R Y : List V} (hR : R.Nodup) (h : Y <:+: R) :
    R.filter (fun x => decide (x ∈ Y)) = Y := by
  obtain ⟨s, t, rfl⟩ := h
  have hnd := hR
  rw [List.nodup_append, List.nodup_append] at hnd
  rw [List.filter_append, List.filter_append]
  have hs : s.filter (fun x => decide (x ∈ Y)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxY
    exact hnd.1.2.2 x hx x (of_decide_eq_true hxY) rfl
  have ht : t.filter (fun x => decide (x ∈ Y)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hxY
    exact hnd.2.2 x (List.mem_append_right s (of_decide_eq_true hxY)) x hx rfl
  have hY : Y.filter (fun x => decide (x ∈ Y)) = Y := List.filter_eq_self.2 (by simp)
  rw [hs, ht, hY]; simp

/-! ### Level segments -/

/-- The level-`c` segment of `R` is a sublist of `R`. -/
theorem levelSeg_sublist (Φ : V → WithTop ℝ) (c : ℝ) (R : List V) : (levelSeg Φ c R).Sublist R := by
  classical
  unfold levelSeg
  exact List.filter_sublist

/-- The entries of the level-`c` segment of `R`: the entries `x` of `R` with `Φ(x) = c`. -/
theorem mem_levelSeg {Φ : V → WithTop ℝ} {c : ℝ} {R : List V} {x : V} :
    x ∈ levelSeg Φ c R ↔ x ∈ R ∧ Φ x = ((c : ℝ) : WithTop ℝ) := by
  classical
  unfold levelSeg
  simp

/-- The members of `levelFamily Φ c 𝒳`: the non-empty level-`c` segments of the members of `𝒳`. -/
theorem mem_levelFamily {Φ : V → WithTop ℝ} {c : ℝ} {𝒳 : Finset (List V)} {Q : List V} :
    Q ∈ levelFamily Φ c 𝒳 ↔ ∃ R ∈ 𝒳, levelSeg Φ c R = Q ∧ Q ≠ [] := by
  classical
  unfold levelFamily
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨R, hR, rfl⟩, hne⟩; exact ⟨R, hR, rfl, hne⟩
  · rintro ⟨R, hR, rfl, hne⟩; exact ⟨⟨R, hR, rfl⟩, hne⟩

/-- The extension of a level segment to its path: for a non-empty level-`c` segment `Q` of a member
of `𝒳`, a member `R ∈ 𝒳` with `levelSeg Φ c R = Q` (chosen); `Q` itself otherwise (unused). -/
noncomputable def segExt (Φ : V → WithTop ℝ) (c : ℝ) (𝒳 : Finset (List V)) (Q : List V) :
    List V :=
  open Classical in
  if h : ∃ R ∈ 𝒳, levelSeg Φ c R = Q then Classical.choose h else Q

theorem segExt_spec {Φ : V → WithTop ℝ} {c : ℝ} {𝒳 : Finset (List V)} {Q : List V}
    (hQ : Q ∈ levelFamily Φ c 𝒳) :
    segExt Φ c 𝒳 Q ∈ 𝒳 ∧ levelSeg Φ c (segExt Φ c 𝒳 Q) = Q := by
  obtain ⟨R, hR, hRQ, -⟩ := mem_levelFamily.1 hQ
  have h : ∃ R ∈ 𝒳, levelSeg Φ c R = Q := ⟨R, hR, hRQ⟩
  unfold segExt
  split
  · next h' => exact Classical.choose_spec h'
  · next h' => exact absurd h h'

/-- For a linkage `𝒳`, a member of `𝒳` with a non-empty level-`c` segment is determined by its
segment. -/
theorem eq_of_levelSeg_eq {G : Digraph V} {Φ : V → WithTop ℝ} {c : ℝ} {𝒳 : Finset (List V)}
    (h𝒳 : IsLinkage G 𝒳) {R R' : List V} (hR : R ∈ 𝒳) (hR' : R' ∈ 𝒳)
    (hne : levelSeg Φ c R ≠ []) (heq : levelSeg Φ c R = levelSeg Φ c R') : R = R' := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hx' : x ∈ levelSeg Φ c R' := heq ▸ hx
  exact IsLinkage.eq_of_mem h𝒳 hR hR' (mem_levelSeg.1 hx).1 (mem_levelSeg.1 hx').1

/-- For a linkage `𝒳`, extending the non-empty level-`c` segments to their paths gives the members of
`𝒳` that have a non-empty level-`c` segment. -/
theorem image_segExt {G : Digraph V} {Φ : V → WithTop ℝ} {c : ℝ} {𝒳 : Finset (List V)}
    (h𝒳 : IsLinkage G 𝒳) :
    (levelFamily Φ c 𝒳).image (segExt Φ c 𝒳) = 𝒳.filter (fun R => levelSeg Φ c R ≠ []) := by
  ext R
  rw [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨h1, h2⟩ := segExt_spec hQ
    obtain ⟨-, -, -, hne⟩ := mem_levelFamily.1 hQ
    exact ⟨h1, by rw [h2]; exact hne⟩
  · rintro ⟨hR, hne⟩
    have hQ : levelSeg Φ c R ∈ levelFamily Φ c 𝒳 := mem_levelFamily.2 ⟨R, hR, rfl, hne⟩
    obtain ⟨h1, h2⟩ := segExt_spec hQ
    exact ⟨levelSeg Φ c R, hQ, eq_of_levelSeg_eq h𝒳 h1 hR (h2.symm ▸ hne) h2⟩

/-! ### Paths of well-linked sets -/

/-- The vertices of the union `D(𝓢,𝓟)` of a path of well-linked sets in `F` are vertices of `F`. -/
theorem IsWLPath.part_verts_subset {F : Digraph V} {p : WLData V} {w a b : ℕ}
    (hp : IsWLPath F p w a b) : (p.part a b).verts ⊆ F.verts := by
  intro v hv
  simp only [WLData.part, Digraph.union, Digraph.biUnion, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_Icc] at hv
  rcases hv with ⟨i, ⟨hai, hib⟩, hv⟩ | hv
  · exact (hp.2.2.1 i hai hib).1 hv
  · rw [linkGraph_verts, mem_linkVerts] at hv
    obtain ⟨Q, hQ, hvQ⟩ := hv
    simp only [Finset.mem_biUnion, Finset.mem_Ico] at hQ
    obtain ⟨i, ⟨hai, hib⟩, hQ⟩ := hQ
    exact IsPath.mem_verts (IsXYLinkage.isPath (hp.2.2.2.2.2.2 i hai hib).1 hQ) hvQ

/-! ### Telescoping and acyclicity -/

/-- Telescoping along a walk: if `f(z) = f(y) + ω(z)` for every traversed arc `(y,z)` and `f` is
finite at the first vertex, then `f(en(W)) = f(st(W)) + ω(W) - ω(st(W))`. -/
theorem telescope_walk {ω : V → ℝ} {f : V → WithTop ℝ} :
    ∀ (W : List V) (s t : V) (r : ℝ), StartsAt W s → EndsAt W t → f s = (r : WithTop ℝ) →
      (∀ e ∈ listArcs W, f e.2 = f e.1 + ((ω e.2 : ℝ) : WithTop ℝ)) →
      f t = ((r + omegaLength ω W - ω s : ℝ) : WithTop ℝ)
  | [], _, _, _, hs, _, _, _ => absurd hs (not_startsAt_nil _)
  | [a], s, t, r, hs, ht, hf, _ => by
      simp only [startsAt_cons, endsAt_singleton] at hs ht
      subst hs; subst ht
      rw [hf]; congr 1; simp
  | a :: b :: rest, s, t, r, hs, ht, hf, harc => by
      simp only [startsAt_cons] at hs
      subst hs
      have hab := harc (a, b) (by simp)
      have hb : f b = ((r + ω b : ℝ) : WithTop ℝ) := by rw [hab, hf]; rfl
      have ih := telescope_walk (b :: rest) b t (r + ω b) (by simp) (endsAt_cons_cons.1 ht) hb
        (fun e he => harc e (by rw [listArcs_cons_cons]; exact List.mem_cons_of_mem _ he))
      rw [ih]; congr 1; simp only [omegaLength_cons]; ring

/-- Along a walk with at least one arc, a function that strictly increases along every arc of the
digraph strictly increases from the first to the last vertex. -/
theorem lt_of_walk {α : Type} [LinearOrder α] {D : Digraph V} {f : V → α}
    (hf : ∀ e ∈ D.arcs, f e.1 < f e.2) :
    ∀ (a b : V) (W : List V) (y : V), IsWalk D (a :: b :: W) → EndsAt (a :: b :: W) y → f a < f y
  | a, b, [], y, hW, hy => by
      simp only [endsAt_cons_cons, endsAt_singleton] at hy
      subst hy
      exact hf (a, b) ((isWalk_cons_cons.1 hW).1)
  | a, b, c :: W, y, hW, hy => by
      obtain ⟨hab, hW'⟩ := isWalk_cons_cons.1 hW
      exact lt_trans (hf (a, b) hab) (lt_of_walk hf b c W y hW' (endsAt_cons_cons.1 hy))

/-- A digraph along whose arcs a function to a linear order strictly increases is acyclic. -/
theorem isAcyclic_of_strictMono {α : Type} [LinearOrder α] {D : Digraph V} {f : V → α}
    (hf : ∀ e ∈ D.arcs, f e.1 < f e.2) : IsAcyclic D := by
  intro C hC
  obtain ⟨hlen, hpath, a, b, ha, hb, hab⟩ := hC
  match C, hlen, hpath, ha, hb with
  | x :: y :: W, _, hpath, ha, hb =>
    simp only [List.head?_cons, Option.some.injEq] at hb
    subst hb
    have h1 := lt_of_walk hf x y W a hpath.1 ha
    have h2 := hf (a, x) hab
    exact lt_asymm h1 h2

/-! ### Subsets with the largest values -/

/-- For `n ≤ |s|`, some `n` elements of `s` have values of `g` at least those of all other elements
of `s` (ties broken arbitrarily). -/
theorem exists_top_subset {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℕ) :
    ∀ n, n ≤ s.card → ∃ t ⊆ s, t.card = n ∧ ∀ x ∈ t, ∀ y ∈ s \ t, g y ≤ g x
  | 0, _ => ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | n + 1, hn => by
      obtain ⟨t, hts, htc, htop⟩ := exists_top_subset s g n (by omega)
      have hne : (s \ t).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hts]; omega
      obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image (s \ t) g hne
      have hyt : y ∉ t := (Finset.mem_sdiff.1 hy).2
      refine ⟨insert y t, Finset.insert_subset (Finset.mem_sdiff.1 hy).1 hts, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hyt, htc]
      · intro x hx z hz
        have hz' : z ∈ s \ t := by
          rw [Finset.mem_sdiff] at hz ⊢
          exact ⟨hz.1, fun h => hz.2 (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hymax z hz'
        · exact htop x hx z hz'

/-! ### Arithmetic -/

/-- Monotonicity of a product of four non-negative real factors. -/
theorem mul4_le_mul4 {a b c d a' b' c' d' : ℝ} (h₁ : a ≤ a') (h₂ : b ≤ b') (h₃ : c ≤ c')
    (h₄ : d ≤ d') (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have hb' : 0 ≤ b' := hb.trans h₂
  have hc' : 0 ≤ c' := hc.trans h₃
  have ha' : 0 ≤ a' := ha.trans h₁
  apply mul_le_mul _ h₄ hd (by positivity)
  apply mul_le_mul _ h₃ hc (by positivity)
  exact mul_le_mul h₁ h₂ hb ha'

/-- For `x ≥ 1`, `x^m ≤ x^n` when `m ≤ n`. -/
theorem pow_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) {m n : ℕ} (h : m ≤ n) : x ^ m ≤ x ^ n :=
  pow_le_pow_right₀ hx h

/-! ### The linear program of the proof of `lem:geosystem` -/

section LP

variable {K : Type} [Fintype K] {G : Digraph V} {S T : K → Finset V}

/-- The load of a vertex depends only on the weights of the paths of the sets `𝒬_κ`. -/
theorem geoLoad_congr {f f' : K → List V → ℝ}
    (h : ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), f κ R = f' κ R) (v : V) :
    geoLoad G S T f v = geoLoad G S T f' v := by
  unfold geoLoad
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun R hR => ?_
  exact h κ R (Finset.mem_filter.1 hR).1

/-- Feasibility depends only on the weights of the paths of the sets `𝒬_κ`. -/
theorem geoLPFeasible_congr {β : ℝ} {f f' : K → List V → ℝ}
    (h : ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), f κ R = f' κ R) :
    geoLPFeasible G S T β f ↔ geoLPFeasible G S T β f' := by
  unfold geoLPFeasible
  have hs : ∀ κ, ∑ R ∈ stPaths G (S κ) (T κ), f κ R = ∑ R ∈ stPaths G (S κ) (T κ), f' κ R :=
    fun κ => Finset.sum_congr rfl fun R hR => h κ R hR
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun κ R hR => h κ R hR ▸ h1 κ R hR, fun κ => hs κ ▸ h2 κ, fun v hv => ?_⟩
    rw [← geoLoad_congr h v]; exact h3 v hv
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun κ R hR => (h κ R hR).symm ▸ h1 κ R hR, fun κ => (hs κ).symm ▸ h2 κ, fun v hv => ?_⟩
    rw [geoLoad_congr h v]; exact h3 v hv

/-- The objective depends only on the weights of the paths of the sets `𝒬_κ`. -/
theorem geoLPCost_congr {f f' : K → List V → ℝ}
    (h : ∀ κ, ∀ R ∈ stPaths G (S κ) (T κ), f κ R = f' κ R) :
    geoLPCost G S T f = geoLPCost G S T f' := by
  unfold geoLPCost
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun R hR => by rw [h κ R hR]

theorem mem_stPaths {S T : Finset V} {R : List V} :
    R ∈ stPaths G S T ↔ IsPath G R ∧ IsXYPath S T R := by
  classical
  unfold stPaths
  rw [Finset.mem_filter, mem_pathsOf]

end LP

end Paper.Lib.Geo
