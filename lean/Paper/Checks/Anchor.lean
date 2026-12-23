import Paper.Defs.Anchor
import Paper.Defs.Density
import Paper.Defs.Time
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Paper.Checks.LibCopy
import Paper.Statements.Anchor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Non-vacuity checks for Section 7 (`sec:anchor`)

For every statement of `Paper.Statements.Anchor` of the form `∀ args, H₁ → … → Hₙ → C`, the theorem
`Paper.Checks.<name>_hyps` proves `∃ args, H₁ ∧ … ∧ Hₙ` with an explicit instance (vertex type `ℕ` or
`ℕ × ℕ`), so that no statement of Section 7 holds vacuously.

Instances:
* `AnchorPrep.completeOn X`: the bidirected complete digraph on a finite set `X`; every subset of `X` is a
  linked set in it (`AnchorPrep.isLinkedSet_completeOn`), and every set is well-linked to every disjoint set
  (`AnchorPrep.wellLinkedTo_completeOn`).
* `AnchorPrep.small…`: a linkage `{[2,3]}` in the complete digraph on `{0,1,2,3}` with `A = {0,1}`, heads
  `[0,2]` and tails `[3,1]` (the properties after `def:anchored`).
* `AnchorPrep.ret…`: the setting of `lem:return` (`IsReturnSetting`) with `w = 1`, `W = 4`, `m = 3`: three
  clusters on the vertices `0, …, 23` of a complete digraph, joined by linkages of order `4`, an anchored
  linkage `𝓨` of `8` trivial paths at `A(S₁) ∪ B(S₃) = A`.
* `AnchorPrep.grid…`: the setting of `lem:dense-anchored` with `w = ℓ = 1` and `δ = 1`: in the complete
  digraph on the grid `[c] × [M]`, the rows `𝓡` (order `c ≥ n_*(4,1)`) and the columns `𝓠*`
  (`M ≥ γ(4,1)c` of them, each meeting all rows); the rows are `𝓠*`-minimal (`grid_isLinkMinimal`: after
  the deletion of an arc `(i₀,j₀)(i₀,j₀+1)` of a row, the `c - 1` vertices `(i,j₀)`, `i < i₀`, and
  `(i,j₀+1)`, `i > i₀`, meet every path from the first to the last column of the grid).
-/

namespace Paper.Checks

open Paper.Defs

namespace AnchorPrep

variable {V : Type} [DecidableEq V]

/-! ### Complete digraphs, matchings, linked sets -/

/-- The bidirected complete digraph on a finite set `X`: all arcs `(u,v)` with `u ≠ v` in `X`. -/
def completeOn (X : Finset V) : Digraph V where
  verts := X
  arcs := (X ×ˢ X).filter (fun e => e.1 ≠ e.2)
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact ⟨he.1.1, he.1.2⟩
  loopless := by
    intro e he
    simp only [Finset.mem_filter] at he
    exact he.2

@[simp] theorem completeOn_verts (X : Finset V) : (completeOn X).verts = X := rfl

@[simp] theorem mem_completeOn_arcs {X : Finset V} {e : V × V} :
    e ∈ (completeOn X).arcs ↔ e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 ≠ e.2 := by
  simp [completeOn, and_assoc]

theorem completeOn_isSubgraph {X Y : Finset V} (h : X ⊆ Y) :
    (completeOn X).IsSubgraph (completeOn Y) := by
  refine ⟨h, fun e he => ?_⟩
  rw [mem_completeOn_arcs] at he ⊢
  exact ⟨h he.1, h he.2.1, he.2.2⟩

omit [DecidableEq V] in
/-- A two-vertex list along an arc is a path. -/
theorem isPath_pair {D : Digraph V} {u v : V} (h : (u, v) ∈ D.arcs) : IsPath D [u, v] := by
  refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (D.arcs_sub _ h).1
    · exact (D.arcs_sub _ h).2
  · simpa using h
  · simpa using D.loopless _ h

/-- The paths `[f i, g i]`, `i ∈ s`, form a linkage of order `|s|` if the maps are injective, no `f i`
equals a `g j`, and every `(f i, g i)` is an arc. -/
theorem pairLinkage {ι : Type} [DecidableEq ι] {D : Digraph V} (s : Finset ι) (f g : ι → V)
    (hf : Set.InjOn f s) (hg : Set.InjOn g s) (hfg : ∀ i ∈ s, ∀ j ∈ s, f i ≠ g j)
    (harc : ∀ i ∈ s, (f i, g i) ∈ D.arcs) :
    IsLinkage D (s.image fun i => [f i, g i]) ∧ (s.image fun i => [f i, g i]).card = s.card := by
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact isPath_pair (harc i hi)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hij : i ≠ j := fun h => hne (by rw [h])
    have h1 : f i ≠ f j := fun h => hij (hf hi hj h)
    have h2 : g i ≠ g j := fun h => hij (hg hi hj h)
    have h3 := hfg i hi j hj
    have h4 := hfg j hj i hi
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact h1 h
    · exact h3 h
    · exact h4 h.symm
    · exact h2 h
  · refine Finset.card_image_of_injOn (fun i hi j hj h => hf hi hj ?_)
    simpa using (List.cons_eq_cons.1 h).1

/-- A matching linkage: if every vertex of `X` has an arc to every vertex of the disjoint set `Y` and
`|X| = |Y|`, there is an `X`-`Y`-linkage of order `|X|` (of single arcs). -/
theorem exists_matching_linkage {D : Digraph V} {X Y : Finset V} (hXY : Disjoint X Y)
    (hc : X.card = Y.card) (harc : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ D.arcs) :
    ∃ R, IsXYLinkage D X Y R ∧ R.card = X.card := by
  classical
  let e : {x // x ∈ X} ≃ {y // y ∈ Y} := Fintype.equivOfCardEq (by simp [hc])
  obtain ⟨hL, hcard⟩ := pairLinkage (D := D) X.attach (fun x => x.1) (fun x => (e x).1)
    (fun a _ b _ h => Subtype.ext h) (fun a _ b _ h => e.injective (Subtype.ext h))
    (fun i _ j _ h => Finset.disjoint_left.1 hXY i.2 (h ▸ (e j).2))
    (fun i _ => harc _ i.2 _ (e i).2)
  refine ⟨_, ⟨hL, fun Q hQ => ?_⟩, by rw [hcard, Finset.card_attach]⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
  exact ⟨⟨i.1, i.2, rfl⟩, ⟨(e i).1, (e i).2, rfl⟩⟩

/-- A set all of whose ordered pairs of distinct vertices are arcs is a linked set. -/
theorem isLinkedSet_of_arcs {D : Digraph V} {X : Finset V}
    (h : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (a, b) ∈ D.arcs) : IsLinkedSet D X := by
  intro X₁ h₁ X₂ h₂ hd hc
  exact exists_matching_linkage hd hc (fun x hx y hy =>
    h x (h₁ hx) y (h₂ hy) (fun hxy => Finset.disjoint_left.1 hd hx (hxy ▸ hy)))

/-- In a complete digraph, every subset of the vertex set is a linked set. -/
theorem isLinkedSet_completeOn {X Y : Finset V} (h : Y ⊆ X) : IsLinkedSet (completeOn X) Y :=
  isLinkedSet_of_arcs (fun a ha b hb hab => by simp [h ha, h hb, hab])

/-- `X` is well-linked to a disjoint `Y` in `S` if all arcs from `X` to `Y` exist. -/
theorem wellLinkedTo_of_arcs {S : Digraph V} {X Y : Finset V} (hd : Disjoint X Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, (x, y) ∈ S.arcs) : WellLinkedTo S X Y := by
  intro X' hX' Y' hY' hc
  exact exists_matching_linkage (hd.mono hX' hY') hc (fun x hx y hy => h x (hX' hx) y (hY' hy))

theorem wellLinkedTo_completeOn {X Y Z : Finset V} (hd : Disjoint X Y) (hX : X ⊆ Z) (hY : Y ⊆ Z) :
    WellLinkedTo (completeOn Z) X Y :=
  wellLinkedTo_of_arcs hd (fun x hx y hy => by
    have hxy : x ≠ y := fun h => Finset.disjoint_left.1 hd hx (h ▸ hy)
    simp [hX hx, hY hy, hxy])

/-- Trivial paths at the starts and ends: a linkage whose starts and ends lie in `A ⊆ V(D)` has the
trivial heads and tails (as in property (H2) after `def:anchored`). -/
theorem trivial_heads_tails {D : Digraph V} {A : Finset V} {R : Finset (List V)} (hA : A ⊆ D.verts)
    (hs : starts R ⊆ A) (he : ends R ⊆ A) :
    IsHeadFamily D A R (fun v => [v]) ∧ IsTailFamily D A R (fun v => [v]) := by
  refine ⟨⟨fun v hv => ⟨Paper.Checks.LibCopy.isPath_singleton (hA (hs hv)), ⟨v, hs hv, rfl⟩, rfl⟩,
    fun u _ v _ huv => by simpa using huv⟩,
    ⟨fun v hv => ⟨Paper.Checks.LibCopy.isPath_singleton (hA (he hv)), rfl, ⟨v, he hv, rfl⟩⟩,
    fun u _ v _ huv => by simpa using huv⟩⟩

theorem starts_trivial (X : Finset V) : starts (X.image fun x => [x]) = X := by
  ext v; simp [Paper.Lib.mem_starts, StartsAt]

theorem ends_trivial (X : Finset V) : ends (X.image fun x => [x]) = X := by
  ext v; simp [Paper.Lib.mem_ends, EndsAt]

/-- A two-vertex path has no inner vertex. -/
theorem innerVerts_pair (u v : V) : innerVerts [u, v] = ∅ := by
  simp [innerVerts]

/-! ### A small anchored linkage -/

/-- The complete digraph on `{0,1,2,3}`. -/
def smallD : Digraph ℕ := completeOn (Finset.range 4)

/-- The set `A = {0,1}`. -/
def smallA : Finset ℕ := {0, 1}

theorem smallA_sub : smallA ⊆ smallD.verts := by decide

theorem smallA_linked : IsLinkedSet smallD smallA := isLinkedSet_completeOn smallA_sub

theorem small_isPath_pair {u v : ℕ} (hu : u < 4) (hv : v < 4) (huv : u ≠ v) : IsPath smallD [u, v] :=
  isPath_pair (by simp [smallD, hu, hv, huv])

theorem small_isPath_three {u v x : ℕ} (hu : u < 4) (hv : v < 4) (hx : x < 4) (huv : u ≠ v)
    (hvx : v ≠ x) (hux : u ≠ x) : IsPath smallD [u, v, x] := by
  refine ⟨⟨by simp, ?_, ?_⟩, ?_⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [smallD, completeOn_verts, Finset.mem_range]
    omega
  · simp [smallD, hu, hv, hx, huv, hvx]
  · simp [huv, hvx, hux]

/-- The linkage `{[2,3]}`. -/
def smallR : Finset (List ℕ) := {[2, 3]}

theorem smallR_linkage : IsLinkage smallD smallR :=
  Paper.Lib.isLinkage_singleton (small_isPath_pair (by norm_num) (by norm_num) (by norm_num))

theorem smallR_starts : starts smallR = {2} := Paper.Lib.starts_singleton rfl

theorem smallR_ends : ends smallR = {3} := Paper.Lib.ends_singleton rfl

/-- The head `[0,2]` at the start `2`. -/
theorem small_heads : IsHeadFamily smallD smallA smallR (fun _ => [0, 2]) := by
  refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · rw [smallR_starts, Finset.mem_singleton] at hv
    subst hv
    exact ⟨small_isPath_pair (by norm_num) (by norm_num) (by norm_num), ⟨0, by decide, rfl⟩, rfl⟩
  · rw [smallR_starts, Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv

/-- The tail `[3,1]` at the end `3`. -/
theorem small_tails : IsTailFamily smallD smallA smallR (fun _ => [3, 1]) := by
  refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · rw [smallR_ends, Finset.mem_singleton] at hv
    subst hv
    exact ⟨small_isPath_pair (by norm_num) (by norm_num) (by norm_num), rfl, ⟨1, by decide, rfl⟩⟩
  · rw [smallR_ends, Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv

theorem smallR_anchored : IsAnchored smallD smallA smallR :=
  ⟨smallR_linkage, ⟨_, small_heads⟩, ⟨_, small_tails⟩⟩

end AnchorPrep

open AnchorPrep

/-! ### Witnesses for the properties of anchored linkages (lines 5335-5346) -/

/-- Hypotheses of `Paper.Statements.sec_anchor.anchored_iff_linkages` (`V = ℕ`): the linkage `{[2,3]}` in
the complete digraph on `{0,1,2,3}`, with the linked set `A = {0,1}`. -/
theorem sec_anchor_anchored_iff_linkages_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ R : Finset (List ℕ), IsLinkage D R :=
  ⟨smallD, smallA, smallA_sub, smallA_linked, smallR, smallR_linkage⟩

/-- The linkage of the previous witness is anchored, with the head `[0,2]` and the tail `[3,1]`. -/
theorem sec_anchor_anchored_example : IsAnchored smallD smallA smallR := smallR_anchored

/-- Hypotheses of `Paper.Statements.sec_anchor.heads_tails_distinct` (`V = ℕ`). -/
theorem sec_anchor_heads_tails_distinct_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ (R : Finset (List ℕ)) (head tail : ℕ → List ℕ), IsLinkage D R ∧
        IsHeadFamily D A R head ∧ IsTailFamily D A R tail :=
  ⟨smallD, smallA, smallA_sub, smallA_linked, smallR, _, _, smallR_linkage, small_heads, small_tails⟩

/-- Hypotheses of `Paper.Statements.item_H1` (`V = ℕ`): `𝓡 = {[2,3]}` and `𝓡' = {[2,0,3]}` (same start
and end, a different path). -/
theorem item_H1_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ R R' : Finset (List ℕ), IsLinkage D R' ∧ starts R' ⊆ starts R ∧ ends R' ⊆ ends R := by
  refine ⟨smallD, smallA, smallA_sub, smallA_linked, smallR, {[2, 0, 3]},
    Paper.Lib.isLinkage_singleton (small_isPath_three (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [Paper.Lib.starts_singleton (Q := [2, 0, 3]) (x := 2) rfl, smallR_starts]
  · rw [Paper.Lib.ends_singleton (Q := [2, 0, 3]) (x := 3) rfl, smallR_ends]

/-- Hypotheses of `Paper.Statements.item_H2` (`V = ℕ`): the linkage `{[0,2,1]}` with start `0` and end `1`
in `A = {0,1}`. -/
theorem item_H2_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ R : Finset (List ℕ), IsLinkage D R ∧ starts R ⊆ A ∧ ends R ⊆ A := by
  refine ⟨smallD, smallA, smallA_sub, smallA_linked, {[0, 2, 1]},
    Paper.Lib.isLinkage_singleton (small_isPath_three (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [Paper.Lib.starts_singleton (Q := [0, 2, 1]) (x := 0) rfl]; decide
  · rw [Paper.Lib.ends_singleton (Q := [0, 2, 1]) (x := 1) rfl]; decide

/-- Hypotheses of `Paper.Statements.item_H3` (`V = ℕ`): `𝓠₁ = {[0,2]}` (starting in `A`), `𝓠₂ = {[3,1]}`
(ending in `A`), and `𝓡 = {[2,3]}`, whose start lies on `[0,2]` and whose end lies on `[3,1]`. -/
theorem item_H3_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ Q₁ Q₂ R : Finset (List ℕ),
        IsLinkage D Q₁ ∧ (∀ Q ∈ Q₁, ∃ a ∈ A, StartsAt Q a) ∧
        IsLinkage D Q₂ ∧ (∀ Q ∈ Q₂, ∃ a ∈ A, EndsAt Q a) ∧ IsLinkage D R ∧
        (∀ v ∈ starts R, ∃ Q ∈ Q₁, v ∈ Q) ∧
        (∀ Q ∈ Q₁, ∀ u ∈ starts R, ∀ v ∈ starts R, u ∈ Q → v ∈ Q → u = v) ∧
        (∀ v ∈ ends R, ∃ Q ∈ Q₂, v ∈ Q) ∧
        (∀ Q ∈ Q₂, ∀ u ∈ ends R, ∀ v ∈ ends R, u ∈ Q → v ∈ Q → u = v) := by
  refine ⟨smallD, smallA, smallA_sub, smallA_linked, {[0, 2]}, {[3, 1]}, smallR,
    Paper.Lib.isLinkage_singleton (small_isPath_pair (by norm_num) (by norm_num) (by norm_num)),
    ?_, Paper.Lib.isLinkage_singleton (small_isPath_pair (by norm_num) (by norm_num) (by norm_num)),
    ?_, smallR_linkage, ?_, ?_, ?_, ?_⟩
  · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact ⟨0, by decide, rfl⟩
  · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ; exact ⟨1, by decide, rfl⟩
  · intro v hv; rw [smallR_starts, Finset.mem_singleton] at hv; subst hv; exact ⟨[0, 2], by simp, by simp⟩
  · intro Q _ u hu v hv _ _; rw [smallR_starts, Finset.mem_singleton] at hu hv; rw [hu, hv]
  · intro v hv; rw [smallR_ends, Finset.mem_singleton] at hv; subst hv; exact ⟨[3, 1], by simp, by simp⟩
  · intro Q _ u hu v hv _ _; rw [smallR_ends, Finset.mem_singleton] at hu hv; rw [hu, hv]

/-! ### The setting of `lem:return` -/

namespace AnchorPrep

/-- The digraph of the return instance: the complete digraph on `0, …, 23`. -/
def retD : Digraph ℕ := completeOn (Finset.range 24)

/-- A path of well-linked sets of width `4` with clusters `S₁, S₂, S₃`: the cluster `S_i` is the complete
digraph on `8i-8, …, 8i-1`, with `A(S_i) = {8i-8, …, 8i-5}` and `B(S_i) = {8i-4, …, 8i-1}`, and the
linkage `𝓟_i` (`i = 1, 2`) consists of the arcs `[8i-4+k, 8i+k]`, `k < 4`. -/
def retP : WLData ℕ where
  S i := completeOn (Finset.Ico (8 * i - 8) (8 * i))
  A i := Finset.Ico (8 * i - 8) (8 * i - 4)
  B i := Finset.Ico (8 * i - 4) (8 * i)
  P i := (Finset.range 4).image (fun k => [8 * i - 4 + k, 8 * i + k])

/-- The linked set `A = A(S₁) ∪ B(S₃) = {0,1,2,3} ∪ {20,21,22,23}`. -/
def retA : Finset ℕ := Finset.Ico 0 4 ∪ Finset.Ico 20 24

/-- The anchored linkage `𝓨`: the trivial paths at the vertices of `A`. -/
def retY : Finset (List ℕ) := retA.image (fun v => [v])

theorem retA_sub : retA ⊆ retD.verts := by
  intro x hx; simp only [retA, Finset.mem_union, Finset.mem_Ico] at hx
  simp only [retD, completeOn_verts, Finset.mem_range]; omega

theorem retA_linked : IsLinkedSet retD retA := isLinkedSet_completeOn retA_sub

theorem retD_arc {u v : ℕ} (hu : u < 24) (hv : v < 24) (huv : u ≠ v) : (u, v) ∈ retD.arcs := by
  simp [retD, hu, hv, huv]

theorem retP_linkage (i : ℕ) (hi1 : 1 ≤ i) (hi : i < 3) :
    IsLinkage retD (retP.P i) ∧ (retP.P i).card = 4 := by
  have h := pairLinkage (D := retD) (Finset.range 4) (fun k => 8 * i - 4 + k) (fun k => 8 * i + k)
    (fun a _ b _ hab => by simp only at hab; omega) (fun a _ b _ hab => by simp only at hab; omega)
    (fun a ha b hb => by simp only [Finset.mem_range] at ha hb; omega)
    (fun a ha => retD_arc (by simp only [Finset.mem_range] at ha; omega)
      (by simp only [Finset.mem_range] at ha; omega) (by omega))
  exact ⟨h.1, h.2.trans (Finset.card_range 4)⟩

theorem retP_wl : IsWLPath retD retP 4 1 3 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ h3
    exact completeOn_isSubgraph (fun x hx => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
  · intro i j hi1 _ _ _ hne
    simp only [VDisjoint, retP, completeOn_verts]
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_Ico] at hx hx'; omega
  · intro i h1 _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simp only [retP, completeOn_verts, Finset.mem_Ico] at hx ⊢; omega
    · intro x hx; simp only [retP, completeOn_verts, Finset.mem_Ico] at hx ⊢; omega
    · rw [Finset.disjoint_left]; intro x hx hx'
      simp only [retP, Finset.mem_Ico] at hx hx'; omega
    · simp only [retP, Nat.card_Ico]; omega
    · simp only [retP, Nat.card_Ico]; omega
    · refine wellLinkedTo_completeOn ?_ ?_ ?_
      · rw [Finset.disjoint_left]; intro x hx hx'
        simp only [retP, Finset.mem_Ico] at hx hx'; omega
      · intro x hx; simp only [retP, Finset.mem_Ico] at hx ⊢; omega
      · intro x hx; simp only [retP, Finset.mem_Ico] at hx ⊢; omega
  · intro i j hi1 _ hj1 _ hne
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [Paper.Lib.mem_linkVerts] at hx hx'
    obtain ⟨Q, hQ, hxQ⟩ := hx
    obtain ⟨Q', hQ', hxQ'⟩ := hx'
    simp only [retP, Finset.mem_image, Finset.mem_range] at hQ hQ'
    obtain ⟨k, hk, rfl⟩ := hQ
    obtain ⟨k', hk', rfl⟩ := hQ'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxQ hxQ'
    omega
  · intro i h1 h3
    obtain ⟨hL, hc⟩ := retP_linkage i h1 h3
    refine ⟨⟨hL, fun Q hQ => ?_⟩, hc, fun Q hQ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
      simp only [Finset.mem_range] at hk
      exact ⟨⟨8 * i - 4 + k, by simp only [retP, Finset.mem_Ico]; omega, rfl⟩,
        ⟨8 * i + k, by simp only [retP, Finset.mem_Ico]; omega, rfl⟩⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
      simp only [Finset.mem_range] at hk
      refine ⟨by simp [InternallyDisjoint], by simp [InternallyDisjoint],
        fun h hh1 hh3 hhi hhi1 => ?_⟩
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [retP, completeOn_verts, Finset.mem_Ico, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega

theorem retY_anchored : IsAnchored retD retA retY := by
  have h := trivial_heads_tails (R := retY) retA_sub (by rw [retY, starts_trivial])
    (by rw [retY, ends_trivial])
  exact ⟨(Paper.Checks.LibCopy.isXYLinkage_trivial retA_sub).1, ⟨_, h.1⟩, ⟨_, h.2⟩⟩

theorem retY_meet_A : 4 * 1 ≤ meetSetCount (retP.A 1) retY := by decide

theorem retY_meet_B : 4 * 1 ≤ meetSetCount (retP.B 3) retY := by decide

/-- The setting of `lem:return` holds for this instance (`w = 1`, `m = 3`). -/
theorem ret_setting : IsReturnSetting retD retA 1 3 retP retY :=
  ⟨retA_sub, retA_linked, le_rfl, le_rfl, retP_wl, retY_anchored, retY_meet_A, retY_meet_B⟩

/-- A consistent restriction of `S₂` (alone) to width `1`. -/
def retQ : WLData ℕ where
  S := retP.S
  A _ := {8}
  B _ := {12}
  P _ := ∅

theorem retQ_restriction : IsConsistentRestriction retP retQ (4 * 1) 1 2 (3 - 1) := by
  refine ⟨le_rfl, by norm_num, fun i _ _ => rfl, ?_, rfl, ?_, rfl, fun i h1 h2 => absurd h2 (by omega)⟩
  · decide
  · decide

theorem retD_deleteVerts_empty_arc {u v : ℕ} (hu : u < 24) (hv : v < 24) (huv : u ≠ v) :
    (u, v) ∈ (retD.deleteVerts ∅).arcs := by
  simp [Digraph.deleteVerts, Digraph.induce, retD, hu, hv, huv]

theorem retD_reach_empty {u v : ℕ} (hu : u < 24) (hv : v < 24) (huv : u ≠ v) :
    Reachable (retD.deleteVerts ∅) u v :=
  ⟨[u, v], isPath_pair (retD_deleteVerts_empty_arc hu hv huv), rfl, rfl⟩

end AnchorPrep

/-! ### Witnesses for `lem:return` and the steps of its proof -/

/-- Hypotheses of `Paper.Statements.lem_return` (`V = ℕ`): `IsReturnSetting` with `w = 1`, `m = 3` (the
instance `AnchorPrep.ret_setting`). -/
theorem lem_return_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y :=
  ⟨_, _, _, _, _, _, ret_setting⟩

/-- Hypotheses of `Paper.Statements.lem_return.D1_suffices` (`V = ℕ`): the instance of `lem_return_hyps`,
where (D1) holds with the trivial paths at `A(S₁)` and at `B(S₃)`. -/
theorem lem_return_D1_suffices_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      A ⊆ D.verts ∧ IsLinkedSet D A ∧ 1 ≤ w ∧ 3 ≤ m ∧ IsWLPath D p (4 * w) 1 m ∧ IsAnchored D A Y ∧
      EnteredD1 p (4 * w) 1 m Y := by
  refine ⟨retD, retA, 1, 3, retP, retY, retA_sub, retA_linked, le_rfl, le_rfl, retP_wl, retY_anchored,
    ⟨(Finset.Ico 0 4).image (fun v => [v]), ?_, ?_, ?_⟩, ⟨(Finset.Ico 20 24).image (fun v => [v]), ?_, ?_, ?_⟩⟩
    <;> decide

/-- Hypotheses of `Paper.Statements.lem_return.step_1` (`V = ℕ`). -/
theorem lem_return_step_1_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y :=
  ⟨_, _, _, _, _, _, ret_setting⟩

/-- Hypotheses of `Paper.Statements.lem_return.step_2` (`V = ℕ`): in the instance of `lem_return_hyps`
(complete digraph), the Menger-type hypothesis holds (for `|U| = |X| = 1` and `Z = ∅`, by a single arc),
and `AnchorPrep.retQ` is a consistent restriction of `S₂` to width `1`. -/
theorem lem_return_step_2_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y ∧
      (∀ U ⊆ p.B (m - 1), ∀ X ⊆ p.A 2, U.card = X.card → U.card ≤ w →
        ∀ Z : Finset ℕ, Z.card < U.card →
          ∃ Q, IsPath (D.deleteVerts Z) Q ∧ IsXYPath U X Q) ∧
      ∃ q : WLData ℕ, IsConsistentRestriction p q (4 * w) w 2 (m - 1) := by
  refine ⟨retD, retA, 1, 3, retP, retY, ret_setting, ?_, retQ, retQ_restriction⟩
  intro U hU X hX hc hw Z hZ
  have hU1 : U.card = 1 := by omega
  have hZ0 : Z = ∅ := Finset.card_eq_zero.1 (by omega)
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 hU1
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (hc ▸ hU1)
  subst hZ0
  have hu := hU (Finset.mem_singleton_self u)
  have hx := hX (Finset.mem_singleton_self x)
  simp only [retP, Finset.mem_Ico] at hu hx
  exact ⟨[u, x], isPath_pair (retD_deleteVerts_empty_arc (by omega) (by omega) (by omega)),
    ⟨u, Finset.mem_singleton_self u, rfl⟩, ⟨x, Finset.mem_singleton_self x, rfl⟩⟩

/-- Hypotheses of `Paper.Statements.lem_return.step_3` (`V = ℕ`): `U = {12} ⊆ B(S₂)`, `Z = ∅`, and
`B' = ∅` (in this complete digraph every vertex of `B(S₃)` is reachable from `U`, so `B'` must be empty). -/
theorem lem_return_step_3_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y ∧
      ∃ U ⊆ p.B (m - 1), U.card ≤ w ∧ ∃ Z : Finset ℕ, Z.card < U.card ∧
        ∃ B' ⊆ p.B m, ∀ b ∈ B', ¬ ∃ u ∈ U, Reachable (D.deleteVerts Z) u b :=
  ⟨retD, retA, 1, 3, retP, retY, ret_setting, {12}, by decide, by decide, ∅, by decide, ∅,
    Finset.empty_subset _, by simp⟩

/-- Hypotheses of `Paper.Statements.lem_return.step_4` (`V = ℕ`): `U = {12} ⊆ B(S₂)`, `Z = ∅`. -/
theorem lem_return_step_4_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y ∧
      ∃ U ⊆ p.B (m - 1), U.card ≤ w ∧ ∃ Z : Finset ℕ, Z.card < U.card :=
  ⟨retD, retA, 1, 3, retP, retY, ret_setting, {12}, by decide, by decide, ∅, by decide⟩

/-- Hypotheses of `Paper.Statements.lem_return.step_5` (`V = ℕ`): `X = {8} ⊆ A(S₂)`, `Z = ∅`. -/
theorem lem_return_step_5_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y ∧
      ∃ X ⊆ p.A 2, X.card ≤ w ∧ ∃ Z : Finset ℕ, Z.card < X.card :=
  ⟨retD, retA, 1, 3, retP, retY, ret_setting, {8}, by decide, by decide, ∅, by decide⟩

/-- Hypotheses of `Paper.Statements.lem_return.step_6` (`V = ℕ`): `U = {12}`, `X = {8}`, `Z = ∅`; the
vertex `0 ∈ A` lies in `A₁` (arc `12 → 0`) and in `A₂` (arc `0 → 8`). -/
theorem lem_return_step_6_hyps :
    ∃ (D : Digraph ℕ) (A : Finset ℕ) (w m : ℕ) (p : WLData ℕ) (Y : Finset (List ℕ)),
      IsReturnSetting D A w m p Y ∧
      ∃ U ⊆ p.B (m - 1), ∃ X ⊆ p.A 2, U.card = X.card ∧ U.card ≤ w ∧
        ∃ Z : Finset ℕ, Z.card < U.card ∧
          Z.card < (reachableFromIn D Z U A).card ∧ Z.card < (reachingIn D Z X A).card := by
  refine ⟨retD, retA, 1, 3, retP, retY, ret_setting, {12}, by decide, {8}, by decide, rfl, le_rfl, ∅,
    by decide, ?_, ?_⟩
  · rw [Finset.card_empty, Finset.card_pos]
    refine ⟨0, ?_⟩
    simp only [reachableFromIn, Finset.mem_filter]
    exact ⟨by decide, 12, Finset.mem_singleton_self _, retD_reach_empty (by norm_num) (by norm_num)
      (by norm_num)⟩
  · rw [Finset.card_empty, Finset.card_pos]
    refine ⟨0, ?_⟩
    simp only [reachingIn, Finset.mem_filter]
    exact ⟨by decide, 8, Finset.mem_singleton_self _, retD_reach_empty (by norm_num) (by norm_num)
      (by norm_num)⟩

/-! ### The setting of `lem:dense-anchored`: the rows and the columns of a grid -/

namespace AnchorPrep

/-- A path `u → v` crosses every threshold between the values at its ends: if `f(st) ≤ t < f(en)`, some
consecutive pair `u, v` has `f u ≤ t < f v`. -/
theorem exists_cross {α : Type} (f : α → ℕ) (t : ℕ) (r : α → α → Prop) :
    ∀ (l : List α) (a b : α), l.IsChain r → l.head? = some a → l.getLast? = some b → f a ≤ t →
      t < f b → ∃ u v, r u v ∧ u ∈ l ∧ v ∈ l ∧ f u ≤ t ∧ t < f v
  | [], a, b, _, ha, _, _, _ => by simp at ha
  | [x], a, b, _, ha, hb, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at ha hb
    subst ha; subst hb; omega
  | x :: y :: l, a, b, hc, ha, hb, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    rw [List.isChain_cons_cons] at hc
    by_cases hy : t < f y
    · exact ⟨x, y, hc.1, by simp, by simp, h1, hy⟩
    · obtain ⟨u, v, huv, hu, hv, h3, h4⟩ :=
        exists_cross f t r (y :: l) y b hc.2 rfl (by simpa using hb) (by omega) h2
      exact ⟨u, v, huv, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, h3, h4⟩

/-- Row `i` of the grid `[c] × [M]`: `(i,0), (i,1), …, (i,M-1)`. -/
def gridRow (M i : ℕ) : List (ℕ × ℕ) := (List.range M).map (fun j => (i, j))

/-- Column `j` of the grid `[c] × [M]`: `(0,j), (1,j), …, (c-1,j)`. -/
def gridCol (c j : ℕ) : List (ℕ × ℕ) := (List.range c).map (fun i => (i, j))

/-- The linkage `𝓡` of the `c` rows. -/
def gridRows (c M : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range c).image (gridRow M)

/-- The linkage `𝓠*` of the `M` columns. -/
def gridCols (c M : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range M).image (gridCol c)

/-- The vertices of the grid. -/
def gridVerts (c M : ℕ) : Finset (ℕ × ℕ) := Finset.range c ×ˢ Finset.range M

/-- The digraph: the complete digraph on the grid (its arcs play no role in `𝓠*`-minimality, which only
involves `D(𝓡 ∪ 𝓠*)`, the union of the rows and the columns). -/
def gridD (c M : ℕ) : Digraph (ℕ × ℕ) := completeOn (gridVerts c M)

theorem mem_gridRow {M i : ℕ} {v : ℕ × ℕ} : v ∈ gridRow M i ↔ v.1 = i ∧ v.2 < M := by
  rcases v with ⟨a, b⟩
  simp only [gridRow, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl, rfl⟩

theorem mem_gridCol {c j : ℕ} {v : ℕ × ℕ} : v ∈ gridCol c j ↔ v.1 < c ∧ v.2 = j := by
  rcases v with ⟨a, b⟩
  simp only [gridCol, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨hi, rfl⟩
  · rintro ⟨ha, rfl⟩; exact ⟨a, ha, rfl, rfl⟩

theorem gridRow_chain (M i : ℕ) : (gridRow M i).IsChain (fun u v => v = (u.1, u.2 + 1)) := by
  unfold gridRow; rw [List.isChain_map, List.isChain_range]; intro m _; rfl

theorem gridCol_chain (c j : ℕ) : (gridCol c j).IsChain (fun u v => v = (u.1 + 1, u.2)) := by
  unfold gridCol; rw [List.isChain_map, List.isChain_range]; intro m _; rfl

theorem gridRow_head (M i : ℕ) (hM : 1 ≤ M) : (gridRow M i).head? = some (i, 0) := by
  simp [gridRow, List.head?_range, show M ≠ 0 by omega]

theorem gridRow_last (M i : ℕ) (hM : 1 ≤ M) : (gridRow M i).getLast? = some (i, M - 1) := by
  simp [gridRow, List.getLast?_range, show M ≠ 0 by omega]

theorem gridD_arc {c M : ℕ} {u v : ℕ × ℕ} (hu : u.1 < c ∧ u.2 < M) (hv : v.1 < c ∧ v.2 < M)
    (huv : u ≠ v) : (u, v) ∈ (gridD c M).arcs := by
  simp only [gridD, mem_completeOn_arcs, gridVerts, Finset.mem_product, Finset.mem_range]
  exact ⟨hu, hv, huv⟩

theorem gridRow_isPath {c M i : ℕ} (hi : i < c) (hM : 1 ≤ M) : IsPath (gridD c M) (gridRow M i) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [gridRow, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  · intro v hv
    rw [mem_gridRow] at hv
    simp only [gridD, completeOn_verts, gridVerts, Finset.mem_product, Finset.mem_range]; omega
  · refine (gridRow_chain M i).imp_of_mem_imp (fun u v hu hv h => ?_)
    rw [mem_gridRow] at hu hv
    subst h
    exact gridD_arc (by omega) (by simp only at hv; omega) (by simp [Prod.ext_iff])
  · exact List.nodup_range.map (fun a b h => by simpa using h)

theorem gridCol_isPath {c M j : ℕ} (hj : j < M) (hc : 1 ≤ c) : IsPath (gridD c M) (gridCol c j) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [gridCol, ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
  · intro v hv
    rw [mem_gridCol] at hv
    simp only [gridD, completeOn_verts, gridVerts, Finset.mem_product, Finset.mem_range]; omega
  · refine (gridCol_chain c j).imp_of_mem_imp (fun u v hu hv h => ?_)
    rw [mem_gridCol] at hu hv
    subst h
    exact gridD_arc (by omega) (by simp only at hv; omega) (by simp [Prod.ext_iff])
  · exact List.nodup_range.map (fun a b h => by simpa using h)

theorem gridRows_linkage {c M : ℕ} (hM : 1 ≤ M) : IsLinkage (gridD c M) (gridRows c M) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact gridRow_isPath (Finset.mem_range.1 hi) hM
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hii : i ≠ i' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, mem_gridRow] at hv hv'
    exact hii (hv.1.symm.trans hv'.1)

theorem gridCols_linkage {c M : ℕ} (hc : 1 ≤ c) : IsLinkage (gridD c M) (gridCols c M) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    exact gridCol_isPath (Finset.mem_range.1 hj) hc
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, mem_gridCol] at hv hv'
    exact hjj (hv.2.symm.trans hv'.2)

theorem gridRows_card {c M : ℕ} (hM : 1 ≤ M) : (gridRows c M).card = c := by
  rw [gridRows, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ i' _ h
  have hmem : ((i, 0) : ℕ × ℕ) ∈ gridRow M i := mem_gridRow.2 ⟨rfl, hM⟩
  rw [show gridRow M i = gridRow M i' from h] at hmem
  exact (mem_gridRow.1 hmem).1

theorem gridCols_card {c M : ℕ} (hc : 1 ≤ c) : (gridCols c M).card = M := by
  rw [gridCols, Finset.card_image_of_injOn, Finset.card_range]
  intro j _ j' _ h
  have hmem : ((0, j) : ℕ × ℕ) ∈ gridCol c j := mem_gridCol.2 ⟨hc, rfl⟩
  rw [show gridCol c j = gridCol c j' from h] at hmem
  exact (mem_gridCol.1 hmem).2

/-- Every column meets all `c` rows. -/
theorem gridCol_meetCount {c M j : ℕ} (hj : j < M) (hM : 1 ≤ M) :
    meetCount (gridCol c j) (gridRows c M) = c := by
  unfold meetCount
  rw [Finset.filter_true_of_mem, gridRows_card hM]
  intro Q hQ
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
  exact ⟨(i, j), mem_gridCol.2 ⟨Finset.mem_range.1 hi, rfl⟩, mem_gridRow.2 ⟨rfl, hj⟩⟩

/-- The arcs of `D(𝓡 ∪ 𝓠*)`: from a vertex of row `< c`, one step right or one step down. -/
theorem grid_union_arc {c M : ℕ} {f : (ℕ × ℕ) × (ℕ × ℕ)}
    (hf : f ∈ (linkUnion (gridRows c M) (linkGraph (gridCols c M))).arcs) :
    f.1.1 < c ∧ (f.2 = (f.1.1, f.1.2 + 1) ∨ f.2 = (f.1.1 + 1, f.1.2)) := by
  simp only [linkUnion, Digraph.union, Finset.mem_union] at hf
  rcases hf with hf | hf
  · rw [Paper.Lib.mem_linkGraph_arcs] at hf
    obtain ⟨Q, hQ, hfQ⟩ := hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    rw [Paper.Lib.mem_listGraph_arcs] at hfQ
    have h1 := mem_gridRow.1 (Paper.Lib.fst_mem_of_mem_listArcs hfQ.1)
    refine ⟨h1.1 ▸ Finset.mem_range.1 hi, Or.inl ?_⟩
    exact Paper.Lib.isChain_iff_listArcs.1 (gridRow_chain M i) f hfQ.1
  · rw [Paper.Lib.mem_linkGraph_arcs] at hf
    obtain ⟨Q, hQ, hfQ⟩ := hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [Paper.Lib.mem_listGraph_arcs] at hfQ
    have h1 := mem_gridCol.1 (Paper.Lib.fst_mem_of_mem_listArcs hfQ.1)
    exact ⟨h1.1, Or.inr (Paper.Lib.isChain_iff_listArcs.1 (gridCol_chain c j) f hfQ.1)⟩

/-- The rows are `𝓠*`-minimal for the columns `𝓠*` (`def:minimal`): after the deletion of a row arc
`(i₀,j₀)(i₀,j₀+1)` from `D(𝓡 ∪ 𝓠*)`, every path from the first to the last column meets the set of the
`c - 1` vertices `(i,j₀)`, `i < i₀`, and `(i,j₀+1)`, `i₀ < i < c`; so there are no `c` disjoint such
paths. -/
theorem grid_isLinkMinimal {c M : ℕ} (hM : 1 ≤ M) :
    IsLinkMinimal (gridCols c M) (gridRows c M) := by
  classical
  intro e he _ hL
  obtain ⟨L, hL, hcard⟩ := hL
  rw [Paper.Lib.mem_linkGraph_arcs] at he
  obtain ⟨Q, hQ, heQ⟩ := he
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hQ
  rw [Finset.mem_range] at hi₀
  rw [Paper.Lib.mem_listGraph_arcs] at heQ
  have he2 : e.2 = (e.1.1, e.1.2 + 1) := Paper.Lib.isChain_iff_listArcs.1 (gridRow_chain M i₀) e heQ.1
  have he1 := mem_gridRow.1 (Paper.Lib.fst_mem_of_mem_listArcs heQ.1)
  have he2' := mem_gridRow.1 (Paper.Lib.snd_mem_of_mem_listArcs heQ.1)
  obtain ⟨⟨a, j₀⟩, b⟩ := e
  simp only at he2 he1 he2'
  subst he2
  simp only at he1 he2'
  obtain ⟨rfl, -⟩ := he1
  -- the separator
  let X : Finset (ℕ × ℕ) :=
    (Finset.range a).image (fun i => (i, j₀)) ∪ (Finset.Ioo a c).image (fun i => (i, j₀ + 1))
  have hX : X.card < L.card := by
    rw [hcard, gridRows_card hM]
    calc X.card ≤ ((Finset.range a).image (fun i => (i, j₀))).card +
          ((Finset.Ioo a c).image (fun i => (i, j₀ + 1))).card := Finset.card_union_le _ _
      _ ≤ (Finset.range a).card + (Finset.Ioo a c).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
      _ = a + (c - a - 1) := by rw [Finset.card_range, Nat.card_Ioo]
      _ < c := by omega
  have hmeet : ∀ P ∈ L, ∃ x ∈ X, x ∈ P := by
    intro P hP
    have hPw := (hL.1.1 P hP).1
    obtain ⟨⟨s, hs, hsP⟩, ⟨t, ht, htP⟩⟩ := hL.2 P hP
    rw [Paper.Lib.mem_starts] at hs
    rw [Paper.Lib.mem_ends] at ht
    obtain ⟨Qs, hQs, hQss⟩ := hs
    obtain ⟨Qt, hQt, hQtt⟩ := ht
    obtain ⟨is, -, rfl⟩ := Finset.mem_image.1 hQs
    obtain ⟨it, -, rfl⟩ := Finset.mem_image.1 hQt
    have hs0 : s = (is, 0) := by
      have h := gridRow_head M is hM
      rw [StartsAt, h] at hQss
      exact (Option.some.inj hQss).symm
    have ht0 : t = (it, M - 1) := by
      have h := gridRow_last M it hM
      rw [EndsAt, h] at hQtt
      exact (Option.some.inj hQtt).symm
    obtain ⟨u, v, huv, hu, hv, h1, h2⟩ :=
      exists_cross (fun x => x.2) j₀ _ P s t hPw.2.2 hsP htP (by rw [hs0]; omega)
        (by rw [ht0]; simp only; omega)
    obtain ⟨hne, hin⟩ := Finset.mem_erase.1 huv
    obtain ⟨hu1, hdir⟩ := grid_union_arc hin
    rcases hdir with h | h
    · obtain ⟨u1, u2⟩ := u
      simp only at h h1 h2 hu1 hne
      subst h
      simp only at h2
      have hu2 : u2 = j₀ := by omega
      subst hu2
      have hua : u1 ≠ a := fun h' => hne (by rw [h'])
      rcases Nat.lt_or_gt_of_ne hua with hlt | hgt
      · exact ⟨(u1, u2), Finset.mem_union_left _ (Finset.mem_image.2 ⟨u1, Finset.mem_range.2 hlt, rfl⟩), hu⟩
      · exact ⟨(u1, u2 + 1), Finset.mem_union_right _
          (Finset.mem_image.2 ⟨u1, Finset.mem_Ioo.2 ⟨hgt, hu1⟩, rfl⟩), hv⟩
    · simp only at h
      rw [h] at h2; simp only at h2; omega
  choose! φ hφX hφP using hmeet
  obtain ⟨P, hP, P', hP', hPP, hφ⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hX (f := φ) (fun P hP => hφX P hP)
  exact hPP (Paper.Lib.IsLinkage.eq_of_mem hL.1 hP hP' (hφP P hP) (hφ ▸ hφP P' hP'))

/-- The number of rows: `c = ⌈n_*(4,1)⌉ + 1 ≥ n_*(4,1)` (at `w = ℓ = 1`, `δ = 1`). -/
noncomputable def gridC : ℕ := ⌈densNStar (4 * 1) (1 + 4) 1⌉₊ + 1

/-- The number of columns: `M = (⌈γ(4,1)⌉ + 1) c ≥ γ(4,1) c`. -/
noncomputable def gridM : ℕ := (⌈densGamma (4 * 1) (1 + 4) 1⌉₊ + 1) * gridC

theorem gridC_pos : 1 ≤ gridC := by unfold gridC; omega

theorem gridM_pos : 1 ≤ gridM := by
  unfold gridM; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := gridC_pos; omega))

theorem grid_nstar : densNStar (4 * 1) (1 + 4) 1 ≤ (gridC : ℝ) := by
  unfold gridC; push_cast; linarith [Nat.le_ceil (densNStar (4 * 1) (1 + 4) 1)]

theorem grid_filter :
    (gridCols gridC gridM).filter (fun Q => (1 : ℝ) * gridC ≤ meetCount Q (gridRows gridC gridM)) =
      gridCols gridC gridM := by
  rw [Finset.filter_true_of_mem]
  intro Q hQ
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
  rw [gridCol_meetCount (Finset.mem_range.1 hj) gridM_pos, one_mul]

theorem grid_gamma :
    densGamma (4 * 1) (1 + 4) 1 * gridC ≤
      (((gridCols gridC gridM).filter
        (fun Q => (1 : ℝ) * gridC ≤ meetCount Q (gridRows gridC gridM))).card : ℝ) := by
  rw [grid_filter, gridCols_card gridC_pos]
  unfold gridM
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.le_ceil (densGamma (4 * 1) (1 + 4) 1)])
    (Nat.cast_nonneg _)

theorem grid_A_sub : gridVerts gridC gridM ⊆ (gridD gridC gridM).verts := subset_rfl

theorem grid_starts_sub : starts (gridRows gridC gridM) ⊆ gridVerts gridC gridM :=
  Paper.Lib.starts_subset_linkVerts.trans (Paper.Lib.IsLinkage.linkVerts_subset (gridRows_linkage gridM_pos))

theorem grid_ends_sub : ends (gridRows gridC gridM) ⊆ gridVerts gridC gridM :=
  Paper.Lib.ends_subset_linkVerts.trans (Paper.Lib.IsLinkage.linkVerts_subset (gridRows_linkage gridM_pos))

theorem gridCols_anchored : IsAnchored (gridD gridC gridM) (gridVerts gridC gridM) (gridCols gridC gridM) := by
  have hL := gridCols_linkage (M := gridM) gridC_pos
  have h := trivial_heads_tails (R := gridCols gridC gridM) grid_A_sub
    (Paper.Lib.starts_subset_linkVerts.trans (Paper.Lib.IsLinkage.linkVerts_subset hL))
    (Paper.Lib.ends_subset_linkVerts.trans (Paper.Lib.IsLinkage.linkVerts_subset hL))
  exact ⟨hL, ⟨_, h.1⟩, ⟨_, h.2⟩⟩

theorem gridRows_anchored : IsAnchored (gridD gridC gridM) (gridVerts gridC gridM) (gridRows gridC gridM) := by
  have h := trivial_heads_tails (R := gridRows gridC gridM) grid_A_sub grid_starts_sub grid_ends_sub
  exact ⟨gridRows_linkage gridM_pos, ⟨_, h.1⟩, ⟨_, h.2⟩⟩

end AnchorPrep

/-! ### Witnesses for `lem:dense-anchored` and the steps of its proof -/

/-- Hypotheses of `Paper.Statements.lem_dense_anchored` (`V = ℕ × ℕ`): `w = ℓ = 1`, `δ = 1`; `D` the complete
digraph on the grid `[c] × [M]` and `A` all its vertices; `𝓠*` the `M` columns (anchored by trivial heads and
tails), `𝓡` the `c` rows with `c = ⌈n_*(4,1)⌉ + 1` and `M = (⌈γ(4,1)⌉ + 1)c`; every column meets all `c ≥ δc`
rows, so at least `γ(4,1)c` columns are counted; the rows are `𝓠*`-minimal (`AnchorPrep.grid_isLinkMinimal`). -/
theorem lem_dense_anchored_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (A : Finset (ℕ × ℕ)), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w ∧ 1 ≤ ℓ ∧ IsDensDelta δ ∧
      ∃ (Qs R : Finset (List (ℕ × ℕ))) (c : ℕ), IsAnchored D A Qs ∧ IsLinkage D R ∧
        IsLinkMinimal Qs R ∧ R.card = c ∧ densNStar (4 * w) (ℓ + 4) δ ≤ c ∧ starts R ⊆ A ∧
        ends R ⊆ A ∧
        densGamma (4 * w) (ℓ + 4) δ * c ≤ ((Qs.filter (fun Q => δ * c ≤ meetCount Q R)).card : ℝ) :=
  ⟨gridD gridC gridM, gridVerts gridC gridM, grid_A_sub, isLinkedSet_completeOn subset_rfl, 1, 1, 1,
    le_rfl, le_rfl, ⟨one_pos, 1, by norm_num⟩, gridCols gridC gridM, gridRows gridC gridM, gridC,
    gridCols_anchored, gridRows_linkage gridM_pos, grid_isLinkMinimal gridM_pos,
    gridRows_card gridM_pos, grid_nstar, grid_starts_sub, grid_ends_sub, grid_gamma⟩

/-- Hypotheses of `Paper.Statements.lem_dense_anchored.step_2` (`V = ℕ × ℕ`): the instance of
`lem_dense_anchored_hyps`, with `𝓗` the set of all columns. -/
theorem lem_dense_anchored_step_2_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (A : Finset (ℕ × ℕ)), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w ∧ 1 ≤ ℓ ∧ IsDensDelta δ ∧
      ∃ (Qs R : Finset (List (ℕ × ℕ))) (c : ℕ), IsAnchored D A Qs ∧ IsLinkage D R ∧
        IsLinkMinimal Qs R ∧ R.card = c ∧ densNStar (4 * w) (ℓ + 4) δ ≤ c ∧ starts R ⊆ A ∧
        ends R ⊆ A ∧
        ∃ H : Finset (List (ℕ × ℕ)), H = Qs.filter (fun Q => δ * c ≤ meetCount Q R) ∧
          densGamma (4 * w) (ℓ + 4) δ * c ≤ (H.card : ℝ) :=
  ⟨gridD gridC gridM, gridVerts gridC gridM, grid_A_sub, isLinkedSet_completeOn subset_rfl, 1, 1, 1,
    le_rfl, le_rfl, ⟨one_pos, 1, by norm_num⟩, gridCols gridC gridM, gridRows gridC gridM, gridC,
    gridCols_anchored, gridRows_linkage gridM_pos, grid_isLinkMinimal gridM_pos,
    gridRows_card gridM_pos, grid_nstar, grid_starts_sub, grid_ends_sub, _, rfl, grid_gamma⟩

/-- Hypotheses of `Paper.Statements.lem_dense_anchored.step_pairs` (`V = ℕ × ℕ`): the instance of
`lem_dense_anchored_hyps`, with `𝓗` the set of the columns that meet at least `δc` rows (all columns). The
`example` after it applies the statement to this instance. -/
theorem lem_dense_anchored_step_pairs_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (A : Finset (ℕ × ℕ)), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w ∧ 1 ≤ ℓ ∧ IsDensDelta δ ∧
      ∃ (Qs R : Finset (List (ℕ × ℕ))) (c : ℕ), IsAnchored D A Qs ∧ IsLinkage D R ∧
        IsLinkMinimal Qs R ∧ R.card = c ∧ densNStar (4 * w) (ℓ + 4) δ ≤ c ∧ starts R ⊆ A ∧
        ends R ⊆ A ∧ ∃ H : Finset (List (ℕ × ℕ)), H = Qs.filter (fun Q => δ * c ≤ meetCount Q R) :=
  ⟨gridD gridC gridM, gridVerts gridC gridM, grid_A_sub, isLinkedSet_completeOn subset_rfl, 1, 1, 1,
    le_rfl, le_rfl, ⟨one_pos, 1, by norm_num⟩, gridCols gridC gridM, gridRows gridC gridM, gridC,
    gridCols_anchored, gridRows_linkage gridM_pos, grid_isLinkMinimal gridM_pos,
    gridRows_card gridM_pos, grid_nstar, grid_starts_sub, grid_ends_sub, _, rfl⟩

/-- `Paper.Statements.lem_dense_anchored.step_pairs` applied to the instance of
`lem_dense_anchored_step_pairs_hyps` (`δ = 1`): at least `δ · c · |𝓗|` pairs of rows and heavy columns
meet. -/
example (h : Paper.Statements.lem_dense_anchored.step_pairs) :
    (1 : ℝ) * gridC *
        ((gridCols gridC gridM).filter (fun Q => (1 : ℝ) * gridC ≤ meetCount Q (gridRows gridC gridM))).card ≤
      ((meetPairs (gridRows gridC gridM) ((gridCols gridC gridM).filter
        (fun Q => (1 : ℝ) * gridC ≤ meetCount Q (gridRows gridC gridM)))).card : ℝ) :=
  h _ (gridD gridC gridM) (gridVerts gridC gridM) grid_A_sub (isLinkedSet_completeOn subset_rfl) 1 1 1
    le_rfl le_rfl ⟨one_pos, 1, by norm_num⟩ _ _ gridC gridCols_anchored (gridRows_linkage gridM_pos)
    (grid_isLinkMinimal gridM_pos) (gridRows_card gridM_pos) grid_nstar grid_starts_sub grid_ends_sub _ rfl

/-- Hypotheses of `Paper.Statements.lem_dense_anchored.step_5` (`V = ℕ × ℕ`): the instance of
`lem_dense_anchored_hyps`. -/
theorem lem_dense_anchored_step_5_hyps :
    ∃ (D : Digraph (ℕ × ℕ)) (A : Finset (ℕ × ℕ)), A ⊆ D.verts ∧ IsLinkedSet D A ∧
      ∃ (w ℓ : ℕ) (δ : ℝ), 1 ≤ w ∧ 1 ≤ ℓ ∧ IsDensDelta δ ∧
      ∃ (Qs R : Finset (List (ℕ × ℕ))) (c : ℕ), IsAnchored D A Qs ∧ IsLinkage D R ∧
        IsLinkMinimal Qs R ∧ R.card = c ∧ densNStar (4 * w) (ℓ + 4) δ ≤ c ∧ starts R ⊆ A ∧
        ends R ⊆ A ∧ ∃ H : Finset (List (ℕ × ℕ)), H = Qs.filter (fun Q => δ * c ≤ meetCount Q R) :=
  ⟨gridD gridC gridM, gridVerts gridC gridM, grid_A_sub, isLinkedSet_completeOn subset_rfl, 1, 1, 1,
    le_rfl, le_rfl, ⟨one_pos, 1, by norm_num⟩, gridCols gridC gridM, gridRows gridC gridM, gridC,
    gridCols_anchored, gridRows_linkage gridM_pos, grid_isLinkMinimal gridM_pos,
    gridRows_card gridM_pos, grid_nstar, grid_starts_sub, grid_ends_sub, _, rfl⟩

end Paper.Checks
