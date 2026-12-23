import Paper.Statements.Geo
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Paper.Checks.LibCopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Instances for the checks of Section 9 (`sec:geo`)

Helper lemmas and explicit instances used by `Paper.Checks.Geo` (non-vacuity witnesses of the
statements of `Paper.Statements.Geo`):

* lower bounds on the distances `d_ω(S,·)`, `d_ω(·,T)`, `d_ω(S,T)` from potentials (a function
  `p` with `p(v) - p(u) ≤ ω(v)` on every arc), and upper bounds from explicit paths;
* the box digraph `box W H` on `ℕ × ℕ` (vertices `(x,y)` with `x < W`, `y < H`, arcs to the right
  and downwards) and its horizontal and vertical segments `hseg`, `vseg`;
* the rank time: equal ranks on `X` mean equal values.
-/

set_option linter.unusedSectionVars false

namespace Paper.Checks.GeoAux

open Paper.Defs Paper.Lib

section Dist

variable {V : Type} [DecidableEq V]

theorem mem_pathsOf {G : Digraph V} {Q : List V} : Q ∈ pathsOf G ↔ IsPath G Q :=
  Set.Finite.mem_toFinset _

@[simp] theorem omegaLength_nil (ω : V → ℝ) : omegaLength ω [] = 0 := rfl

@[simp] theorem omegaLength_cons (ω : V → ℝ) (a : V) (W : List V) :
    omegaLength ω (a :: W) = ω a + omegaLength ω W := by
  simp [omegaLength]

theorem omegaLength_one (W : List V) : omegaLength (fun _ => (1 : ℝ)) W = W.length := by
  induction W with
  | nil => simp
  | cons a W ih => rw [omegaLength_cons, ih, List.length_cons]; push_cast; ring

/-- A potential `p` with `p(v) - p(u) ≤ ω(v)` on every arc grows along a walk by at most its
`ω`-length minus `ω` of the first vertex. -/
theorem potential_walk {G : Digraph V} {ω p : V → ℝ}
    (hp : ∀ u v, (u, v) ∈ G.arcs → p v - p u ≤ ω v) :
    ∀ (W : List V) (x y : V), IsWalk G W → StartsAt W x → EndsAt W y →
      p y - p x ≤ omegaLength ω W - ω x
  | [], _, _, hW, _, _ => absurd rfl hW.1
  | [a], x, y, _, hx, hy => by
      simp only [startsAt_cons, endsAt_singleton] at hx hy
      subst hx; subst hy; simp
  | a :: b :: rest, x, y, hW, hx, hy => by
      simp only [startsAt_cons] at hx
      subst hx
      obtain ⟨hab, hW'⟩ := isWalk_cons_cons.1 hW
      have ih := potential_walk hp (b :: rest) b y hW' (by simp) (endsAt_cons_cons.1 hy)
      have := hp _ _ hab
      simp only [omegaLength_cons] at ih ⊢
      linarith

theorem le_distFrom {G : Digraph V} {ω p : V → ℝ} {S : Finset V} (v : V)
    (hp : ∀ u w, (u, w) ∈ G.arcs → p w - p u ≤ ω w) (hS : ∀ s ∈ S, p s ≤ ω s) :
    ((p v : ℝ) : WithTop ℝ) ≤ distFrom G ω S v := by
  unfold distFrom
  apply Finset.le_min
  intro b hb
  simp only [Finset.mem_image, Finset.mem_filter] at hb
  obtain ⟨Q, ⟨hQ, ⟨s, hs, hst⟩, hen⟩, rfl⟩ := hb
  have h1 := potential_walk hp Q s v (mem_pathsOf.1 hQ).1 hst hen
  have h2 := hS s hs
  exact WithTop.coe_le_coe.2 (by linarith)

theorem distFrom_le {G : Digraph V} {ω : V → ℝ} {S : Finset V} {v : V} {Q : List V}
    (hQ : IsPath G Q) (hs : ∃ s ∈ S, StartsAt Q s) (hv : EndsAt Q v) :
    distFrom G ω S v ≤ ((omegaLength ω Q : ℝ) : WithTop ℝ) := by
  unfold distFrom
  apply Finset.min_le
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨Q, ⟨mem_pathsOf.2 hQ, hs, hv⟩, rfl⟩

theorem distFrom_eq {G : Digraph V} {ω p : V → ℝ} {S : Finset V} {v : V} {Q : List V}
    (hp : ∀ u w, (u, w) ∈ G.arcs → p w - p u ≤ ω w) (hS : ∀ s ∈ S, p s ≤ ω s)
    (hQ : IsPath G Q) (hs : ∃ s ∈ S, StartsAt Q s) (hv : EndsAt Q v) (hl : omegaLength ω Q = p v) :
    distFrom G ω S v = ((p v : ℝ) : WithTop ℝ) :=
  le_antisymm (hl ▸ distFrom_le hQ hs hv) (le_distFrom v hp hS)

theorem le_distTo {G : Digraph V} {ω q : V → ℝ} {T : Finset V} (v : V)
    (hq : ∀ u w, (u, w) ∈ G.arcs → q u - q w ≤ ω w) (hT : ∀ t ∈ T, q t ≤ 0) :
    ((q v : ℝ) : WithTop ℝ) ≤ distTo G ω v T := by
  unfold distTo
  apply Finset.le_min
  intro b hb
  simp only [Finset.mem_image, Finset.mem_filter] at hb
  obtain ⟨Q, ⟨hQ, hst, t, ht, hen⟩, rfl⟩ := hb
  have h1 := potential_walk (p := fun x => - q x) (fun u w h => by have := hq u w h; linarith)
    Q v t (mem_pathsOf.1 hQ).1 hst hen
  have h2 := hT t ht
  exact WithTop.coe_le_coe.2 (by linarith)

theorem distTo_le {G : Digraph V} {ω : V → ℝ} {T : Finset V} {v : V} {Q : List V}
    (hQ : IsPath G Q) (hv : StartsAt Q v) (ht : ∃ t ∈ T, EndsAt Q t) :
    distTo G ω v T ≤ ((omegaLength ω Q - ω v : ℝ) : WithTop ℝ) := by
  unfold distTo
  apply Finset.min_le
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨Q, ⟨mem_pathsOf.2 hQ, hv, ht⟩, rfl⟩

theorem distTo_eq {G : Digraph V} {ω q : V → ℝ} {T : Finset V} {v : V} {Q : List V}
    (hq : ∀ u w, (u, w) ∈ G.arcs → q u - q w ≤ ω w) (hT : ∀ t ∈ T, q t ≤ 0)
    (hQ : IsPath G Q) (hv : StartsAt Q v) (ht : ∃ t ∈ T, EndsAt Q t)
    (hl : omegaLength ω Q - ω v = q v) :
    distTo G ω v T = ((q v : ℝ) : WithTop ℝ) :=
  le_antisymm (hl ▸ distTo_le hQ hv ht) (le_distTo v hq hT)

theorem le_distST {G : Digraph V} {ω p : V → ℝ} {S T : Finset V} {m : ℝ}
    (hp : ∀ u w, (u, w) ∈ G.arcs → p w - p u ≤ ω w) (hS : ∀ s ∈ S, p s ≤ ω s)
    (hT : ∀ t ∈ T, m ≤ p t) :
    ((m : ℝ) : WithTop ℝ) ≤ distST G ω S T := by
  unfold distST
  apply Finset.le_min
  intro b hb
  simp only [Finset.mem_image, Finset.mem_filter] at hb
  obtain ⟨Q, ⟨hQ, ⟨s, hs, hst⟩, t, ht, hen⟩, rfl⟩ := hb
  have h1 := potential_walk hp Q s t (mem_pathsOf.1 hQ).1 hst hen
  have h2 := hS s hs
  have h3 := hT t ht
  exact WithTop.coe_le_coe.2 (by linarith)

theorem distST_le {G : Digraph V} {ω : V → ℝ} {S T : Finset V} {Q : List V}
    (hQ : IsPath G Q) (hst : IsXYPath S T Q) :
    distST G ω S T ≤ ((omegaLength ω Q : ℝ) : WithTop ℝ) := by
  unfold distST
  apply Finset.min_le
  simp only [Finset.mem_image, Finset.mem_filter]
  exact ⟨Q, ⟨mem_pathsOf.2 hQ, hst⟩, rfl⟩

/-- A path is a shortest `S`-`T`-path if a potential certifies the lower bound. -/
theorem isShortestST_of_potential {G : Digraph V} {ω p : V → ℝ} {S T : Finset V} {Q : List V}
    (hp : ∀ u w, (u, w) ∈ G.arcs → p w - p u ≤ ω w) (hS : ∀ s ∈ S, p s ≤ ω s)
    (hT : ∀ t ∈ T, omegaLength ω Q ≤ p t) (hQ : IsPath G Q) (hst : IsXYPath S T Q) :
    IsShortestST G ω S T Q :=
  ⟨hQ, hst, le_antisymm (le_distST hp hS hT) (distST_le hQ hst)⟩

/-- Equal rank times at two points of `X` mean equal values. -/
theorem rankTime_inj {Φ : V → WithTop ℝ} {X : Finset V} {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (h : rankTime Φ X u = rankTime Φ X v) : Φ u = Φ v := by
  classical
  have key : ∀ a b, a ∈ X → b ∈ X → Φ a < Φ b → rankTime Φ X a < rankTime Φ X b := by
    intro a b ha _ hab
    unfold rankTime
    have : ((X.image Φ).filter (fun y => y < Φ a)) ⊂ ((X.image Φ).filter (fun y => y < Φ b)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨Φ a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_image]; exact ⟨⟨a, ha, rfl⟩, hab⟩
        · simp
      · intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, lt_trans hy.2 hab⟩
    exact_mod_cast Finset.card_lt_card this
  rcases lt_trichotomy (Φ u) (Φ v) with hlt | heq | hgt
  · exact absurd h (ne_of_lt (key u v hu hv hlt))
  · exact heq
  · exact absurd h.symm (ne_of_lt (key v u hv hu hgt))

end Dist


/-! ### The box digraph and its segments -/

section Box

/-- The box digraph on `ℕ × ℕ`: vertices `(x,y)` with `x < W` and `y < H`, arcs `(x,y) → (x+1,y)`
and `(x,y) → (x,y+1)` inside the box. -/
def box (W H : ℕ) : Digraph (ℕ × ℕ) where
  verts := Finset.range W ×ˢ Finset.range H
  arcs := ((Finset.range W ×ˢ Finset.range H) ×ˢ (Finset.range W ×ˢ Finset.range H)).filter
    (fun e => e.2 = (e.1.1 + 1, e.1.2) ∨ e.2 = (e.1.1, e.1.2 + 1))
  arcs_sub := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_product] at he
    exact ⟨Finset.mem_product.2 he.1.1, Finset.mem_product.2 he.1.2⟩
  loopless := by
    intro e he h
    simp only [Finset.mem_filter] at he
    rcases he.2 with h' | h' <;> rw [h'] at h <;> simp [Prod.ext_iff] at h

theorem mem_box_verts {W H : ℕ} {v : ℕ × ℕ} : v ∈ (box W H).verts ↔ v.1 < W ∧ v.2 < H := by
  simp [box]

theorem mem_box_arcs {W H : ℕ} {u v : ℕ × ℕ} :
    (u, v) ∈ (box W H).arcs ↔ (u.1 < W ∧ u.2 < H) ∧ (v.1 < W ∧ v.2 < H) ∧
      (v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1)) := by
  simp [box, and_assoc]

/-- Every arc of the box goes one step to the right or one step down. -/
theorem box_arc {W H : ℕ} {u v : ℕ × ℕ} (h : (u, v) ∈ (box W H).arcs) :
    v = (u.1 + 1, u.2) ∨ v = (u.1, u.2 + 1) := (mem_box_arcs.1 h).2.2

/-- The arcs traversed by `f a, f (a+1), …, f (a+m-1)`. -/
theorem mem_listArcs_map_range' {α : Type} (f : ℕ → α) : ∀ (a m : ℕ) (e : α × α),
    e ∈ listArcs ((List.range' a m).map f) → ∃ k, a ≤ k ∧ k + 1 < a + m ∧ e = (f k, f (k + 1))
  | a, 0, e, h => by simp at h
  | a, 1, e, h => by simp at h
  | a, m + 2, e, h => by
      rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, listArcs_cons_cons] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, le_refl _, by omega, rfl⟩
      · rw [← List.map_cons, ← List.range'_succ] at h
        obtain ⟨k, hk1, hk2, rfl⟩ := mem_listArcs_map_range' f (a + 1) (m + 1) e h
        exact ⟨k, by omega, by omega, rfl⟩

/-- The horizontal segment `(a,y), (a+1,y), …, (a+m-1,y)`. -/
def hseg (y a m : ℕ) : List (ℕ × ℕ) := (List.range' a m).map (fun x => (x, y))

/-- The vertical segment `(x,b), (x,b+1), …, (x,b+m-1)`. -/
def vseg (x b m : ℕ) : List (ℕ × ℕ) := (List.range' b m).map (fun y => (x, y))

theorem mem_hseg {y a m : ℕ} {v : ℕ × ℕ} : v ∈ hseg y a m ↔ v.2 = y ∧ a ≤ v.1 ∧ v.1 < a + m := by
  obtain ⟨x, y'⟩ := v
  simp only [hseg, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨x', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨x, ⟨h1, h2⟩, rfl, rfl⟩

theorem mem_vseg {x b m : ℕ} {v : ℕ × ℕ} : v ∈ vseg x b m ↔ v.1 = x ∧ b ≤ v.2 ∧ v.2 < b + m := by
  obtain ⟨x', y⟩ := v
  simp only [vseg, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨y', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨y, ⟨h1, h2⟩, rfl, rfl⟩

theorem length_hseg (y a m : ℕ) : (hseg y a m).length = m := by simp [hseg]

theorem length_vseg (x b m : ℕ) : (vseg x b m).length = m := by simp [vseg]

theorem nodup_hseg (y a m : ℕ) : (hseg y a m).Nodup :=
  (List.nodup_range' (s := a) (n := m)).map (fun x x' h => by simpa using h)

theorem nodup_vseg (x b m : ℕ) : (vseg x b m).Nodup :=
  (List.nodup_range' (s := b) (n := m)).map (fun y y' h => by simpa using h)

theorem startsAt_hseg {y a m : ℕ} (hm : m ≠ 0) : StartsAt (hseg y a m) (a, y) := by
  simp [StartsAt, hseg, List.head?_range', hm]

theorem startsAt_vseg {x b m : ℕ} (hm : m ≠ 0) : StartsAt (vseg x b m) (x, b) := by
  simp [StartsAt, vseg, List.head?_range', hm]

theorem endsAt_hseg {y a m : ℕ} (hm : m ≠ 0) : EndsAt (hseg y a m) (a + m - 1, y) := by
  simp [EndsAt, hseg, List.getLast?_range', hm]

theorem endsAt_vseg {x b m : ℕ} (hm : m ≠ 0) : EndsAt (vseg x b m) (x, b + m - 1) := by
  simp [EndsAt, vseg, List.getLast?_range', hm]

theorem mem_listArcs_hseg {y a m : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (h : e ∈ listArcs (hseg y a m)) :
    ∃ k, a ≤ k ∧ k + 1 < a + m ∧ e = ((k, y), (k + 1, y)) :=
  mem_listArcs_map_range' (fun x => (x, y)) a m e h

theorem mem_listArcs_vseg {x b m : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} (h : e ∈ listArcs (vseg x b m)) :
    ∃ k, b ≤ k ∧ k + 1 < b + m ∧ e = ((x, k), (x, k + 1)) :=
  mem_listArcs_map_range' (fun y => (x, y)) b m e h

theorem isPath_hseg {W H y a m : ℕ} (hm : m ≠ 0) (hW : a + m ≤ W) (hH : y < H) :
    IsPath (box W H) (hseg y a m) := by
  refine ⟨isWalk_iff_listArcs.2 ⟨?_, ?_, ?_⟩, nodup_hseg y a m⟩
  · intro h; have := congrArg List.length h; rw [length_hseg] at this; simp at this; omega
  · intro v hv
    obtain ⟨h1, h2, h3⟩ := mem_hseg.1 hv
    exact mem_box_verts.2 ⟨by omega, by omega⟩
  · intro e he
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_listArcs_hseg he
    exact mem_box_arcs.2 ⟨⟨by simp; omega, hH⟩, ⟨by simp; omega, hH⟩, Or.inl rfl⟩

theorem isPath_vseg {W H x b m : ℕ} (hm : m ≠ 0) (hH : b + m ≤ H) (hW : x < W) :
    IsPath (box W H) (vseg x b m) := by
  refine ⟨isWalk_iff_listArcs.2 ⟨?_, ?_, ?_⟩, nodup_vseg x b m⟩
  · intro h; have := congrArg List.length h; rw [length_vseg] at this; simp at this; omega
  · intro v hv
    obtain ⟨h1, h2, h3⟩ := mem_vseg.1 hv
    exact mem_box_verts.2 ⟨by omega, by omega⟩
  · intro e he
    obtain ⟨k, hk1, hk2, rfl⟩ := mem_listArcs_vseg he
    exact mem_box_arcs.2 ⟨⟨hW, by simp; omega⟩, ⟨hW, by simp; omega⟩, Or.inr rfl⟩

theorem omegaLength_hseg (y a m : ℕ) : omegaLength (fun _ => (1 : ℝ)) (hseg y a m) = m := by
  rw [omegaLength_one, length_hseg]

theorem omegaLength_vseg (x b m : ℕ) : omegaLength (fun _ => (1 : ℝ)) (vseg x b m) = m := by
  rw [omegaLength_one, length_vseg]

/-- A potential on the box whose increments along the arcs are at most `1`. -/
theorem box_potential {W H : ℕ} {p : ℕ × ℕ → ℝ}
    (hr : ∀ x y, p (x + 1, y) - p (x, y) ≤ 1) (hd : ∀ x y, p (x, y + 1) - p (x, y) ≤ 1) :
    ∀ u w, (u, w) ∈ (box W H).arcs → p w - p u ≤ (fun _ => (1 : ℝ)) w := by
  intro u w h
  rcases box_arc h with rfl | rfl
  · exact hr u.1 u.2
  · exact hd u.1 u.2

/-- A potential on the box whose decrements along the arcs are at most `1`. -/
theorem box_potential' {W H : ℕ} {q : ℕ × ℕ → ℝ}
    (hr : ∀ x y, q (x, y) - q (x + 1, y) ≤ 1) (hd : ∀ x y, q (x, y) - q (x, y + 1) ≤ 1) :
    ∀ u w, (u, w) ∈ (box W H).arcs → q u - q w ≤ (fun _ => (1 : ℝ)) w := by
  intro u w h
  rcases box_arc h with rfl | rfl
  · exact hr u.1 u.2
  · exact hd u.1 u.2

theorem isVertexLength_one {V : Type} (G : Digraph V) : IsVertexLength G (fun _ => (1 : ℝ)) :=
  fun _ _ => one_pos

end Box


/-! ### Families of paths indexed by a key -/

section Key

variable {V : Type} [DecidableEq V]

/-- Paths `P i` (`i ∈ s`) whose vertices `v` all have `key v = i` form a linkage. -/
theorem isLinkage_image_key {G : Digraph V} {ι : Type} [DecidableEq ι] {s : Finset ι}
    {P : ι → List V} (key : V → ι) (hP : ∀ i ∈ s, IsPath G (P i))
    (hkey : ∀ i ∈ s, ∀ v ∈ P i, key v = i) : IsLinkage G (s.image P) := by
  refine ⟨?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
    exact hP i hi
  · intro Q hQ Q' hQ' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    rw [Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset] at hv hv'
    have h1 := hkey i hi v hv
    have h2 := hkey j hj v hv'
    exact hne (by rw [← h1, h2])

theorem card_image_key {ι : Type} [DecidableEq ι] {s : Finset ι} {P : ι → List V} (key : V → ι)
    (hne : ∀ i ∈ s, P i ≠ []) (hkey : ∀ i ∈ s, ∀ v ∈ P i, key v = i) :
    (s.image P).card = s.card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne i hi)
  have h1 := hkey i hi v hv
  have h2 := hkey j hj v (hij ▸ hv)
  rw [← h1, h2]

theorem meetPairs_eq_product {A B : Finset (List V)} (h : ∀ P ∈ A, ∀ Q ∈ B, ∃ v ∈ P, v ∈ Q) :
    meetPairs A B = A ×ˢ B :=
  Finset.filter_true_of_mem (fun pq hpq => h pq.1 (Finset.mem_product.1 hpq).1 pq.2
    (Finset.mem_product.1 hpq).2)

end Key

/-! ### The plain grid

`box h n` with the rows `R_y = hseg y 0 h` (`y < n`) and the columns `C_x = vseg x 0 n` (`x < h`).
For `S` the left column and `T` the bottom row, with `ω = 1`: `φ(x,y) = x + 1`,
`ψ(x,y) = n - 1 - y`; the rows are `φ`-tight and the columns `ψ`-tight; every row meets every
column. The rows are shortest paths from the left to the right column, the columns shortest paths
from the top to the bottom row. -/

section PlainGrid

/-- The constant vertex length `1`. -/
abbrev ω1 : ℕ × ℕ → ℝ := fun _ => 1

/-- The rows of the plain grid. -/
def pgRows (n h : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range n).image (fun y => hseg y 0 h)
/-- The columns of the plain grid. -/
def pgCols (n h : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range h).image (fun x => vseg x 0 n)
/-- The left column. -/
def pgLeft (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).image (fun y => (0, y))
/-- The right column. -/
def pgRight (n h : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).image (fun y => (h - 1, y))
/-- The top row. -/
def pgTop (h : ℕ) : Finset (ℕ × ℕ) := (Finset.range h).image (fun x => (x, 0))
/-- The bottom row. -/
def pgBottom (n h : ℕ) : Finset (ℕ × ℕ) := (Finset.range h).image (fun x => (x, n - 1))

variable {n h : ℕ}

theorem pgLeft_sub (hh : 1 ≤ h) : pgLeft n ⊆ (box h n).verts := by
  intro v hv
  simp only [pgLeft, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  exact mem_box_verts.2 ⟨by simp; omega, hy⟩

theorem pgRight_sub (hh : 1 ≤ h) : pgRight n h ⊆ (box h n).verts := by
  intro v hv
  simp only [pgRight, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  exact mem_box_verts.2 ⟨by simp; omega, hy⟩

theorem pgTop_sub (hn : 1 ≤ n) : pgTop h ⊆ (box h n).verts := by
  intro v hv
  simp only [pgTop, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  exact mem_box_verts.2 ⟨hx, by simp; omega⟩

theorem pgBottom_sub (hn : 1 ≤ n) : pgBottom n h ⊆ (box h n).verts := by
  intro v hv
  simp only [pgBottom, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨x, hx, rfl⟩ := hv
  exact mem_box_verts.2 ⟨hx, by simp; omega⟩

theorem pg_distFrom {v : ℕ × ℕ} (hv : v ∈ (box h n).verts) :
    distFrom (box h n) ω1 (pgLeft n) v = (((v.1 : ℝ) + 1 : ℝ) : WithTop ℝ) := by
  obtain ⟨x, y⟩ := v
  rw [mem_box_verts] at hv
  refine distFrom_eq (p := fun v : ℕ × ℕ => (v.1 : ℝ) + 1) (Q := hseg y 0 (x + 1))
    (box_potential (fun x y => by push_cast; linarith) (fun x y => by simp))
    (fun s hs => ?_) (isPath_hseg (by omega) (by omega) hv.2)
    ⟨(0, y), ?_, startsAt_hseg (by omega)⟩ ?_ ?_
  · simp only [pgLeft, Finset.mem_image] at hs
    obtain ⟨y, _, rfl⟩ := hs
    simp
  · simp only [pgLeft, Finset.mem_image, Finset.mem_range]; exact ⟨y, hv.2, rfl⟩
  · simpa using endsAt_hseg (y := y) (a := 0) (m := x + 1) (by omega)
  · rw [omegaLength_hseg]; push_cast; ring

theorem pg_distTo {v : ℕ × ℕ} (hv : v ∈ (box h n).verts) :
    distTo (box h n) ω1 v (pgBottom n h) = (((n : ℝ) - 1 - v.2 : ℝ) : WithTop ℝ) := by
  obtain ⟨x, y⟩ := v
  rw [mem_box_verts] at hv
  refine distTo_eq (q := fun v : ℕ × ℕ => (n : ℝ) - 1 - v.2) (Q := vseg x y (n - y))
    (box_potential' (fun x y => by simp) (fun x y => by push_cast; linarith))
    (fun t ht => ?_) (isPath_vseg (by omega) (by omega) hv.1)
    (startsAt_vseg (by omega)) ⟨(x, n - 1), ?_, ?_⟩ ?_
  · simp only [pgBottom, Finset.mem_image] at ht
    obtain ⟨x, _, rfl⟩ := ht
    have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    simp [this]
  · simp only [pgBottom, Finset.mem_image, Finset.mem_range]; exact ⟨x, hv.1, rfl⟩
  · have := endsAt_vseg (x := x) (b := y) (m := n - y) (by omega)
    rwa [show y + (n - y) - 1 = n - 1 by omega] at this
  · rw [omegaLength_vseg, Nat.cast_sub (by omega)]; ring

theorem pg_row_tight {y : ℕ} (hy : y < n) : IsPhiTightPath (box h n) ω1 (pgLeft n) (hseg y 0 h) := by
  intro e he
  obtain ⟨k, -, hk, rfl⟩ := mem_listArcs_hseg he
  refine ⟨mem_box_arcs.2 ⟨⟨by simp; omega, hy⟩, ⟨by simp; omega, hy⟩, Or.inl rfl⟩, ?_⟩
  rw [pg_distFrom (v := (k + 1, y)) (mem_box_verts.2 ⟨by simp; omega, hy⟩),
    pg_distFrom (v := (k, y)) (mem_box_verts.2 ⟨by simp; omega, hy⟩), ← WithTop.coe_add]
  congr 1; push_cast; ring

theorem pg_col_tight {x : ℕ} (hx : x < h) : IsPsiTightPath (box h n) ω1 (pgBottom n h) (vseg x 0 n) := by
  intro e he
  obtain ⟨k, -, hk, rfl⟩ := mem_listArcs_vseg he
  refine ⟨mem_box_arcs.2 ⟨⟨hx, by simp; omega⟩, ⟨hx, by simp; omega⟩, Or.inr rfl⟩, ?_⟩
  rw [pg_distTo (v := (x, k)) (mem_box_verts.2 ⟨hx, by simp; omega⟩),
    pg_distTo (v := (x, k + 1)) (mem_box_verts.2 ⟨hx, by simp; omega⟩), ← WithTop.coe_add]
  congr 1; push_cast; ring

theorem pg_rows_linkage (hh : 1 ≤ h) : IsLinkage (box h n) (pgRows n h) :=
  isLinkage_image_key Prod.snd
    (fun y hy => isPath_hseg (by omega) (by omega) (Finset.mem_range.1 hy))
    (fun y _ v hv => (mem_hseg.1 hv).1)

theorem pg_cols_linkage (hn : 1 ≤ n) : IsLinkage (box h n) (pgCols n h) :=
  isLinkage_image_key Prod.fst
    (fun x hx => isPath_vseg (by omega) (by omega) (Finset.mem_range.1 hx))
    (fun x _ v hv => (mem_vseg.1 hv).1)

theorem card_pgRows (hh : 1 ≤ h) : (pgRows n h).card = n := by
  rw [pgRows, card_image_key Prod.snd (fun y _ => ?_) (fun y _ v hv => (mem_hseg.1 hv).1),
    Finset.card_range]
  intro he; have := congrArg List.length he; rw [length_hseg] at this; simp at this; omega

theorem card_pgCols (hn : 1 ≤ n) : (pgCols n h).card = h := by
  rw [pgCols, card_image_key Prod.fst (fun x _ => ?_) (fun x _ v hv => (mem_vseg.1 hv).1),
    Finset.card_range]
  intro he; have := congrArg List.length he; rw [length_vseg] at this; simp at this; omega

theorem pg_rows_tight (hh : 1 ≤ h) :
    ∀ R ∈ pgRows n h, IsPhiTightPath (box h n) ω1 (pgLeft n) R ∧ ∃ s ∈ pgLeft n, StartsAt R s := by
  intro R hR
  simp only [pgRows, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨y, hy, rfl⟩ := hR
  refine ⟨pg_row_tight hy, (0, y), ?_, startsAt_hseg (by omega)⟩
  simp only [pgLeft, Finset.mem_image, Finset.mem_range]; exact ⟨y, hy, rfl⟩

theorem pg_cols_tight (hn : 1 ≤ n) :
    ∀ C ∈ pgCols n h, IsPsiTightPath (box h n) ω1 (pgBottom n h) C ∧
      ∃ t ∈ pgBottom n h, EndsAt C t := by
  intro C hC
  simp only [pgCols, Finset.mem_image, Finset.mem_range] at hC
  obtain ⟨x, hx, rfl⟩ := hC
  refine ⟨pg_col_tight hx, (x, n - 1), ?_, ?_⟩
  · simp only [pgBottom, Finset.mem_image, Finset.mem_range]; exact ⟨x, hx, rfl⟩
  · simpa using endsAt_vseg (x := x) (b := 0) (m := n) (by omega)

theorem pg_meet : ∀ R ∈ pgRows n h, ∀ C ∈ pgCols n h, ∃ v ∈ R, v ∈ C := by
  intro R hR C hC
  simp only [pgRows, pgCols, Finset.mem_image, Finset.mem_range] at hR hC
  obtain ⟨y, hy, rfl⟩ := hR
  obtain ⟨x, hx, rfl⟩ := hC
  exact ⟨(x, y), mem_hseg.2 ⟨rfl, by simp, by simp; omega⟩, mem_vseg.2 ⟨rfl, by simp, by simp; omega⟩⟩

theorem card_pg_meetPairs (hn : 1 ≤ n) (hh : 1 ≤ h) :
    (meetPairs (pgRows n h) (pgCols n h)).card = n * h := by
  rw [meetPairs_eq_product pg_meet, Finset.card_product, card_pgRows hh, card_pgCols hn]

/-- The rows are shortest paths from the left to the right column. -/
theorem pg_row_shortest (hh : 1 ≤ h) :
    ∀ R ∈ pgRows n h, IsShortestST (box h n) ω1 (pgLeft n) (pgRight n h) R := by
  intro R hR
  simp only [pgRows, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨y, hy, rfl⟩ := hR
  refine isShortestST_of_potential (p := fun v : ℕ × ℕ => (v.1 : ℝ) + 1)
    (box_potential (fun x y => by push_cast; linarith) (fun x y => by simp))
    (fun s hs => ?_) (fun t ht => ?_) (isPath_hseg (by omega) (by omega) hy) ⟨⟨(0, y), ?_,
      startsAt_hseg (by omega)⟩, ⟨(h - 1, y), ?_, ?_⟩⟩
  · simp only [pgLeft, Finset.mem_image] at hs
    obtain ⟨y, _, rfl⟩ := hs
    simp
  · simp only [pgRight, Finset.mem_image] at ht
    obtain ⟨y, _, rfl⟩ := ht
    rw [omegaLength_hseg, Nat.cast_sub hh]; simp
  · simp only [pgLeft, Finset.mem_image, Finset.mem_range]; exact ⟨y, hy, rfl⟩
  · simp only [pgRight, Finset.mem_image, Finset.mem_range]; exact ⟨y, hy, rfl⟩
  · simpa using endsAt_hseg (y := y) (a := 0) (m := h) (by omega)

/-- The columns are shortest paths from the top to the bottom row. -/
theorem pg_col_shortest (hn : 1 ≤ n) :
    ∀ C ∈ pgCols n h, IsShortestST (box h n) ω1 (pgTop h) (pgBottom n h) C := by
  intro C hC
  simp only [pgCols, Finset.mem_image, Finset.mem_range] at hC
  obtain ⟨x, hx, rfl⟩ := hC
  refine isShortestST_of_potential (p := fun v : ℕ × ℕ => (v.2 : ℝ) + 1)
    (box_potential (fun x y => by simp) (fun x y => by push_cast; linarith))
    (fun s hs => ?_) (fun t ht => ?_) (isPath_vseg (by omega) (by omega) hx) ⟨⟨(x, 0), ?_,
      startsAt_vseg (by omega)⟩, ⟨(x, n - 1), ?_, ?_⟩⟩
  · simp only [pgTop, Finset.mem_image] at hs
    obtain ⟨x, _, rfl⟩ := hs
    simp
  · simp only [pgBottom, Finset.mem_image] at ht
    obtain ⟨x, _, rfl⟩ := ht
    rw [omegaLength_vseg, Nat.cast_sub hn]; simp
  · simp only [pgTop, Finset.mem_image, Finset.mem_range]; exact ⟨x, hx, rfl⟩
  · simp only [pgBottom, Finset.mem_image, Finset.mem_range]; exact ⟨x, hx, rfl⟩
  · simpa using endsAt_vseg (x := x) (b := 0) (m := n) (by omega)

end PlainGrid


/-! ### The skew grid

`box (n+h) (n+h)` with the rows `R_y = hseg y (n-y) (h+y)` (`y < n`, from `(n-y, y)` to
`(n+h-1, y)`) and the columns `C_j = vseg (n+j) 0 (n+h-j)` (`j < h`, from `(n+j, 0)` to
`(n+j, n+h-1-j)`). `S = {(n-y, y)}` and `T = {(n+j, n+h-1-j)}` lie on two anti-diagonals; with
`ω = 1`, `φ(x,y) = x + y + 1 - n` on the rows and `ψ(x,y) = 2n + h - 1 - x - y` on the columns, so
`Φ = φ + ψ = n + h` at every crossing `(n+j, y)`: all hits lie on one level of `Φ`. -/

section SkewGrid

/-- The rows of the skew grid. -/
def sgRows (n h : ℕ) : Finset (List (ℕ × ℕ)) := (Finset.range n).image (fun y => hseg y (n - y) (h + y))
/-- The columns of the skew grid. -/
def sgCols (n h : ℕ) : Finset (List (ℕ × ℕ)) :=
  (Finset.range h).image (fun j => vseg (n + j) 0 (n + h - j))
/-- The sources of the skew grid (the first vertices of the rows). -/
def sgS (n : ℕ) : Finset (ℕ × ℕ) := (Finset.range n).image (fun y => (n - y, y))
/-- The sinks of the skew grid (the last vertices of the columns). -/
def sgT (n h : ℕ) : Finset (ℕ × ℕ) := (Finset.range h).image (fun j => (n + j, n + h - 1 - j))

variable {n h : ℕ}

theorem sgS_sub (hh : 1 ≤ h) : sgS n ⊆ (box (n + h) (n + h)).verts := by
  intro v hv
  simp only [sgS, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨y, hy, rfl⟩ := hv
  exact mem_box_verts.2 ⟨by simp; omega, by simp; omega⟩

theorem sgT_sub : sgT n h ⊆ (box (n + h) (n + h)).verts := by
  intro v hv
  simp only [sgT, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  exact mem_box_verts.2 ⟨by simp; omega, by simp; omega⟩

theorem sg_distFrom {x y : ℕ} (hy : y < n) (hx1 : n - y ≤ x) (hx2 : x < n + h) :
    distFrom (box (n + h) (n + h)) ω1 (sgS n) (x, y) = (((x : ℝ) + y + 1 - n : ℝ) : WithTop ℝ) := by
  refine distFrom_eq (p := fun v : ℕ × ℕ => (v.1 : ℝ) + v.2 + 1 - n)
    (Q := hseg y (n - y) (x + 1 - (n - y)))
    (box_potential (fun x y => by push_cast; linarith) (fun x y => by push_cast; linarith))
    (fun s hs => ?_) (isPath_hseg (by omega) (by omega) (by omega))
    ⟨(n - y, y), ?_, startsAt_hseg (by omega)⟩ ?_ ?_
  · simp only [sgS, Finset.mem_image, Finset.mem_range] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    simp only [Nat.cast_sub hy.le]; linarith
  · simp only [sgS, Finset.mem_image, Finset.mem_range]; exact ⟨y, hy, rfl⟩
  · have := endsAt_hseg (y := y) (a := n - y) (m := x + 1 - (n - y)) (by omega)
    rwa [show n - y + (x + 1 - (n - y)) - 1 = x by omega] at this
  · rw [omegaLength_hseg, Nat.cast_sub (by omega), Nat.cast_sub hy.le]; push_cast; ring

theorem sg_distTo {j y : ℕ} (hj : j < h) (hy : y < n + h - j) :
    distTo (box (n + h) (n + h)) ω1 (n + j, y) (sgT n h) =
      ((2 * (n : ℝ) + h - 1 - (n + j : ℕ) - y : ℝ) : WithTop ℝ) := by
  refine distTo_eq (q := fun v : ℕ × ℕ => 2 * (n : ℝ) + h - 1 - v.1 - v.2)
    (Q := vseg (n + j) y (n + h - j - y))
    (box_potential' (fun x y => by push_cast; linarith) (fun x y => by push_cast; linarith))
    (fun t ht => ?_) (isPath_vseg (by omega) (by omega) (by omega))
    (startsAt_vseg (by omega)) ⟨(n + j, n + h - 1 - j), ?_, ?_⟩ ?_
  · simp only [sgT, Finset.mem_image, Finset.mem_range] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    have : ((n + h - 1 - j : ℕ) : ℝ) = (n : ℝ) + h - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    simp only [this]; push_cast; linarith
  · simp only [sgT, Finset.mem_image, Finset.mem_range]; exact ⟨j, hj, rfl⟩
  · have := endsAt_vseg (x := n + j) (b := y) (m := n + h - j - y) (by omega)
    rwa [show y + (n + h - j - y) - 1 = n + h - 1 - j by omega] at this
  · rw [omegaLength_vseg]
    have : ((n + h - j - y : ℕ) : ℝ) = (n : ℝ) + h - j - y := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring

theorem sg_row_tight {y : ℕ} (hy : y < n) :
    IsPhiTightPath (box (n + h) (n + h)) ω1 (sgS n) (hseg y (n - y) (h + y)) := by
  intro e he
  obtain ⟨k, hk1, hk, rfl⟩ := mem_listArcs_hseg he
  refine ⟨mem_box_arcs.2 ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩,
    Or.inl rfl⟩, ?_⟩
  simp only
  rw [sg_distFrom hy (by omega) (by omega), sg_distFrom hy (by omega) (by omega), ← WithTop.coe_add]
  congr 1; push_cast; ring

theorem sg_col_tight {j : ℕ} (hj : j < h) :
    IsPsiTightPath (box (n + h) (n + h)) ω1 (sgT n h) (vseg (n + j) 0 (n + h - j)) := by
  intro e he
  obtain ⟨k, -, hk, rfl⟩ := mem_listArcs_vseg he
  refine ⟨mem_box_arcs.2 ⟨⟨by simp; omega, by simp; omega⟩, ⟨by simp; omega, by simp; omega⟩,
    Or.inr rfl⟩, ?_⟩
  simp only
  rw [sg_distTo hj (by omega), sg_distTo hj (by omega), ← WithTop.coe_add]
  congr 1; push_cast; ring

theorem sg_rows_linkage (hh : 1 ≤ h) : IsLinkage (box (n + h) (n + h)) (sgRows n h) :=
  isLinkage_image_key Prod.snd
    (fun y hy => isPath_hseg (by omega) (by have := Finset.mem_range.1 hy; omega)
      (by have := Finset.mem_range.1 hy; omega))
    (fun y _ v hv => (mem_hseg.1 hv).1)

theorem sg_cols_linkage : IsLinkage (box (n + h) (n + h)) (sgCols n h) :=
  isLinkage_image_key (fun v => v.1 - n)
    (fun j hj => isPath_vseg (by have := Finset.mem_range.1 hj; omega) (by omega)
      (by have := Finset.mem_range.1 hj; omega))
    (fun j _ v hv => by rw [(mem_vseg.1 hv).1]; omega)

theorem card_sgRows (hh : 1 ≤ h) : (sgRows n h).card = n := by
  rw [sgRows, card_image_key Prod.snd (fun y _ => ?_) (fun y _ v hv => (mem_hseg.1 hv).1),
    Finset.card_range]
  intro he; have := congrArg List.length he; rw [length_hseg] at this; simp at this; omega

theorem card_sgCols : (sgCols n h).card = h := by
  rw [sgCols, card_image_key (fun v => v.1 - n) (fun j hj => ?_)
    (fun j _ v hv => by rw [(mem_vseg.1 hv).1]; omega), Finset.card_range]
  have := Finset.mem_range.1 hj
  intro he; have := congrArg List.length he; rw [length_vseg] at this; simp at this; omega

theorem sg_rows_tight (hh : 1 ≤ h) :
    ∀ R ∈ sgRows n h, IsPhiTightPath (box (n + h) (n + h)) ω1 (sgS n) R ∧
      ∃ s ∈ sgS n, StartsAt R s := by
  intro R hR
  simp only [sgRows, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨y, hy, rfl⟩ := hR
  refine ⟨sg_row_tight hy, (n - y, y), ?_, startsAt_hseg (by omega)⟩
  simp only [sgS, Finset.mem_image, Finset.mem_range]; exact ⟨y, hy, rfl⟩

theorem sg_cols_tight :
    ∀ C ∈ sgCols n h, IsPsiTightPath (box (n + h) (n + h)) ω1 (sgT n h) C ∧
      ∃ t ∈ sgT n h, EndsAt C t := by
  intro C hC
  simp only [sgCols, Finset.mem_image, Finset.mem_range] at hC
  obtain ⟨j, hj, rfl⟩ := hC
  refine ⟨sg_col_tight hj, (n + j, n + h - 1 - j), ?_, ?_⟩
  · simp only [sgT, Finset.mem_image, Finset.mem_range]; exact ⟨j, hj, rfl⟩
  · have := endsAt_vseg (x := n + j) (b := 0) (m := n + h - j) (by omega)
    rwa [show 0 + (n + h - j) - 1 = n + h - 1 - j by omega] at this

/-- `Φ = n + h` at every crossing `(n+j, y)`. -/
theorem sg_distSum {j y : ℕ} (hy : y < n) (hj : j < h) :
    distSum (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) (n + j, y) = (((n : ℝ) + h : ℝ) : WithTop ℝ) := by
  unfold distSum
  rw [sg_distFrom hy (by omega) (by omega), sg_distTo hj (by omega), ← WithTop.coe_add]
  congr 1; push_cast; ring

/-- Every row meets every column at a crossing, where `Φ = n + h`. -/
theorem sg_meet :
    ∀ R ∈ sgRows n h, ∀ C ∈ sgCols n h, ∃ v ∈ R, v ∈ C ∧
      distSum (box (n + h) (n + h)) ω1 (sgS n) (sgT n h) v = (((n : ℝ) + h : ℝ) : WithTop ℝ) := by
  intro R hR C hC
  simp only [sgRows, sgCols, Finset.mem_image, Finset.mem_range] at hR hC
  obtain ⟨y, hy, rfl⟩ := hR
  obtain ⟨j, hj, rfl⟩ := hC
  exact ⟨(n + j, y), mem_hseg.2 ⟨rfl, by simp; omega, by simp; omega⟩,
    mem_vseg.2 ⟨rfl, by simp, by simp; omega⟩, sg_distSum hy hj⟩

end SkewGrid


/-! ### Level segments and hits -/

section Levels

variable {V : Type} [DecidableEq V]

theorem mem_levelSeg {Φ : V → WithTop ℝ} {c : ℝ} {R : List V} {v : V} :
    v ∈ levelSeg Φ c R ↔ v ∈ R ∧ Φ v = ((c : ℝ) : WithTop ℝ) := by
  classical
  unfold levelSeg
  simp [List.mem_filter]

theorem levelFamily_image {ι : Type} [DecidableEq ι] {s : Finset ι} {P : ι → List V}
    {Φ : V → WithTop ℝ} {c : ℝ} (hne : ∀ i ∈ s, levelSeg Φ c (P i) ≠ []) :
    levelFamily Φ c (s.image P) = s.image (fun i => levelSeg Φ c (P i)) := by
  unfold levelFamily
  rw [Finset.image_image]
  apply Finset.filter_true_of_mem
  intro Q hQ
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hQ
  exact hne i hi

/-- The level family of a keyed family whose level segments are all non-empty has the same size. -/
theorem card_levelFamily_image {ι : Type} [DecidableEq ι] {s : Finset ι} {P : ι → List V}
    {Φ : V → WithTop ℝ} {c : ℝ} (key : V → ι) (hne : ∀ i ∈ s, levelSeg Φ c (P i) ≠ [])
    (hkey : ∀ i ∈ s, ∀ v ∈ P i, key v = i) :
    (levelFamily Φ c (s.image P)).card = s.card := by
  rw [levelFamily_image hne]
  exact card_image_key key hne (fun i hi v hv => hkey i hi v (mem_levelSeg.1 hv).1)

/-- If every pair of `A × B` has a common vertex where `Φ` takes the value `Φ(v₀)`, then every pair
has a hit of the rank time of `v₀`. -/
theorem hitPairs_rankTime_eq_product {A B : Finset (List V)} {Φ : V → WithTop ℝ} {X : Finset V}
    {v₀ : V} (h : ∀ P ∈ A, ∀ Q ∈ B, ∃ v ∈ P, v ∈ Q ∧ Φ v = Φ v₀) :
    hitPairs A B (rankTime Φ X) {rankTime Φ X v₀} = A ×ˢ B := by
  unfold hitPairs
  ext pq
  simp only [Finset.mem_filter]
  refine ⟨fun hpq => hpq.1, fun hpq => ⟨hpq, ?_⟩⟩
  obtain ⟨v, hv1, hv2, hv3⟩ := h pq.1 (Finset.mem_product.1 hpq).1 pq.2 (Finset.mem_product.1 hpq).2
  refine ⟨v, hv1, hv2, ?_⟩
  rw [Set.mem_singleton_iff]
  unfold rankTime
  rw [hv3]

end Levels

/-! ### A path of well-linked sets of width `1` and length `1` -/

section WL

variable {V : Type} [DecidableEq V]

/-- The path of well-linked sets with clusters `S₁ = (a₁ → b₁)` and `S₂ = (a₂ → b₂)`, interfaces
`A(S₁) = {a₁}`, `B(S₁) = {b₁}`, `A(S₂) = {a₂}`, `B(S₂) = {b₂}`, and the linkage `𝓟₁ = {b₁ a₂}`
(clusters numbered `1, 2`). -/
def wl4 (a1 b1 a2 b2 : V) : WLData V where
  S i := if i = 1 then listGraph [a1, b1] else listGraph [a2, b2]
  A i := if i = 1 then {a1} else {a2}
  B i := if i = 1 then {b1} else {b2}
  P _ := {[b1, a2]}

theorem isPath_listGraph_pair {a b : V} (hab : a ≠ b) : IsPath (listGraph [a, b]) [a, b] :=
  isPath_pair.2 (mem_listGraph_arcs.2 ⟨by simp, hab⟩)

theorem wellLinkedTo_pair {a b : V} (hab : a ≠ b) : WellLinkedTo (listGraph [a, b]) {a} {b} := by
  intro X' hX' Y' hY' hc
  rcases Finset.subset_singleton_iff.1 hX' with rfl | rfl <;>
    rcases Finset.subset_singleton_iff.1 hY' with rfl | rfl
  · exact ⟨∅, isXYLinkage_empty, rfl⟩
  · simp at hc
  · simp at hc
  · refine ⟨{[a, b]}, ⟨isLinkage_singleton (isPath_listGraph_pair hab), ?_⟩, by simp⟩
    intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact ⟨⟨a, by simp, by simp⟩, ⟨b, by simp, by simp [EndsAt]⟩⟩

theorem wl4_isWLPath {D : Digraph V} {a1 b1 a2 b2 : V} (h1 : a1 ≠ b1) (h2 : a1 ≠ a2) (h3 : a1 ≠ b2)
    (h4 : b1 ≠ a2) (h5 : b1 ≠ b2) (h6 : a2 ≠ b2) (e1 : (a1, b1) ∈ D.arcs) (e2 : (b1, a2) ∈ D.arcs)
    (e3 : (a2, b2) ∈ D.arcs) : IsWLPath D (wl4 a1 b1 a2 b2) 1 1 2 := by
  refine ⟨le_rfl, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact Paper.Checks.LibCopy.IsWalk.listGraph_isSubgraph (isWalk_pair.2 e1)
    · exact Paper.Checks.LibCopy.IsWalk.listGraph_isSubgraph (isWalk_pair.2 e3)
  · intro i j hi1 hi2 hj1 hj2 hij
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;>
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    all_goals first
      | exact absurd rfl hij
      | simp [wl4, VDisjoint, Finset.disjoint_left]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro h <;> subst h <;> simp_all
  · intro i hi1 hi2
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · simp only [wl4, ↓reduceIte]
      exact ⟨by simp, by simp, by simpa using h1, by simp, by simp, wellLinkedTo_pair h1⟩
    · simp only [wl4, show (2 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
      exact ⟨by simp, by simp, by simpa using h6, by simp, by simp, wellLinkedTo_pair h6⟩
  · intro i j hi1 hi2 hj1 hj2 hij
    omega
  · intro i hi1 hi2
    obtain rfl : i = 1 := by omega
    simp only [wl4, show (1 + 1 : ℕ) ≠ 1 by norm_num, ↓reduceIte]
    refine ⟨⟨isLinkage_singleton (isPath_pair.2 e2), ?_⟩, by simp, ?_⟩
    · intro Q hQ
      rw [Finset.mem_singleton] at hQ
      subst hQ
      exact ⟨⟨b1, by simp, by simp⟩, ⟨a2, by simp, by simp [EndsAt]⟩⟩
    · intro Q hQ
      rw [Finset.mem_singleton] at hQ
      subst hQ
      refine ⟨by simp [InternallyDisjoint, innerVerts], by simp [InternallyDisjoint, innerVerts], ?_⟩
      intro k hk1 hk2 hk3 hk4
      omega

theorem wl4_part_verts {a1 b1 a2 b2 v : V} :
    v ∈ ((wl4 a1 b1 a2 b2).part 1 2).verts ↔ v = a1 ∨ v = b1 ∨ v = a2 ∨ v = b2 := by
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hO : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  simp only [WLData.part, Digraph.union, Digraph.biUnion, linkGraph, hI, hO, wl4]
  simp
  tauto

end WL

/-! ### The digraph with a single vertex -/

section Single

theorem box11_verts {v : ℕ × ℕ} : v ∈ (box 1 1).verts ↔ v = (0, 0) := by
  rw [mem_box_verts]
  obtain ⟨x, y⟩ := v
  simp only [Nat.lt_one_iff, Prod.mk.injEq]

theorem box11_path {Q : List (ℕ × ℕ)} : IsPath (box 1 1) Q ↔ Q = [(0, 0)] := by
  constructor
  · intro hQ
    obtain ⟨a, rest, rfl⟩ := List.exists_cons_of_ne_nil (IsPath.ne_nil hQ)
    have ha := box11_verts.1 (IsPath.mem_verts hQ (List.mem_cons_self))
    subst ha
    cases rest with
    | nil => rfl
    | cons b rest =>
      have hb := box11_verts.1 (IsPath.mem_verts (v := b) hQ (by simp))
      subst hb
      exact absurd (IsPath.nodup hQ) (by simp)
  · rintro rfl
    exact Paper.Checks.LibCopy.isPath_singleton (box11_verts.2 rfl)

theorem box11_stPaths :
    stPaths (box 1 1) {(0, 0)} {(0, 0)} = {[(0, 0)]} := by
  ext Q
  simp only [stPaths, Finset.mem_filter, mem_pathsOf, box11_path, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, ⟨(0, 0), by simp, by simp⟩, ⟨(0, 0), by simp, by simp [EndsAt]⟩⟩

end Single

/-! ### The parameters at `w₀ = 1`, `L = 3`, `θ = 1` -/

section Params

/-- `n_A` at `(w₀, L, θ) = (1, 3, 1)`, where `a = 6144`. -/
def NA : ℕ := 2 ^ 117 * 3 ^ 22 * 6144 ^ 14

/-- `h_A` at `(w₀, L, θ) = (1, 3, 1)`. -/
def HA : ℕ := 2 ^ 151 * 3 ^ 28 * 6144 ^ 18

theorem isDensDelta_one : IsDensDelta 1 := ⟨one_pos, 1, by norm_num⟩

theorem densA_131 : densA 1 3 1 = 6144 := by
  unfold densA; norm_num

theorem densNu_131 : densNu 1 3 1 = 1 / (2 ^ 9 * 9 * 6144 ^ 2) := by
  unfold densNu densEps densK; rw [densA_131]; norm_num

theorem gdlNA_131 : gdlNA 1 3 1 = (NA : ℝ) := by
  unfold gdlNA NA; rw [densA_131]; norm_num

theorem gdlHA_131 : gdlHA 1 3 1 = (HA : ℝ) := by
  unfold gdlHA HA; rw [densA_131]; norm_num

theorem densNu_131_pos : 0 < densNu 1 3 1 := by rw [densNu_131]; norm_num

theorem densNu_131_lt_one : densNu 1 3 1 < 1 := by rw [densNu_131]; norm_num

theorem one_le_densNu_131_mul_HA : 1 ≤ densNu 1 3 1 * (HA : ℝ) := by
  rw [densNu_131]; unfold HA; norm_num

theorem NA_pos : 0 < NA := by unfold NA; positivity

theorem HA_pos : 0 < HA := by unfold HA; positivity

end Params

end Paper.Checks.GeoAux
