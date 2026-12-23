import Paper.Statements.Time
import Paper.Cited.KawarabayashiK15Lem215
import Paper.Lib.Paths
import Paper.Lib.Linkages
import Paper.Checks.LibCopy

/-!
# Checks for Section 4 (`sec:time`): non-vacuity of the hypotheses, and evaluations

For every claim of `Paper.Statements.Time` and for `Paper.Cited.KawarabayashiK15_lem_2_15` whose
statement has hypotheses, a theorem `X_hyps` (dots of the name replaced by `_`) shows that all its
hypotheses can be satisfied at once by an explicit instance on `V = ℕ`, so that the claim does not
hold vacuously. Where a conclusion is itself an implication or a universal statement over a finite
set (for instance "for every path `Q` of `G` with `V(Q) ∩ X(Ω) = ∅`"), the inner hypotheses are
witnessed as well. After the witnesses, `example`s apply each claim to its witness, so that Lean checks
that the hypotheses written in `X_hyps` are exactly those of the claim.

The claims about the explicit figures (`fig_minimal.setup`, `fig_minimal.detour`,
`fig_minimal.not_minimal`, `fig_minimal.new_path_minimal`, `fig_residual.residual_arcs`,
`fig_residual.backward_rows`, `fig_separator_cut.minimal`, `fig_separator_cut.separator`,
`fig_separator_cut.Z`, `fig_separator_cut.leaving`, `fig_separator_cut.cut`,
`fig_residual_cycle.no_uv_path`, `fig_residual_cycle.residual_cycle`,
`fig_residual_cycle.other_row`, `fig_residual_cycle.rerouted_linkage`,
`fig_residual_cycle.not_minimal`) and the existential claim
`sec_time_minimal.rerouting_may_change` have no hypotheses; for `fig_separator_cut.Z` the inner
hypothesis (a vertex `x_R` on every row) is witnessed by `fig_separator_cut_Z_inner_hyps`.

The basic instance (`TimeAux`): the linkage `𝓡 = {(0,1)}` (one row with one arc), the subgraph `G`
with the single arc `(1,2)` leaving the end of the row, and `D = D(𝓡 ∪ G)`. Its residual digraph `𝓝`
has the arcs `(0^+,0^-)`, `(1^+,1^-)` (N1), `(1^-,0^+)` (N2), `(2^-,2^+)` (N3) and `(1^+,2^-)` (N4);
`𝓡` is `G`-minimal (in `Γ - (0,1)` the start `0` has no outgoing arc); the sets
`Ω₁ = {1^+,2^-,2^+}` (closed, not a cut), `Ω₂ = {0^-,0^+,1^-}` (a cut with `Bef = {0}`, `X = {1}`)
and `Ω₃ = {2^-,2^+}` (a cut with `Bef = {2}`, `X = ∅`) serve for `def:cuts` and `lem:order-at-cut`.
The non-minimal instance of `lem:reroute-exists` is that of `fig:minimal`; the instance of
`fig:simple-row` is its row in the linkage `{R}` with `G` empty.

The last section evaluates the definitions of the section on small inputs: the residual digraph, the
auxiliary sequence, cuts, closed sets, simple rows, the chain of cuts of `lem:chain-of-cuts`, the flow
interpretation (also for an arc of a row that is an arc of `G`), and an example for the previous
wording of line 4480 ("`lem:chain-of-cuts` arranges the separators of all arcs of `𝓡` outside `G` in one
nested chain of cuts"; the revised sentence is the conclusion of the lemma): for `𝓡 = {(0,1), (2,3)}`
and `G` empty, the cut `{0^-, 0^+}` separates `0^+` from `1^-` but its set `X` is empty, so the chain
of the order `0^-, 0^+, 1^-, …` does not hold the separators (`lem_chain_of_cuts_literal_chain_fails`,
a refutation of reading (2) of that wording), while the order `2^-, 0^-, 0^+, 2^+, …` gives a chain that
does (`lem_chain_of_cuts_literal_chain_exists`, an instance of reading (3)); the readings are listed
before these two theorems.
-/

namespace Paper.Checks

open Paper.Defs Paper.Lib

namespace TimeAux

/-! ### Generic lemmas -/

section Generic

variable {V : Type} [DecidableEq V]

omit [DecidableEq V] in
/-- A walk that starts at a vertex without outgoing arcs is trivial. -/
theorem walk_eq_singleton_of_no_out {D : Digraph V} {Q : List V} {x : V}
    (hQ : IsWalk D Q) (hx : StartsAt Q x) (hout : ∀ a ∈ D.arcs, a.1 ≠ x) : Q = [x] := by
  rcases Q with _ | ⟨a, _ | ⟨b, Q⟩⟩
  · exact absurd hx (not_startsAt_nil x)
  · rw [startsAt_cons] at hx; rw [hx]
  · rw [startsAt_cons] at hx
    subst hx
    exact absurd rfl (hout _ (isWalk_cons_cons.1 hQ).1)

omit [DecidableEq V] in
/-- If no vertex of `X` has an outgoing arc and `X ∩ Y = ∅`, there is no `X`-`Y`-walk. -/
theorem not_isXYPath_of_no_out {D : Digraph V} {X Y : Finset V} (hout : ∀ a ∈ D.arcs, a.1 ∉ X)
    (hXY : Disjoint X Y) {Q : List V} (hQ : IsWalk D Q) : ¬ IsXYPath X Y Q := by
  rintro ⟨⟨x, hxX, hx⟩, y, hyY, hy⟩
  have hQx := walk_eq_singleton_of_no_out hQ hx (fun a ha h => hout a ha (h ▸ hxX))
  subst hQx
  rw [endsAt_singleton] at hy
  subst hy
  exact Finset.disjoint_left.1 hXY hxX hyY

/-- An `X`-`Y`-linkage of order `|X|` uses every vertex of `X` as a start; so it does not exist if
some `x ∈ X ∖ Y` has no outgoing arc. -/
theorem not_full_linkage_of_no_out {D : Digraph V} {X Y : Finset V} {L : Finset (List V)}
    (hL : IsXYLinkage D X Y L) (hc : L.card = X.card) {x : V} (hx : x ∈ X) (hxY : x ∉ Y)
    (hout : ∀ a ∈ D.arcs, a.1 ≠ x) : False := by
  have hxs : x ∈ starts L := by rw [Paper.Checks.LibCopy.IsXYLinkage.starts_eq hL hc]; exact hx
  obtain ⟨Q, hQ, hQx⟩ := mem_starts.1 hxs
  have hQ1 := walk_eq_singleton_of_no_out (hL.1.1 Q hQ).1 hQx hout
  obtain ⟨-, y, hyY, hy⟩ := hL.2 Q hQ
  rw [hQ1, endsAt_singleton] at hy
  exact hxY (hy ▸ hyY)

omit [DecidableEq V] in
/-- Along a chain of arcs on which a potential `f` strictly decreases, `f` is smaller at every later
vertex. -/
theorem chain_lt {D : Digraph V} (f : V → ℕ) (hf : ∀ a ∈ D.arcs, f a.2 < f a.1) :
    ∀ (l : List V) (u : V), (u :: l).IsChain (fun a b => (a, b) ∈ D.arcs) → ∀ w ∈ l, f w < f u := by
  intro l
  induction l with
  | nil => intro _ _ w hw; simp at hw
  | cons b l ih =>
    intro u h w hw
    rw [List.isChain_cons_cons] at h
    have hub : f b < f u := hf _ h.1
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hub
    · exact (ih b h.2 w hw).trans hub

omit [DecidableEq V] in
/-- Reachability decreases a potential that strictly decreases along every arc. -/
theorem reachable_pot {D : Digraph V} (f : V → ℕ) (hf : ∀ a ∈ D.arcs, f a.2 < f a.1) {u v : V}
    (h : Reachable D u v) : u = v ∨ f v < f u := by
  obtain ⟨Q, hQ, hu, hv⟩ := h
  rcases Q with _ | ⟨a, l⟩
  · exact absurd hu (not_startsAt_nil u)
  · rw [startsAt_cons] at hu
    subst hu
    by_cases hl : l = []
    · subst hl; rw [endsAt_singleton] at hv; exact Or.inl hv
    · exact Or.inr (chain_lt f hf l a hQ.1.2.2 v (EndsAt.mem ((endsAt_cons_of_ne_nil hl).1 hv)))

omit [DecidableEq V] in
/-- With a strictly decreasing potential, two mutually reachable vertices are equal. -/
theorem eq_of_reachable_of_reachable {D : Digraph V} (f : V → ℕ)
    (hf : ∀ a ∈ D.arcs, f a.2 < f a.1) {u v : V} (h₁ : Reachable D u v) (h₂ : Reachable D v u) :
    u = v := by
  rcases reachable_pot f hf h₁ with h | h₁'
  · exact h
  rcases reachable_pot f hf h₂ with h | h₂'
  · exact h.symm
  · exact absurd (h₁'.trans h₂') (lt_irrefl _)

/-- A potential of `D` is a potential of every induced subgraph. -/
theorem pot_induce {D : Digraph V} (f : V → ℕ) (hf : ∀ a ∈ D.arcs, f a.2 < f a.1) (X : Finset V) :
    ∀ a ∈ (D.induce X).arcs, f a.2 < f a.1 :=
  fun a ha => hf a (Finset.mem_filter.1 ha).1

/-- With a strictly decreasing potential, every vertex forms a strong component. -/
theorem isStrongComponent_singleton {D : Digraph V} (f : V → ℕ)
    (hf : ∀ a ∈ D.arcs, f a.2 < f a.1) {v : V} (hv : v ∈ D.verts) : IsStrongComponent D {v} := by
  have hvv : v ∈ (D.induce {v}).verts := Finset.mem_inter.2 ⟨hv, Finset.mem_singleton_self v⟩
  refine ⟨Finset.singleton_subset_iff.2 hv, ⟨⟨v, hvv⟩, ?_⟩, ?_⟩
  · intro a ha b hb
    have ha' := Finset.mem_singleton.1 (Finset.mem_inter.1 ha).2
    have hb' := Finset.mem_singleton.1 (Finset.mem_inter.1 hb).2
    subst ha' hb'
    exact Paper.Checks.LibCopy.Reachable.refl hvv
  · intro Y hY hYD hsc
    obtain ⟨w, hwY, hwv⟩ : ∃ w ∈ Y, w ≠ v := by
      by_contra hcon
      exact hY.2 (fun x hx => Finset.mem_singleton.2
        (Classical.byContradiction fun hxv => hcon ⟨x, hx, hxv⟩))
    have hvY : v ∈ Y := hY.1 (Finset.mem_singleton_self v)
    have hv' : v ∈ (D.induce Y).verts := Finset.mem_inter.2 ⟨hv, hvY⟩
    have hw' : w ∈ (D.induce Y).verts := Finset.mem_inter.2 ⟨hYD hwY, hwY⟩
    exact hwv (eq_of_reachable_of_reachable f (pot_induce f hf Y) (hsc.2 w hw' v hv')
      (hsc.2 v hv' w hw'))

/-- With a strictly decreasing potential, every strong component is a single vertex. -/
theorem eq_singleton_of_isStrongComponent {D : Digraph V} (f : V → ℕ)
    (hf : ∀ a ∈ D.arcs, f a.2 < f a.1) {X : Finset V} (h : IsStrongComponent D X) :
    ∃ v ∈ D.verts, X = {v} := by
  obtain ⟨hXD, ⟨⟨v, hv⟩, hsc⟩, -⟩ := h
  refine ⟨v, (Finset.mem_inter.1 hv).1, ?_⟩
  ext w
  constructor
  · intro hw
    have hw' : w ∈ (D.induce X).verts := Finset.mem_inter.2 ⟨hXD hw, hw⟩
    exact Finset.mem_singleton.2
      (eq_of_reachable_of_reachable f (pot_induce f hf X) (hsc w hw' v hv) (hsc v hv w hw'))
  · intro hw
    rw [Finset.mem_singleton.1 hw]
    exact (Finset.mem_inter.1 hv).2

/-- A criterion for `lem_chain_of_cuts.IsComponentOrder` in a digraph with a strictly decreasing
potential, whose strong components are its single vertices. -/
theorem isComponentOrder_of_pot {D : Digraph V} (f : V → ℕ) (hf : ∀ a ∈ D.arcs, f a.2 < f a.1)
    (M : ℕ) (K : ℕ → Finset V)
    (h₁ : ∀ i ∈ Finset.Icc 1 M, ∃ v ∈ D.verts, K i = {v})
    (h₂ : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 M, K i = K j → i = j)
    (h₃ : ∀ v ∈ D.verts, ∃ i ∈ Finset.Icc 1 M, K i = {v})
    (h₄ : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 M, i ≠ j →
      ∀ a ∈ K i, ∀ b ∈ K j, (a, b) ∈ D.arcs → j < i) :
    lem_chain_of_cuts.IsComponentOrder D M K := by
  refine ⟨fun i hi => ?_, h₂, fun X hX => ?_, h₄⟩
  · obtain ⟨v, hv, hK⟩ := h₁ i hi
    rw [hK]; exact isStrongComponent_singleton f hf hv
  · obtain ⟨v, hv, rfl⟩ := eq_singleton_of_isStrongComponent f hf hX
    exact h₃ v hv

end Generic

/-! ### The basic instance: one row `0, 1` and an arc `(1, 2)` of `G` leaving the row -/

/-- The linkage `𝓡 = {(0, 1)}` (one row with one arc). -/
def Rb : Finset (List ℕ) := {[0, 1]}

/-- The subgraph `G` with the single arc `(1, 2)` (from the end of the row to a vertex off the row). -/
def Gb : Digraph ℕ := digraphOfArcs {(1, 2)}

/-- The ambient digraph `D = D(𝓡 ∪ G)`. -/
def Db : Digraph ℕ := linkUnion Rb Gb

theorem Gb_sub : Gb.IsSubgraph Db := isSubgraph_union_right (linkGraph Rb) Gb

theorem Rb_link : IsLinkage Db Rb := isLinkage_singleton (by unfold IsPath IsWalk; decide)

theorem Rb_arcs : (linkGraph Rb).arcs = {(0, 1)} := by decide

theorem Rb_starts : starts Rb = {0} := by decide

theorem Rb_ends : ends Rb = {1} := by decide

/-- `𝓡` is `G`-minimal: in `D(𝓡 ∪ G) - (0,1)` the start `0` has no outgoing arc. -/
theorem Rb_min : IsMinimalWrt Gb Rb := by
  rintro e he heG ⟨L, hL, hcard⟩
  rw [Rb_arcs, Finset.mem_singleton] at he
  subst he
  exact not_full_linkage_of_no_out hL (by rw [hcard]; decide) (x := 0) (by decide) (by decide)
    (by decide)

/-- The empty set is an `st(𝓡)`-`en(𝓡)`-separator of `Γ - (0,1)`. -/
theorem sep_empty : IsSeparator ((linkUnion Rb Gb).deleteArc (0, 1)) (starts Rb) (ends Rb) ∅ := by
  intro Q hQ
  rw [Rb_starts, Rb_ends]
  exact not_isXYPath_of_no_out (by decide) (by decide) hQ.1

/-- The set `Z` of the proof of `lem:chain-of-cuts` for `e = (0,1)` and `S = ∅` is `{0}`. -/
theorem Z_eq : lem_chain_of_cuts.Z Rb Gb (0, 1) ∅ = {0} := by
  ext p
  simp only [lem_chain_of_cuts.Z, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, s, hs, Q, hQ, hsQ, hpQ⟩
    have hs' : starts Rb \ ∅ = {0} := by decide
    rw [hs', Finset.mem_singleton] at hs
    subst hs
    have hQ0 := walk_eq_singleton_of_no_out hQ.1 hsQ (by decide)
    subst hQ0
    exact ((endsAt_singleton).1 hpQ).symm
  · rintro rfl
    exact ⟨by decide, 0, by decide, Paper.Checks.LibCopy.Reachable.refl (by decide)⟩

/-- The residual digraph of the basic instance: (N1) `(0^+,0^-)`, `(1^+,1^-)`; (N2) `(1^-,0^+)`;
(N3) `(2^-,2^+)`; (N4) `(1^+,2^-)`. -/
theorem N_arcs : (residual Rb Gb).arcs = {(auxPos 0, auxNeg 0), (auxPos 1, auxNeg 1),
    (auxNeg 1, auxPos 0), (auxNeg 2, auxPos 2), (auxPos 1, auxNeg 2)} := by decide

/-- A topological order of `𝓝` read backward (every arc goes to an earlier entry). -/
def order : List (ℕ × Bool) := [auxNeg 0, auxPos 0, auxNeg 1, auxPos 2, auxNeg 2, auxPos 1]

/-- The strong components of `𝓝` (single vertices) `K₁, …, K₆`, numbered so that every arc goes
from a higher index to a lower one. -/
def K (i : ℕ) : Finset (ℕ × Bool) := {order.getD (i - 1) (auxNeg 0)}

theorem pot : ∀ a ∈ (residual Rb Gb).arcs, order.idxOf a.2 < order.idxOf a.1 := by decide

theorem K_order : lem_chain_of_cuts.IsComponentOrder (residual Rb Gb) 6 K :=
  isComponentOrder_of_pot (fun a => order.idxOf a) pot 6 K (by decide) (by decide) (by decide)
    (by decide)

theorem not_reach : ¬ Reachable (residual Rb Gb) (auxPos 0) (auxNeg 1) := by
  intro h
  rcases reachable_pot (fun a => order.idxOf a) pot h with h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- The cut `Ω₂ = {0^-, 0^+, 1^-}`: `Bef = {0}`, `X = {1}`. -/
def Ω₂ : Finset (ℕ × Bool) := {auxNeg 0, auxPos 0, auxNeg 1}

theorem Ω₂_cut : IsCut Rb Gb Ω₂ := by unfold IsCut Leaves; decide

theorem Ω₂_simple : IsSimpleAt [0, 1] Ω₂ := by unfold IsSimpleAt; decide

/-- The closed set `Ω₁ = {1^+, 2^-, 2^+}` (closed, but not a cut: `(1^+, 1^-)` leaves it). -/
def Ω₁ : Finset (ℕ × Bool) := {auxPos 1, auxNeg 2, auxPos 2}

theorem Ω₁_closed : IsClosedSet Rb Gb Ω₁ := by unfold IsClosedSet Leaves; decide

/-- The cut `Ω₃ = {2^-, 2^+}`: `Bef = {2}`, `X = ∅`. -/
def Ω₃ : Finset (ℕ × Bool) := {auxNeg 2, auxPos 2}

theorem Ω₃_cut : IsCut Rb Gb Ω₃ := by unfold IsCut Leaves; decide

theorem Gb_path : IsPath Gb [1, 2] := by unfold IsPath IsWalk; decide

/-- In the basic instance, `x_R` for the row `R_e = (0,1)` (with `e = (0,1)`, `S = ∅`) is `1`, and
the claim of step 1e of the proof of `lem:chain-of-cuts` holds. -/
theorem claim_1e : ∀ Q ∈ Rb, ∀ x, lem_chain_of_cuts.IsXR [0, 1] (0, 1).2 ∅ Q x →
    ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z Rb Gb (0, 1) ∅ ↔ Precedes Q p x) := by
  intro Q hQ x hx p hp
  have hQ' : Q = [0, 1] := Finset.mem_singleton.1 hQ
  subst hQ'
  have hx1 : x = 1 := by
    rcases hx with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd rfl h
    · exact h
  subst hx1
  rw [Z_eq, Finset.mem_singleton]
  rcases List.mem_cons.1 hp with rfl | hp
  · exact iff_of_true rfl ⟨by decide, 0, 1, by decide, rfl, rfl⟩
  · rw [List.mem_singleton.1 hp]
    exact iff_of_false (by decide) (fun h => h.1 rfl)

/-- The linkage of `fig:minimal` is a linkage of `D(𝓡 ∪ G)`. -/
theorem figMin_link :
    IsLinkage (linkUnion {fig_minimal.row} fig_minimal.G) {fig_minimal.row} :=
  isLinkage_singleton (by unfold IsPath IsWalk; decide)

end TimeAux

open TimeAux

/-! ### Non-vacuity of the hypotheses -/

theorem sec_time_intro_summary_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsCut R G Ω ∧
      ∃ Q, IsPath G Q ∧ Q.toFinset ∩ xSet R G Ω = ∅ :=
  ⟨Db, Gb, Rb, Ω₃, Gb_sub, Rb_link, Ω₃_cut, [1, 2], Gb_path, by decide⟩

theorem sec_time_minimal_in_other_words_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link⟩

theorem lem_reroute_exists_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R ∧
      ∃ G₀ : Digraph ℕ, G₀.IsSubgraph G :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, Digraph.empty, empty_isSubgraph Gb⟩

theorem lem_reroute_exists_step_choice_hyps :
    ∃ (D G G₀ : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ G₀.IsSubgraph G ∧ IsLinkage D R :=
  ⟨Db, Gb, Digraph.empty, Rb, Gb_sub, empty_isSubgraph Gb, Rb_link⟩

/-- The instance of `fig:minimal` (`𝓡' = 𝓡`): the row `s,u,v,t` is not `G`-minimal, because of the
detour `s,u,g₁,g₂,v,t` in `D(𝓡 ∪ G) - (u,v)`. -/
theorem lem_reroute_exists_step_G_hyps :
    ∃ (D G : Digraph ℕ) (R R' : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsLinkage (linkUnion R G) R' ∧ SameOrderTerminals R R' ∧
      ¬ IsMinimalWrt G R' := by
  refine ⟨linkUnion {fig_minimal.row} fig_minimal.G, fig_minimal.G, {fig_minimal.row},
    {fig_minimal.row}, isSubgraph_union_right _ _, figMin_link, figMin_link, ⟨rfl, rfl, rfl⟩, ?_⟩
  intro h
  apply h (1, 2) (by decide) (by decide)
  refine ⟨{fig_minimal.newRow}, ⟨isLinkage_singleton (by unfold IsPath IsWalk; decide), ?_⟩, rfl⟩
  intro Q hQ
  rw [Finset.mem_singleton.1 hQ]
  unfold IsXYPath StartsAt EndsAt
  decide

/-- The instance of `fig:minimal` with `G₀ = G`. -/
theorem lem_reroute_exists_step_G0_hyps :
    ∃ (D G G₀ : Digraph ℕ) (R R' : Finset (List ℕ)),
      G.IsSubgraph D ∧ G₀.IsSubgraph G ∧ IsLinkage D R ∧ IsLinkage (linkUnion R G) R' ∧
      SameOrderTerminals R R' ∧ ¬ IsMinimalWrt G₀ R' := by
  obtain ⟨D, G, R, R', h₁, h₂, h₃, h₄, h₅⟩ := lem_reroute_exists_step_G_hyps
  exact ⟨D, G, G, R, R', h₁, isSubgraph_refl G, h₂, h₃, h₄, h₅⟩

theorem sec_time_minimal_rerouting_keeps_hyps :
    ∃ (D G : Digraph ℕ) (R R' : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsRerouting R G R' :=
  ⟨Db, Gb, Rb, Rb, Gb_sub, Rb_link, ⟨Rb_link, ⟨rfl, rfl, rfl⟩, Rb_min⟩⟩

theorem sec_time_cuts_arcs_bipartite_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ ∃ a, a ∈ (residual R G).arcs :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, (auxPos 1, auxNeg 2), by decide⟩

theorem sec_time_cuts_no_loops_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ ∃ a, a ∈ (residual R G).arcs :=
  sec_time_cuts_arcs_bipartite_hyps

theorem sec_time_cuts_seq_distinct_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R ∧ ∃ Q, Q ∈ R :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, [0, 1], by decide⟩

theorem sec_time_cuts_row_flow_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R ∧
      (∃ a, rowFlow R a ≠ 0) ∧ (∃ w, w ∈ (linkUnion R G).verts ×ˢ (Finset.univ : Finset Bool)) :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, ⟨(auxNeg 0, auxPos 0), by decide⟩, ⟨auxPos 2, by decide⟩⟩

theorem sec_time_cuts_flow_residual_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link⟩

theorem def_cuts_closed_iff_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts :=
  ⟨Db, Gb, Rb, Ω₁, Gb_sub, Rb_link, Ω₁_closed.1⟩

theorem sec_time_cuts_cut_closed_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsCut R G Ω :=
  ⟨Db, Gb, Rb, Ω₂, Gb_sub, Rb_link, Ω₂_cut⟩

theorem sec_time_cuts_cut_reach_closed_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsCut R G Ω ∧
      ∃ a ∈ Ω, ∃ b, a ≠ b ∧ Reachable (residual R G) a b :=
  ⟨Db, Gb, Rb, Ω₂, Gb_sub, Rb_link, Ω₂_cut, auxNeg 1, by decide, auxNeg 0, by decide,
    [auxNeg 1, auxPos 0, auxNeg 0], by unfold IsPath IsWalk; decide, rfl, rfl⟩

/-- The row of `fig:simple-row` in the linkage `{R}`, with `G` empty. -/
theorem fig_simple_row_example_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ fig_simple_row.row ∈ R ∧ Ω ⊆ (residual R G).verts ∧
      Ω ∩ (auxSeq fig_simple_row.row).toFinset = {auxNeg 1, auxPos 1, auxNeg 2} :=
  ⟨linkUnion {fig_simple_row.row} Digraph.empty, Digraph.empty, {fig_simple_row.row},
    {auxNeg 1, auxPos 1, auxNeg 2}, isSubgraph_union_right _ _,
    isLinkage_singleton (by unfold IsPath IsWalk; decide), Finset.mem_singleton_self _,
    by decide, by decide⟩

/-- The row of `fig:simple-row` with the segment `v₁^-, v₁^+`, which ends with a positive copy. -/
theorem fig_simple_row_positive_end_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ fig_simple_row.row ∈ R ∧ Ω ⊆ (residual R G).verts ∧
      IsSimpleAt fig_simple_row.row Ω ∧
      ∃ y, ((auxSeq fig_simple_row.row).filter (fun a => a ∈ Ω)).getLast? = some (auxPos y) :=
  ⟨linkUnion {fig_simple_row.row} Digraph.empty, Digraph.empty, {fig_simple_row.row},
    {auxNeg 1, auxPos 1}, isSubgraph_union_right _ _,
    isLinkage_singleton (by unfold IsPath IsWalk; decide), Finset.mem_singleton_self _,
    by decide, by unfold IsSimpleAt; decide, 1, by decide⟩

theorem lem_order_at_cut_i_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts ∧ IsClosedSet R G Ω ∧
      ∃ Q, IsPath G Q ∧ Q.toFinset ∩ xSet R G Ω = ∅ :=
  ⟨Db, Gb, Rb, Ω₁, Gb_sub, Rb_link, Ω₁_closed.1, Ω₁_closed, [1, 2], Gb_path, by decide⟩

theorem lem_order_at_cut_ii_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts ∧
      ∃ Q ∈ R, IsSimpleAt Q Ω ∧ ∃ x ∈ Q, x ∈ xSet R G Ω :=
  ⟨Db, Gb, Rb, Ω₂, Gb_sub, Rb_link, Ω₂_cut.1, [0, 1], by decide, Ω₂_simple, 1, by decide,
    by decide⟩

theorem lem_order_at_cut_iii_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts ∧ IsCut R G Ω :=
  ⟨Db, Gb, Rb, Ω₂, Gb_sub, Rb_link, Ω₂_cut.1, Ω₂_cut⟩

theorem lem_order_at_cut_step_i_arc_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsClosedSet R G Ω ∧
      ∃ Q, IsPath G Q ∧ Q.toFinset ∩ xSet R G Ω = ∅ ∧
        ∃ x y, (x, y) ∈ listArcs Q ∧ x ∈ befSet R G Ω :=
  ⟨Db, Gb, Rb, Ω₁, Gb_sub, Rb_link, Ω₁_closed, [1, 2], Gb_path, by decide, 1, 2, by decide,
    by decide⟩

theorem lem_order_at_cut_step_i_suffix_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsClosedSet R G Ω ∧
      ∃ Q, IsPath G Q ∧ Q.toFinset ∩ xSet R G Ω = ∅ ∧
        ∃ x y, Precedes Q x y ∧ x ∈ befSet R G Ω :=
  ⟨Db, Gb, Rb, Ω₁, Gb_sub, Rb_link, Ω₁_closed, [1, 2], Gb_path, by decide, 1, 2,
    ⟨by decide, 0, 1, by decide, rfl, rfl⟩, by decide⟩

theorem lem_order_at_cut_step_ii_segment_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts ∧ ∃ Q ∈ R, IsSimpleAt Q Ω :=
  ⟨Db, Gb, Rb, Ω₂, Gb_sub, Rb_link, Ω₂_cut.1, [0, 1], by decide, Ω₂_simple⟩

theorem lem_order_at_cut_step_ii_prefix_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts ∧ ∃ Q ∈ R, IsSimpleAt Q Ω :=
  lem_order_at_cut_step_ii_segment_hyps

theorem lem_order_at_cut_step_ii_X_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Ω ⊆ (residual R G).verts ∧
      ∃ Q ∈ R, IsSimpleAt Q Ω ∧ ∃ x ∈ Q, x ∈ xSet R G Ω :=
  lem_order_at_cut_ii_hyps

theorem lem_order_at_cut_step_iii_backpath_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R ∧ ∃ Q, Q ∈ R :=
  sec_time_cuts_seq_distinct_hyps

theorem lem_order_at_cut_step_iii_simple_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsCut R G Ω ∧
      ∃ Q ∈ R, ∃ a b, ComesBefore Q a b ∧ b ∈ Ω :=
  ⟨Db, Gb, Rb, Ω₂, Gb_sub, Rb_link, Ω₂_cut, [0, 1], by decide, auxNeg 0, auxPos 0,
    ⟨0, 1, by decide, rfl, rfl⟩, by decide⟩

theorem lem_order_at_cut_step_iii_X_rows_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsCut R G Ω :=
  sec_time_cuts_cut_closed_hyps

theorem lem_order_at_cut_step_iii_card_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (Ω : Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsCut R G Ω :=
  sec_time_cuts_cut_closed_hyps

/-- `fig:separator-cut`: the inner hypothesis of the claim `fig_separator_cut.Z` (a vertex `x_R` with
`IsXR R₁ v S R x_R`) can be satisfied on every row `R` of the figure. -/
theorem fig_separator_cut_Z_inner_hyps :
    ∀ Q ∈ fig_separator_cut.linkage, ∃ x ∈ Q,
      lem_chain_of_cuts.IsXR fig_separator_cut.R1 3 fig_separator_cut.S Q x := by
  unfold lem_chain_of_cuts.IsXR; decide

theorem lem_chain_of_cuts_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)), G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, Rb_min⟩

theorem lem_chain_of_cuts_step_1_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R ∧
      ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, Rb_min, (0, 1), by decide, by decide⟩

theorem lem_chain_of_cuts_step_1a_no_linkage_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R ∧
      ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs :=
  lem_chain_of_cuts_step_1_hyps

theorem lem_chain_of_cuts_step_1b_separator_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (e : ℕ × ℕ),
      G.IsSubgraph D ∧ IsLinkage D R ∧ e ∈ (linkGraph R).arcs ∧ e ∉ G.arcs ∧
      ¬ ∃ L, IsXYLinkage ((linkUnion R G).deleteArc e) (starts R) (ends R) L ∧ L.card = R.card :=
  ⟨Db, Gb, Rb, (0, 1), Gb_sub, Rb_link, by decide, by decide, Rb_min (0, 1) (by decide) (by decide)⟩

theorem lem_chain_of_cuts_step_1c_one_per_row_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (e : ℕ × ℕ) (Re : List ℕ) (S : Finset ℕ),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Re ∈ R ∧ e ∈ (listGraph Re).arcs ∧ e ∉ G.arcs ∧
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S ∧ S.card + 1 ≤ R.card :=
  ⟨Db, Gb, Rb, (0, 1), [0, 1], ∅, Gb_sub, Rb_link, by decide, by decide, by decide, sep_empty,
    by decide⟩

theorem lem_chain_of_cuts_step_1d_Z_no_end_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (e : ℕ × ℕ) (S : Finset ℕ),
      G.IsSubgraph D ∧ IsLinkage D R ∧ e ∈ (linkGraph R).arcs ∧ e ∉ G.arcs ∧
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S :=
  ⟨Db, Gb, Rb, (0, 1), ∅, Gb_sub, Rb_link, by decide, by decide, sep_empty⟩

theorem lem_chain_of_cuts_step_1e_rows_in_Z_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (e : ℕ × ℕ) (Re : List ℕ) (S : Finset ℕ),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Re ∈ R ∧ e ∈ (listGraph Re).arcs ∧ e ∉ G.arcs ∧
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S ∧
      (∀ Q ∈ R, Q ≠ Re → (Q.toFinset ∩ S).card = 1) ∧ S ⊆ linkVerts R \ Re.toFinset ∧
      Disjoint (lem_chain_of_cuts.Z R G e S) (ends R) ∧
      ∃ Q ∈ R, ∃ x, lem_chain_of_cuts.IsXR Re e.2 S Q x ∧ ∃ p, p ∈ Q :=
  ⟨Db, Gb, Rb, (0, 1), [0, 1], ∅, Gb_sub, Rb_link, by decide, by decide, by decide, sep_empty,
    by decide, by decide, by rw [Z_eq]; decide, [0, 1], by decide, 1, Or.inr ⟨rfl, rfl⟩, 0,
    by decide⟩

theorem lem_chain_of_cuts_step_1f_cut_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (e : ℕ × ℕ) (Re : List ℕ) (S : Finset ℕ),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Re ∈ R ∧ e ∈ (listGraph Re).arcs ∧ e ∉ G.arcs ∧
      IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R) S ∧
      (∀ Q ∈ R, Q ≠ Re → (Q.toFinset ∩ S).card = 1) ∧ S ⊆ linkVerts R \ Re.toFinset ∧
      (∀ Q ∈ R, ∀ x, lem_chain_of_cuts.IsXR Re e.2 S Q x →
        ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z R G e S ↔ Precedes Q p x)) :=
  ⟨Db, Gb, Rb, (0, 1), [0, 1], ∅, Gb_sub, Rb_link, by decide, by decide, by decide, sep_empty,
    by decide, by decide, claim_1e⟩

theorem lem_chain_of_cuts_step_1g_separates_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (e : ℕ × ℕ) (Re : List ℕ) (S : Finset ℕ),
      G.IsSubgraph D ∧ IsLinkage D R ∧ Re ∈ R ∧ e ∈ (listGraph Re).arcs ∧ e ∉ G.arcs ∧
      S ⊆ linkVerts R \ Re.toFinset ∧
      (∀ Q ∈ R, ∀ x, lem_chain_of_cuts.IsXR Re e.2 S Q x →
        ∀ p ∈ Q, (p ∈ lem_chain_of_cuts.Z R G e S ↔ Precedes Q p x)) ∧
      IsCut R G (lem_chain_of_cuts.Omega (lem_chain_of_cuts.Z R G e S) S) :=
  ⟨Db, Gb, Rb, (0, 1), [0, 1], ∅, Gb_sub, Rb_link, by decide, by decide, by decide, by decide,
    claim_1e, by rw [Z_eq]; unfold IsCut Leaves; decide⟩

theorem lem_chain_of_cuts_step_2_topological_chain_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (M : ℕ) (K : ℕ → Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ lem_chain_of_cuts.IsComponentOrder (residual R G) M K :=
  ⟨Db, Gb, Rb, 6, K, Gb_sub, Rb_link, K_order⟩

theorem lem_chain_of_cuts_step_3_index_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (M : ℕ) (K : ℕ → Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ lem_chain_of_cuts.IsComponentOrder (residual R G) M K ∧
      ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs ∧
        ¬ Reachable (residual R G) (auxPos e.1) (auxNeg e.2) :=
  ⟨Db, Gb, Rb, 6, K, Gb_sub, Rb_link, K_order, (0, 1), by decide, by decide, not_reach⟩

theorem sec_time_cuts_no_residual_path_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R ∧
      ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs :=
  lem_chain_of_cuts_step_1_hyps

theorem fig_residual_cycle_G_paths_excluded_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R ∧
      ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs :=
  lem_chain_of_cuts_step_1_hyps

/-- The basic instance, with the linkage `{(0,1)}` from the part `{0}` of the row before `e = (0,1)`
to the part `{1}` after it. -/
theorem sec_time_cuts_kk15_lemma_2_15_hyps :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R ∧
      ∃ Q ∈ R, ∃ e ∈ (listGraph Q).arcs, e ∉ G.arcs ∧
        ∃ L, IsXYLinkage (linkUnion R G) (Q.take (Q.idxOf e.1 + 1)).toFinset
          (Q.drop (Q.idxOf e.2)).toFinset L ∧ L.Nonempty :=
  ⟨Db, Gb, Rb, Gb_sub, Rb_link, Rb_min, [0, 1], by decide, (0, 1), by decide, by decide, {[0, 1]},
    ⟨Rb_link, by intro Q hQ; rw [Finset.mem_singleton.1 hQ]; unfold IsXYPath StartsAt EndsAt; decide⟩,
    Finset.singleton_nonempty _⟩

/-- The cited Lemma 2.15 of [KawarabayashiK15] on the basic instance (`G = D(𝓡 ∪ G_b)`,
`H = G_b`, `𝓛 = {(0,1)}`, `A = {0}`, `B = {1}`, `P = (0,1)`, `e = (0,1)`, `𝓛' = {(0,1)}`). -/
theorem KawarabayashiK15_lem_2_15_hyps :
    ∃ (G H : Digraph ℕ) (L : Finset (List ℕ)) (A B : Finset ℕ),
      H.IsSubgraph G ∧ IsXYLinkage G A B L ∧ 1 ≤ L.card ∧ IsMinimalWrt H L ∧
      ∃ P ∈ L, ∃ e ∈ (listGraph P).arcs, e ∉ H.arcs ∧
        ∃ L', IsXYLinkage (linkUnion L H) (P.take (P.idxOf e.1 + 1)).toFinset
          (P.drop (P.idxOf e.2)).toFinset L' ∧ L'.Nonempty :=
  ⟨Db, Gb, Rb, {0}, {1}, Gb_sub,
    ⟨Rb_link, by intro Q hQ; rw [Finset.mem_singleton.1 hQ]; unfold IsXYPath StartsAt EndsAt; decide⟩,
    by decide, Rb_min, [0, 1], by decide, (0, 1), by decide, by decide, {[0, 1]},
    ⟨Rb_link, by intro Q hQ; rw [Finset.mem_singleton.1 hQ]; unfold IsXYPath StartsAt EndsAt; decide⟩,
    Finset.singleton_nonempty _⟩

/-! ### The witnesses fit the claims

Each `example` applies a claim to the corresponding witness above: Lean checks that the hypotheses
written in `X_hyps` are exactly the hypotheses of the claim `X` (including the inner ones). -/

section Fit

open Paper.Statements

example (h : sec_time.intro_summary) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅⟩ := sec_time_intro_summary_hyps
  have _ := (h ℕ D G R h₁ h₂ Ω h₃).2.2 Q h₄ h₅
  trivial

example (h : sec_time_minimal.in_other_words) : True := by
  obtain ⟨D, G, R, h₁, h₂⟩ := sec_time_minimal_in_other_words_hyps
  have _ := h ℕ D G R h₁ h₂
  trivial

example (h : lem_reroute_exists) : True := by
  obtain ⟨D, G, R, h₁, h₂, G₀, h₃⟩ := lem_reroute_exists_hyps
  have _ := (h ℕ D G R h₁ h₂).2 G₀ h₃
  trivial

example (h : lem_reroute_exists.step_choice) : True := by
  obtain ⟨D, G, G₀, R, h₁, h₂, h₃⟩ := lem_reroute_exists_step_choice_hyps
  have _ := h ℕ D G G₀ R h₁ h₂ h₃
  trivial

example (h : lem_reroute_exists.step_G) : True := by
  obtain ⟨D, G, R, R', h₁, h₂, h₃, h₄, h₅⟩ := lem_reroute_exists_step_G_hyps
  have _ := h ℕ D G R R' h₁ h₂ h₃ h₄ h₅
  trivial

example (h : lem_reroute_exists.step_G0) : True := by
  obtain ⟨D, G, G₀, R, R', h₁, h₂, h₃, h₄, h₅, h₆⟩ := lem_reroute_exists_step_G0_hyps
  have _ := h ℕ D G G₀ R R' h₁ h₂ h₃ h₄ h₅ h₆
  trivial

example (h : sec_time_minimal.rerouting_keeps) : True := by
  obtain ⟨D, G, R, R', h₁, h₂, h₃⟩ := sec_time_minimal_rerouting_keeps_hyps
  have _ := h ℕ D G R R' h₁ h₂ h₃
  trivial

example (h : sec_time_cuts.arcs_bipartite) : True := by
  obtain ⟨D, G, R, h₁, h₂, a, h₃⟩ := sec_time_cuts_arcs_bipartite_hyps
  have _ := h ℕ D G R h₁ h₂ a h₃
  trivial

example (h : sec_time_cuts.no_loops) : True := by
  obtain ⟨D, G, R, h₁, h₂, a, h₃⟩ := sec_time_cuts_no_loops_hyps
  have _ := h ℕ D G R h₁ h₂ a h₃
  trivial

example (h : sec_time_cuts.seq_distinct) : True := by
  obtain ⟨D, G, R, h₁, h₂, Q, h₃⟩ := sec_time_cuts_seq_distinct_hyps
  have _ := h ℕ D G R h₁ h₂ Q h₃
  trivial

example (h : sec_time_cuts.row_flow) : True := by
  obtain ⟨D, G, R, h₁, h₂, ⟨a, h₃⟩, ⟨w, h₄⟩⟩ := sec_time_cuts_row_flow_hyps
  have _ := (h ℕ D G R h₁ h₂).1 a h₃
  have _ := (h ℕ D G R h₁ h₂).2.2 w h₄
  trivial

example (h : sec_time_cuts.flow_residual) : True := by
  obtain ⟨D, G, R, h₁, h₂⟩ := sec_time_cuts_flow_residual_hyps
  have _ := h ℕ D G R h₁ h₂
  trivial

example (h : def_cuts.closed_iff) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃⟩ := def_cuts_closed_iff_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃
  trivial

example (h : sec_time_cuts.cut_closed) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃⟩ := sec_time_cuts_cut_closed_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃
  trivial

example (h : sec_time_cuts.cut_reach_closed) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, a, h₄, b, -, h₅⟩ := sec_time_cuts_cut_reach_closed_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ a h₄ b h₅
  trivial

example (h : fig_simple_row.example) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, h₄, h₅⟩ := fig_simple_row_example_hyps
  have _ := h D G R Ω h₁ h₂ h₃ h₄ h₅
  trivial

example (h : fig_simple_row.positive_end) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, h₄, h₅, h₆⟩ := fig_simple_row_positive_end_hyps
  have _ := h D G R Ω h₁ h₂ h₃ h₄ h₅ h₆
  trivial

example (h : lem_order_at_cut.i) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, h₄, Q, h₅, h₆⟩ := lem_order_at_cut_i_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ h₄ Q h₅ h₆
  trivial

example (h : lem_order_at_cut.ii) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅, x, h₆, h₇⟩ := lem_order_at_cut_ii_hyps
  have _ := (h ℕ D G R Ω h₁ h₂ h₃ Q h₄ h₅).2.2 x h₆ h₇
  trivial

example (h : lem_order_at_cut.iii) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, h₄⟩ := lem_order_at_cut_iii_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ h₄
  trivial

example (h : lem_order_at_cut.step_i_arc) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅, x, y, h₆, h₇⟩ := lem_order_at_cut_step_i_arc_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ Q h₄ h₅ x y h₆ h₇
  trivial

example (h : lem_order_at_cut.step_i_suffix) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅, x, y, h₆, h₇⟩ := lem_order_at_cut_step_i_suffix_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ Q h₄ h₅ x y h₆ h₇
  trivial

example (h : lem_order_at_cut.step_ii_segment) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅⟩ := lem_order_at_cut_step_ii_segment_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ Q h₄ h₅
  trivial

example (h : lem_order_at_cut.step_ii_prefix) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅⟩ := lem_order_at_cut_step_ii_prefix_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ Q h₄ h₅
  trivial

example (h : lem_order_at_cut.step_ii_X) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, h₅, x, h₆, h₇⟩ := lem_order_at_cut_step_ii_X_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃ Q h₄ h₅ x h₆ h₇
  trivial

example (h : lem_order_at_cut.step_iii_backpath) : True := by
  obtain ⟨D, G, R, h₁, h₂, Q, h₃⟩ := lem_order_at_cut_step_iii_backpath_hyps
  have _ := h ℕ D G R h₁ h₂ Q h₃
  trivial

example (h : lem_order_at_cut.step_iii_simple) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃, Q, h₄, a, b, h₅, h₆⟩ := lem_order_at_cut_step_iii_simple_hyps
  have _ := (h ℕ D G R Ω h₁ h₂ h₃ Q h₄).1 a b h₅ h₆
  trivial

example (h : lem_order_at_cut.step_iii_X_rows) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃⟩ := lem_order_at_cut_step_iii_X_rows_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃
  trivial

example (h : lem_order_at_cut.step_iii_card) : True := by
  obtain ⟨D, G, R, Ω, h₁, h₂, h₃⟩ := lem_order_at_cut_step_iii_card_hyps
  have _ := h ℕ D G R Ω h₁ h₂ h₃
  trivial

example (h : fig_separator_cut.Z) : True := by
  obtain ⟨x, hx, hxr⟩ := fig_separator_cut_Z_inner_hyps fig_separator_cut.R2 (by decide)
  have _ := h.2 fig_separator_cut.R2 (by decide) x hxr x hx
  trivial

example (h : lem_chain_of_cuts) : True := by
  obtain ⟨D, G, R, h₁, h₂, h₃⟩ := lem_chain_of_cuts_hyps
  have _ := h ℕ D G R h₁ h₂ h₃
  trivial

example (h : lem_chain_of_cuts.step_1) : True := by
  obtain ⟨D, G, R, h₁, h₂, h₃, e, h₄, h₅⟩ := lem_chain_of_cuts_step_1_hyps
  have _ := h ℕ D G R h₁ h₂ h₃ e h₄ h₅
  trivial

example (h : lem_chain_of_cuts.step_1a_no_linkage) : True := by
  obtain ⟨D, G, R, h₁, h₂, h₃, e, h₄, h₅⟩ := lem_chain_of_cuts_step_1a_no_linkage_hyps
  have _ := h ℕ D G R h₁ h₂ h₃ e h₄ h₅
  trivial

example (h : lem_chain_of_cuts.step_1b_separator) : True := by
  obtain ⟨D, G, R, e, h₁, h₂, h₃, h₄, h₅⟩ := lem_chain_of_cuts_step_1b_separator_hyps
  have _ := h ℕ D G R e h₁ h₂ h₃ h₄ h₅
  trivial

example (h : lem_chain_of_cuts.step_1c_one_per_row) : True := by
  obtain ⟨D, G, R, e, Re, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    lem_chain_of_cuts_step_1c_one_per_row_hyps
  have _ := h ℕ D G R e Re S h₁ h₂ h₃ h₄ h₅ h₆ h₇
  trivial

example (h : lem_chain_of_cuts.step_1d_Z_no_end) : True := by
  obtain ⟨D, G, R, e, S, h₁, h₂, h₃, h₄, h₅⟩ := lem_chain_of_cuts_step_1d_Z_no_end_hyps
  have _ := h ℕ D G R e S h₁ h₂ h₃ h₄ h₅
  trivial

example (h : lem_chain_of_cuts.step_1e_rows_in_Z) : True := by
  obtain ⟨D, G, R, e, Re, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, Q, hQ, x, hx, p, hp⟩ :=
    lem_chain_of_cuts_step_1e_rows_in_Z_hyps
  have _ := h ℕ D G R e Re S h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ Q hQ x hx p hp
  trivial

example (h : lem_chain_of_cuts.step_1f_cut) : True := by
  obtain ⟨D, G, R, e, Re, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ :=
    lem_chain_of_cuts_step_1f_cut_hyps
  have _ := h ℕ D G R e Re S h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  trivial

example (h : lem_chain_of_cuts.step_1g_separates) : True := by
  obtain ⟨D, G, R, e, Re, S, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    lem_chain_of_cuts_step_1g_separates_hyps
  have _ := h ℕ D G R e Re S h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  trivial

example (h : lem_chain_of_cuts.step_2_topological_chain) : True := by
  obtain ⟨D, G, R, M, K, h₁, h₂, h₃⟩ := lem_chain_of_cuts_step_2_topological_chain_hyps
  have _ := h ℕ D G R M K h₁ h₂ h₃
  trivial

example (h : lem_chain_of_cuts.step_3_index) : True := by
  obtain ⟨D, G, R, M, K, h₁, h₂, h₃, e, h₄, h₅, h₆⟩ := lem_chain_of_cuts_step_3_index_hyps
  have _ := h ℕ D G R M K h₁ h₂ h₃ e h₄ h₅ h₆
  trivial

example (h : sec_time_cuts.no_residual_path) : True := by
  obtain ⟨D, G, R, h₁, h₂, h₃, e, h₄, h₅⟩ := sec_time_cuts_no_residual_path_hyps
  have _ := h ℕ D G R h₁ h₂ h₃ e h₄ h₅
  trivial

example (h : fig_residual_cycle.G_paths_excluded) : True := by
  obtain ⟨D, G, R, h₁, h₂, h₃, e, h₄, h₅⟩ := fig_residual_cycle_G_paths_excluded_hyps
  have _ := h ℕ D G R h₁ h₂ h₃ e h₄ h₅
  trivial

example (h : sec_time_cuts.kk15_lemma_2_15) : True := by
  obtain ⟨D, G, R, h₁, h₂, h₃, Q, hQ, e, he, heG, L, hL, -⟩ := sec_time_cuts_kk15_lemma_2_15_hyps
  have _ := h ℕ D G R h₁ h₂ h₃ Q hQ e he heG L hL
  trivial

example (h : Paper.Cited.KawarabayashiK15_lem_2_15) : True := by
  obtain ⟨G, H, L, A, B, h₁, h₂, h₃, h₄, P, hP, e, he, heH, L', hL', -⟩ :=
    KawarabayashiK15_lem_2_15_hyps
  have _ := h ℕ G H L A B h₁ h₂ h₃ h₄ P hP e he heH L' hL'
  trivial

end Fit

/-! ### Evaluations of the definitions on small inputs -/

namespace TimeAux

/-- The auxiliary sequence of the row `(0,1)`. -/
theorem auxSeq_eval : auxSeq [0, 1] = [auxNeg 0, auxPos 0, auxNeg 1, auxPos 1] := rfl

/-- `0^+` comes before `1^-` in `seq((0,1))`. -/
theorem comesBefore_eval : ComesBefore [0, 1] (auxPos 0) (auxNeg 1) := ⟨1, 2, by decide, rfl, rfl⟩

/-- The vertex set of `𝓝` is `V(Γ) × {-,+}`, with `V(Γ) = {0, 1, 2}`. -/
theorem N_verts : (residual Rb Gb).verts =
    {auxNeg 0, auxPos 0, auxNeg 1, auxPos 1, auxNeg 2, auxPos 2} := by decide

/-- The four arc types of the basic instance. -/
theorem N_types : resN1 Rb = {(auxPos 0, auxNeg 0), (auxPos 1, auxNeg 1)} ∧
    resN2 Rb = {(auxNeg 1, auxPos 0)} ∧ resN3 Rb Gb = {(auxNeg 2, auxPos 2)} ∧
    resN4 Gb = {(auxPos 1, auxNeg 2)} := by decide

/-- `Bef` and `X` of the three sets `Ω₁`, `Ω₂`, `Ω₃`. -/
theorem bef_x_eval :
    befSet Rb Gb Ω₁ = {1, 2} ∧ xSet Rb Gb Ω₁ = ∅ ∧
    befSet Rb Gb Ω₂ = {0} ∧ xSet Rb Gb Ω₂ = {1} ∧
    befSet Rb Gb Ω₃ = {2} ∧ xSet Rb Gb Ω₃ = ∅ := by decide

/-- `Ω₁` is closed but not a cut (the arc `(1^+,1^-)` of type (N1) leaves it); `{1^+}` is not
closed (the arc `(1^+,2^-)` of type (N4) leaves it). -/
theorem closed_not_cut : IsClosedSet Rb Gb Ω₁ ∧ ¬ IsCut Rb Gb Ω₁ ∧
    ¬ IsClosedSet Rb Gb {auxPos 1} := by
  unfold IsClosedSet IsCut Leaves; decide

/-- Simple rows: the row `(0,1)` is simple at `Ω₂` (segment `0^-, 0^+, 1^-`), at `∅` and at `V(𝓝)`,
but not at `{0^+}` (the entries in it do not form an initial segment). -/
theorem simple_eval : IsSimpleAt [0, 1] Ω₂ ∧ IsSimpleAt [0, 1] ∅ ∧
    IsSimpleAt [0, 1] (residual Rb Gb).verts ∧ ¬ IsSimpleAt [0, 1] {auxPos 0} := by
  unfold IsSimpleAt; decide

/-- `lem_chain_of_cuts.Omega` for `Z = {0}` and `S = ∅`, and its `X`. -/
theorem omega_eval : lem_chain_of_cuts.Omega {0} (∅ : Finset ℕ) = {auxNeg 0, auxPos 0} ∧
    xSet Rb Gb (lem_chain_of_cuts.Omega {0} ∅) = ∅ := by decide

/-- The chain of cuts of the proof of `lem:chain-of-cuts` for the basic instance: the unions
`Ω_i = K₁ ∪ ⋯ ∪ K_i` of the strong components in the order `K`; it separates `0^+` from `1^-` (the
only arc `(0,1)` of `𝓡` outside `G`) at `i = 2`. -/
theorem chain_eval : IsCutChain Rb Gb 6 (lem_chain_of_cuts.unionUpTo K) ∧
    SeparatesRowArcs Rb Gb 6 (lem_chain_of_cuts.unionUpTo K) ∧
    lem_chain_of_cuts.unionUpTo K 2 = {auxNeg 0, auxPos 0} := by
  unfold IsCutChain IsCut Leaves SeparatesRowArcs; decide

/-- The flow interpretation (lines 4153-4156) on the basic instance: the row flow and the capacities,
and the residual arc set of [BangJensenG02, (3.7)] is the arc set of `𝓝`. -/
theorem flow_eval : rowFlow Rb (auxNeg 0, auxPos 0) = 1 ∧ rowFlow Rb (auxPos 0, auxNeg 1) = 1 ∧
    rowFlow Rb (auxPos 1, auxNeg 2) = 0 ∧ splitCap Gb (auxPos 1, auxNeg 2) = 2 ∧
    splitCap Gb (auxPos 0, auxNeg 1) = 1 ∧ splitCap Gb (auxNeg 2, auxPos 2) = 1 ∧
    residualArcsOf (splitArcs (linkUnion Rb Gb)) (splitCap Gb) (rowFlow Rb) = (residual Rb Gb).arcs :=
  by decide

/-- The flow interpretation when an arc of a row is an arc of `G` (the row `(0,1)` and `G` with the
arc `(0,1)`): `𝓝` has both `(1^-,0^+)` (N2) and `(0^+,1^-)` (N4), and so does the residual network
(capacity two, flow one on `(0^+,1^-)`). -/
theorem flow_eval_shared :
    (residual Rb (digraphOfArcs {(0, 1)})).arcs = {(auxPos 0, auxNeg 0), (auxPos 1, auxNeg 1),
      (auxNeg 1, auxPos 0), (auxPos 0, auxNeg 1)} ∧
    residualArcsOf (splitArcs (linkUnion Rb (digraphOfArcs {(0, 1)})))
      (splitCap (digraphOfArcs {(0, 1)})) (rowFlow Rb) =
      (residual Rb (digraphOfArcs {(0, 1)})).arcs := by decide

/-- The empty linkage is `G`-minimal for every `G` (no arc to check). -/
theorem empty_minimal (G : Digraph ℕ) : IsMinimalWrt G ∅ := by
  intro e he
  simp [linkGraph, Digraph.biUnion] at he

/-- A minimal pair (`def:minimal`, line 4070): the row `(0,1)` and the linkage `{(1,2)}` of `D`;
`{(0,1)}` is `{(1,2)}`-minimal. Also a rerouting against the family `{(1,2)}` (itself). -/
theorem minimalPair_eval : IsMinimalPair Db Rb {[1, 2]} ∧ IsReroutingFamily Rb {[1, 2]} Rb := by
  have hmin : IsLinkMinimal {[1, 2]} Rb := by
    rintro e he heG ⟨L, hL, hcard⟩
    rw [Rb_arcs, Finset.mem_singleton] at he
    subst he
    exact not_full_linkage_of_no_out hL (by rw [hcard]; decide) (x := 0) (by decide) (by decide)
      (by decide)
  refine ⟨⟨Rb_link, isLinkage_singleton (by unfold IsPath IsWalk; decide), hmin⟩,
    isLinkage_singleton (by unfold IsPath IsWalk; decide), ⟨rfl, rfl, rfl⟩, hmin⟩

/-- Two rows `(0,1)`, `(2,3)` and `G` empty (the example for the previous wording of line 4480; see the
section "Line 4480" below). -/
def R₂ : Finset (List ℕ) := {[0, 1], [2, 3]}

/-- The example for the previous wording of line 4480: `𝓡 = {(0,1), (2,3)}` with `G`
empty is `G`-minimal; `Ω = {0^-, 0^+}` is a cut of `𝓝` with `0^+ ∈ Ω`, `1^- ∉ Ω` and `X(Ω) = ∅`, while
`(2,3)` is still an `st(𝓡)`-`en(𝓡)`-path of `Γ - (0,1)`: so `X(Ω)` is not a separator of `Γ - (0,1)`.
(`Ω` is the cut `Ω₂ = K₁ ∪ K₂` of the chain given by the order `0^-, 0^+, 1^-, 1^+, 2^-, 2^+, 3^-, 3^+`
of the strong components, which are single vertices.) -/
theorem literal_separators_eval :
    IsLinkage (linkUnion R₂ Digraph.empty) R₂ ∧ IsMinimalWrt Digraph.empty R₂ ∧
    IsCut R₂ Digraph.empty {auxNeg 0, auxPos 0} ∧ xSet R₂ Digraph.empty {auxNeg 0, auxPos 0} = ∅ ∧
    IsPath ((linkUnion R₂ Digraph.empty).deleteArc (0, 1)) [2, 3] ∧
    IsXYPath (starts R₂) (ends R₂) [2, 3] := by
  have hlink : IsLinkage (linkUnion R₂ Digraph.empty) R₂ := by
    refine ⟨?_, ?_⟩
    · intro Q hQ
      have hQ' : Q = [0, 1] ∨ Q = [2, 3] := by
        simpa [R₂] using hQ
      rcases hQ' with rfl | rfl <;> (unfold IsPath IsWalk; decide)
    · intro Q hQ Q' hQ' hne
      have hQ1 : Q = [0, 1] ∨ Q = [2, 3] := by simpa [R₂] using hQ
      have hQ2 : Q' = [0, 1] ∨ Q' = [2, 3] := by simpa [R₂] using hQ'
      rcases hQ1 with rfl | rfl <;> rcases hQ2 with rfl | rfl <;>
        first | exact absurd rfl hne | decide
  refine ⟨hlink, ?_, by unfold IsCut Leaves; decide, by decide, by unfold IsPath IsWalk; decide,
    by unfold IsXYPath StartsAt EndsAt; decide⟩
  rintro e he heG ⟨L, hL, hcard⟩
  have hc : L.card = (starts R₂).card := by rw [hcard]; decide
  have he' : e = (0, 1) ∨ e = (2, 3) := by
    have : (linkGraph R₂).arcs = {(0, 1), (2, 3)} := by decide
    rw [this] at he; simpa using he
  rcases he' with rfl | rfl
  · exact not_full_linkage_of_no_out hL hc (x := 0) (by decide) (by decide) (by decide)
  · exact not_full_linkage_of_no_out hL hc (x := 2) (by decide) (by decide) (by decide)

/-- The order `0^-, 0^+, 1^-, 1^+, 2^-, 2^+, 3^-, 3^+` of the vertices of `𝓝` for `R₂` and `G` empty. -/
def order₂ : List (ℕ × Bool) :=
  [auxNeg 0, auxPos 0, auxNeg 1, auxPos 1, auxNeg 2, auxPos 2, auxNeg 3, auxPos 3]

/-- The strong components of `𝓝` for `R₂` and `G` empty, in the order `order₂`. -/
def K₂ (i : ℕ) : Finset (ℕ × Bool) := {order₂.getD (i - 1) (auxNeg 0)}

/-- The chain of reading (2) of the previous wording of line 4480: with the order `K₂` of the strong
components, the only cut `Ω_i` of the chain with `0^+ ∈ Ω_i` and `1^- ∉ Ω_i` is `Ω₂ = {0^-, 0^+}`, and
its set `X` is empty. -/
theorem literal_separators_chain :
    lem_chain_of_cuts.IsComponentOrder (residual R₂ Digraph.empty) 8 K₂ ∧
    (∀ i ∈ Finset.Icc 1 8, auxPos 0 ∈ lem_chain_of_cuts.unionUpTo K₂ i →
      auxNeg 1 ∉ lem_chain_of_cuts.unionUpTo K₂ i → i = 2) ∧
    lem_chain_of_cuts.unionUpTo K₂ 2 = {auxNeg 0, auxPos 0} ∧
    xSet R₂ Digraph.empty (lem_chain_of_cuts.unionUpTo K₂ 2) = ∅ := by
  have hpot : ∀ a ∈ (residual R₂ Digraph.empty).arcs, order₂.idxOf a.2 < order₂.idxOf a.1 := by
    decide
  exact ⟨isComponentOrder_of_pot (fun a => order₂.idxOf a) hpot 8 K₂ (by decide) (by decide)
    (by decide) (by decide), by decide, by decide, by decide⟩

/-- The order `2^-, 0^-, 0^+, 2^+, 1^-, 3^-, 1^+, 3^+` of the vertices of `𝓝` for `R₂` and `G` empty
(`c^-, a^-, a^+, c^+, b^-, d^-, b^+, d^+` with `a, b, c, d = 0, 1, 2, 3`). -/
def order₂' : List (ℕ × Bool) :=
  [auxNeg 2, auxNeg 0, auxPos 0, auxPos 2, auxNeg 1, auxNeg 3, auxPos 1, auxPos 3]

/-- The strong components of `𝓝` for `R₂` and `G` empty, in the order `order₂'`. -/
def K₂' (i : ℕ) : Finset (ℕ × Bool) := {order₂'.getD (i - 1) (auxNeg 0)}

end TimeAux

/-! ### Line 4480: the readings of the previous wording

The previous version of the paper said at line 4480: "`lem:chain-of-cuts` arranges the separators of all
arcs of `𝓡` outside `G` in one nested chain of cuts, so that a single clock serves all these arcs." "The
separators" are those of lines 4476-4478 (after [KawarabayashiK15, Lemma 2.15]):
`st(𝓡)`-`en(𝓡)`-separators of `Γ - e` with one vertex on each row other than the row of `e`. That
sentence admits three readings.
(1) The chain separates `u^+` from `v^-` for every arc `(u,v) ∈ E(𝓡) ∖ E(G)`: the conclusion of the
lemma, and what the revised sentence says ("By `lem:chain-of-cuts`, one nested chain of cuts separates
the tail of every arc of `𝓡` outside `G` from its head, so that a single clock serves all these arcs.").
(2) Every chain as in the lemma (in particular every chain that its proof builds from an order of the
strong components, lines 4385-4386) has, for every such arc `e = (u,v)`, a cut `Ω_i` of the chain with
`u^+ ∈ Ω_i`, `v^- ∉ Ω_i` and `X(Ω_i)` an `st(𝓡)`-`en(𝓡)`-separator of `Γ - e`. This reading is false
(`lem_chain_of_cuts_literal_chain_fails`).
(3) Some nested chain of cuts has, for every such arc, a cut with this property. It holds on the example
(`lem_chain_of_cuts_literal_chain_exists`) and on every random instance searched to the end by
`tools/time_chain_literal_4479.py`; the paper does not prove it, and it is not a claim of the paper. -/

/-- Line 4480, reading (2) of the previous wording (see the section comment) is false. For
`𝓡 = {(0,1), (2,3)}` and `G` empty (`𝓡` is `G`-minimal), the order `0^-, 0^+, 1^-, 1^+, 2^-, 2^+, 3^-, 3^+`
of the strong components of `𝓝` is an order as in the proof of `lem:chain-of-cuts` (lines 4385-4386),
and its chain of cuts satisfies the conclusion of the lemma (reading (1)); but for the arc `e = (0,1)`,
no cut `Ω_i` of this chain with `0^+ ∈ Ω_i` and `1^- ∉ Ω_i` has its set `X(Ω_i)` an
`st(𝓡)`-`en(𝓡)`-separator of `Γ - e`. -/
theorem lem_chain_of_cuts_literal_chain_fails :
    ∃ (D G : Digraph ℕ) (R : Finset (List ℕ)) (M : ℕ) (K : ℕ → Finset (ℕ × Bool)),
      G.IsSubgraph D ∧ IsLinkage D R ∧ IsMinimalWrt G R ∧
      lem_chain_of_cuts.IsComponentOrder (residual R G) M K ∧
      IsCutChain R G M (lem_chain_of_cuts.unionUpTo K) ∧
      SeparatesRowArcs R G M (lem_chain_of_cuts.unionUpTo K) ∧
      ∃ e ∈ (linkGraph R).arcs, e ∉ G.arcs ∧ ∀ i ∈ Finset.Icc 1 M,
        auxPos e.1 ∈ lem_chain_of_cuts.unionUpTo K i →
        auxNeg e.2 ∉ lem_chain_of_cuts.unionUpTo K i →
        ¬ IsSeparator ((linkUnion R G).deleteArc e) (starts R) (ends R)
          (xSet R G (lem_chain_of_cuts.unionUpTo K i)) := by
  obtain ⟨hlink, hmin, -, -, -, hxy⟩ := literal_separators_eval
  obtain ⟨hord, honly, -, hx2⟩ := literal_separators_chain
  refine ⟨linkUnion R₂ Digraph.empty, Digraph.empty, R₂, 8, K₂, isSubgraph_union_right _ _, hlink,
    hmin, hord, by unfold IsCutChain IsCut Leaves; decide, by unfold SeparatesRowArcs; decide,
    (0, 1), by decide, by decide, fun i hi hu hv hsep => ?_⟩
  obtain rfl := honly i hi hu hv
  rw [hx2] at hsep
  exact hsep [2, 3] (by unfold IsPath IsWalk; decide) hxy

/-- Line 4480, reading (3) of the previous wording (see the section comment) on the same example: the
order `2^-, 0^-, 0^+, 2^+, 1^-, 3^-, 1^+, 3^+` of the strong components gives a chain of cuts in which
the arc `(0,1)` is served by `Ω₃ = {2^-, 0^-, 0^+}` with `X(Ω₃) = {2}`, and the arc `(2,3)` by
`Ω₅ = {2^-, 0^-, 0^+, 2^+, 1^-}` with `X(Ω₅) = {1}`; each of these sets is an
`st(𝓡)`-`en(𝓡)`-separator of `Γ - e` for its arc `e`. -/
theorem lem_chain_of_cuts_literal_chain_exists :
    lem_chain_of_cuts.IsComponentOrder (residual R₂ Digraph.empty) 8 K₂' ∧
    IsCutChain R₂ Digraph.empty 8 (lem_chain_of_cuts.unionUpTo K₂') ∧
    ∀ e ∈ (linkGraph R₂).arcs, e ∉ (Digraph.empty : Digraph ℕ).arcs →
      ∃ i ∈ Finset.Icc 1 8, auxPos e.1 ∈ lem_chain_of_cuts.unionUpTo K₂' i ∧
        auxNeg e.2 ∉ lem_chain_of_cuts.unionUpTo K₂' i ∧
        IsSeparator ((linkUnion R₂ Digraph.empty).deleteArc e) (starts R₂) (ends R₂)
          (xSet R₂ Digraph.empty (lem_chain_of_cuts.unionUpTo K₂' i)) := by
  have hpot : ∀ a ∈ (residual R₂ Digraph.empty).arcs, order₂'.idxOf a.2 < order₂'.idxOf a.1 := by
    decide
  refine ⟨isComponentOrder_of_pot (fun a => order₂'.idxOf a) hpot 8 K₂' (by decide) (by decide)
    (by decide) (by decide), by unfold IsCutChain IsCut Leaves; decide, fun e he _ => ?_⟩
  have he' : e = (0, 1) ∨ e = (2, 3) := by
    have : (linkGraph R₂).arcs = {(0, 1), (2, 3)} := by decide
    rw [this] at he; simpa using he
  rcases he' with rfl | rfl
  · refine ⟨3, by decide, by decide, by decide, fun Q hQ => ?_⟩
    exact not_isXYPath_of_no_out (by decide) (by decide) hQ.1
  · refine ⟨5, by decide, by decide, by decide, fun Q hQ => ?_⟩
    exact not_isXYPath_of_no_out (by decide) (by decide) hQ.1

end Paper.Checks
