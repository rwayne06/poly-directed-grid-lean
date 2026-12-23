import Paper.Statements.Time
import Paper.Lib.Time

/-!
# Proofs of the claims of Section 4 (`sec:time`) about the explicit figures

The claims about the digraphs of `fig:minimal`, `fig:residual`, `fig:simple-row`, `fig:separator-cut`
and `fig:residual-cycle`, and the existential claim of line 4121 ("it may change which start is
joined to which end"). Most of them are finite computations on explicit digraphs, checked by `decide`;
`G`-minimality is verified with explicit separators and closed sets (`isMinimalWrt_of_cert`).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib Paper.Lib.Time

/-! ### `fig:minimal` -/

/-- `fig:minimal`, lines 4094-4095: the data of the example (computation). -/
theorem fig_minimal.setup : Paper.Statements.fig_minimal.setup :=
  ⟨isLinkage_singleton (by unfold IsPath IsWalk; decide), Finset.card_singleton _,
    isSubgraph_union_right _ _, by unfold IsPath IsWalk; decide, rfl, rfl,
    by unfold InternallyDisjoint; decide, by decide, by decide⟩

/-- `fig:minimal`, line 4095: the detour `s,u,g₁,g₂,v,t` (computation). -/
theorem fig_minimal.detour : Paper.Statements.fig_minimal.detour :=
  ⟨by unfold IsPath IsWalk; decide, rfl, rfl⟩

/-- `fig:minimal`, line 4096: "Hence, `𝓡` is not `G`-minimal" (the detour is an `s`-`t`-linkage of
order one of `D(𝓡 ∪ G) - e` for the arc `e = (u,v) ∉ E(G)` of the row). -/
theorem fig_minimal.not_minimal (hs : Paper.Statements.fig_minimal.setup)
    (hd : Paper.Statements.fig_minimal.detour) : Paper.Statements.fig_minimal.not_minimal := by
  intro hmin
  obtain ⟨-, -, -, -, -, -, -, he, heG⟩ := hs
  obtain ⟨hP, hst, hen⟩ := hd
  apply hmin (1, 2) he heG
  refine ⟨{fig_minimal.newRow}, ⟨isLinkage_singleton hP, fun Q hQ => ?_⟩, rfl⟩
  rw [Finset.mem_singleton.1 hQ]
  exact ⟨⟨0, by decide, hst⟩, 3, by decide, hen⟩

/-- `fig:minimal`, line 4096: the linkage consisting of the new path is `G`-minimal (computation,
with the certificates `S = ∅`, `Z = {s}` for `e = (s,u)` and `S = ∅`, `Z = {s,u,g₁,g₂,v}` for
`e = (v,t)`). -/
theorem fig_minimal.new_path_minimal : Paper.Statements.fig_minimal.new_path_minimal := by
  refine ⟨isLinkage_singleton (by unfold IsPath IsWalk; decide), ?_⟩
  refine isMinimalWrt_of_cert _ _ (fun _ => ∅)
    (fun e => if e = (0, 1) then {0} else {0, 1, 4, 5, 2}) ?_
  decide

/-! ### Line 4121: rerouting may change which start is joined to which end -/

/-- The linkage `{(s₁,u,z,t₂), (s₂,x,v,t₁)}` of `fig:residual-cycle` (b) is a linkage of `Γ - e`. -/
private theorem rerouted_link :
    IsLinkage ((linkUnion fig_residual_cycle.linkage fig_residual_cycle.G).deleteArc (1, 2))
      fig_residual_cycle.rerouted :=
  IsLinkage.insert (isLinkage_singleton (by unfold IsPath IsWalk; decide))
    (by unfold IsPath IsWalk; decide) (by decide)

/-- Line 4121, "but it may change which start is joined to which end": the instance of
`fig:residual-cycle`. The rerouted linkage `{(s₁,u,z,t₂), (s₂,x,v,t₁)}` lies in `Γ`, has the same order
and terminal sets, and is `G`-minimal (computation, with explicit separators); the path starting at
`s₁` ends at `t₂` instead of `t₁`. -/
theorem sec_time_minimal.rerouting_may_change :
    Paper.Statements.sec_time_minimal.rerouting_may_change := by
  refine ⟨linkUnion fig_residual_cycle.linkage fig_residual_cycle.G, fig_residual_cycle.G,
    fig_residual_cycle.linkage, fig_residual_cycle.rerouted, isSubgraph_union_right _ _, ?_,
    ⟨IsLinkage.mono (deleteArc_isSubgraph _ _) rerouted_link, by unfold SameOrderTerminals; decide,
      ?_⟩,
    [0, 1, 2, 3], by decide, [0, 1, 7, 8], by decide, rfl, by decide⟩
  · exact IsLinkage.insert (isLinkage_singleton (by unfold IsPath IsWalk; decide))
      (by unfold IsPath IsWalk; decide) (by decide)
  · refine isMinimalWrt_of_cert _ _
      (fun e => if e = (0, 1) then {2} else if e = (2, 3) then {0} else if e = (4, 5) then {0}
        else {2})
      (fun e => if e = (0, 1) then {0, 4, 5} else if e = (2, 3) then {2, 4, 5}
        else if e = (4, 5) then {4} else {0, 1, 4, 5, 7}) ?_
    decide

/-! ### `fig:residual` -/

/-- `fig:residual`, lines 4191-4192: the seven arcs of `𝓝` (computation). -/
theorem fig_residual.residual_arcs : Paper.Statements.fig_residual.residual_arcs :=
  ⟨isLinkage_singleton (by unfold IsPath IsWalk; decide), isSubgraph_union_right _ _, by decide,
    by decide, by decide⟩

/-- `fig:residual`, lines 4193-4194: the arcs of types (N1), (N2) form the reverse of `seq(R)`, and
those of types (N3), (N4) are the two blue arcs (computation). -/
theorem fig_residual.backward_rows : Paper.Statements.fig_residual.backward_rows :=
  ⟨by unfold IsPath IsWalk; decide, by decide, by decide⟩

/-! ### `fig:simple-row` -/

/-- `fig:simple-row`, lines 4240-4242: for the shaded entries `v₁^-, v₁^+, v₂^-` of `seq(R)`, the row
is simple, `V(R) ∩ Bef(Ω) = {v₁}` and `V(R) ∩ X(Ω) = {v₂}` (by the definitions). -/
theorem fig_simple_row.example : Paper.Statements.fig_simple_row.example := by
  intro D G R Ω hG hR hrow hΩ hseg
  have hmem : ∀ a ∈ auxSeq fig_simple_row.row,
      (a ∈ Ω ↔ a ∈ ({auxNeg 1, auxPos 1, auxNeg 2} : Finset (ℕ × Bool))) := by
    intro a ha
    rw [← hseg, Finset.mem_inter, List.mem_toFinset]
    exact ⟨fun h => ⟨h, ha⟩, fun h => h.1⟩
  have hrowv : ∀ v, v ∈ fig_simple_row.row ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
    intro v; simp [fig_simple_row.row]
  have hΓ : ∀ v ∈ fig_simple_row.row, v ∈ (linkUnion R G).verts :=
    fun v hv => linkVerts_subset_linkUnion R G (mem_linkVerts_of_mem hrow hv)
  have hΩv : ∀ v ∈ fig_simple_row.row, ∀ b : Bool,
      ((v, b) ∈ Ω ↔ (v, b) ∈ ({auxNeg 1, auxPos 1, auxNeg 2} : Finset (ℕ × Bool))) :=
    fun v hv b => hmem _ (mem_auxSeq.2 hv)
  refine ⟨⟨3, by decide, fun i hi => ?_⟩, ?_, ?_⟩
  · rw [hmem _ (List.getElem_mem hi)]
    have key : ∀ (i : ℕ) (h : i < (auxSeq fig_simple_row.row).length),
        ((auxSeq fig_simple_row.row)[i] ∈ ({auxNeg 1, auxPos 1, auxNeg 2} : Finset (ℕ × Bool)) ↔
          i < 3) := by decide
    exact key i hi
  · ext v
    simp only [Finset.mem_inter, List.mem_toFinset, befSet, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, -, hp⟩
      have := (hΩv v hv true).1 hp
      rcases (hrowv v).1 hv with rfl | rfl | rfl <;> simp_all
    · rintro rfl
      have h1 : (1 : ℕ) ∈ fig_simple_row.row := (hrowv 1).2 (Or.inl rfl)
      exact ⟨h1, hΓ 1 h1, (hΩv 1 h1 true).2 (by decide)⟩
  · ext v
    simp only [Finset.mem_inter, List.mem_toFinset, xSet, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, -, hn, hp⟩
      have h1 := (hΩv v hv false).1 hn
      have h2 := fun h => hp ((hΩv v hv true).2 h)
      rcases (hrowv v).1 hv with rfl | rfl | rfl <;> simp_all
    · rintro rfl
      have h2 : (2 : ℕ) ∈ fig_simple_row.row := (hrowv 2).2 (Or.inr (Or.inl rfl))
      exact ⟨h2, hΓ 2 h2, (hΩv 2 h2 false).2 (by decide),
        fun h => absurd ((hΩv 2 h2 true).1 h) (by decide)⟩

/-! ### `fig:separator-cut` -/

private theorem sepcut_link :
    IsLinkage (linkUnion fig_separator_cut.linkage fig_separator_cut.G)
      fig_separator_cut.linkage :=
  IsLinkage.insert (IsLinkage.insert (isLinkage_singleton (by unfold IsPath IsWalk; decide))
    (by unfold IsPath IsWalk; decide) (by decide)) (by unfold IsPath IsWalk; decide) (by decide)

/-- `fig:separator-cut`, lines 4334-4335 and 4341: the linkage is `G`-minimal (computation, with an
explicit separator of at most two vertices for each of the thirteen arcs of the rows). -/
theorem fig_separator_cut.minimal : Paper.Statements.fig_separator_cut.minimal := by
  refine ⟨sepcut_link, isSubgraph_union_right _ _, by decide, ?_⟩
  refine isMinimalWrt_of_cert _ _
    (fun e => if e = (0, 1) then {6, 11}
      else if e.1 ≤ 4 then {8, 13}
      else if e = (6, 7) then {0, 11}
      else if e = (7, 8) ∨ e = (8, 9) then {0, 13}
      else if e = (9, 10) then {4, 13}
      else {0, 6})
    (fun e => if e = (0, 1) then {0}
      else if e = (1, 2) then {0, 1, 6, 7, 11, 12}
      else if e = (2, 3) then {0, 1, 2, 6, 7, 11, 12}
      else if e = (3, 4) then {0, 1, 2, 3, 6, 7, 11, 12}
      else if e = (4, 5) then {0, 1, 2, 3, 4, 6, 7, 11, 12}
      else if e = (6, 7) then {6}
      else if e = (7, 8) then {6, 7, 11, 12}
      else if e = (8, 9) then {6, 7, 8, 11, 12}
      else if e = (9, 10) then {0, 1, 2, 3, 6, 7, 8, 9, 11, 12}
      else if e = (11, 12) then {11}
      else if e = (12, 13) then {11, 12}
      else if e = (13, 14) then {11, 12, 13}
      else {11, 12, 13, 14}) ?_
  decide

/-- `fig:separator-cut`, lines 4336 and 4339: `S = {x_{R₂}, x_{R₃}}` is a separator of `Γ - e` with one
vertex on each row other than `R_e` (computation; the shaded set is closed in `Γ - e` outside `S`). -/
theorem fig_separator_cut.separator : Paper.Statements.fig_separator_cut.separator :=
  ⟨by decide, by decide,
    isSeparator_of_closed (Z := fig_separator_cut.Zdrawn) (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

/-- `fig:separator-cut`, lines 4337-4338: the set `Z` is the shaded one, and every row meets `Z` in the
vertices preceding `x_R` (computation: the shaded set contains `st(𝓡) ∖ S`, is closed in `Γ - e - S`,
and each of its vertices is reached by an explicit path). -/
theorem fig_separator_cut.Z : Paper.Statements.fig_separator_cut.Z := by
  have hZ : lem_chain_of_cuts.Z fig_separator_cut.linkage fig_separator_cut.G fig_separator_cut.e
      fig_separator_cut.S = fig_separator_cut.Zdrawn := by
    ext p
    rw [mem_Z_iff]
    constructor
    · rintro ⟨-, s, hs, hreach⟩
      have hsZ : ∀ s ∈ starts fig_separator_cut.linkage \ fig_separator_cut.S,
          s ∈ fig_separator_cut.Zdrawn := by decide
      exact mem_of_reachable_of_closed (by decide) hreach (hsZ s hs)
    · intro hp
      have hp' : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 6 ∨ p = 7 ∨ p = 11 ∨ p = 12 := by
        simpa [fig_separator_cut.Zdrawn] using hp
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, 0, by decide, [0], by unfold IsPath IsWalk; decide, rfl, rfl⟩
      · exact ⟨by decide, 0, by decide, [0, 1], by unfold IsPath IsWalk; decide, rfl, rfl⟩
      · exact ⟨by decide, 0, by decide, [0, 1, 2], by unfold IsPath IsWalk; decide, rfl, rfl⟩
      · exact ⟨by decide, 6, by decide, [6], by unfold IsPath IsWalk; decide, rfl, rfl⟩
      · exact ⟨by decide, 6, by decide, [6, 7], by unfold IsPath IsWalk; decide, rfl, rfl⟩
      · exact ⟨by decide, 11, by decide, [11], by unfold IsPath IsWalk; decide, rfl, rfl⟩
      · exact ⟨by decide, 11, by decide, [11, 12], by unfold IsPath IsWalk; decide, rfl, rfl⟩
  refine ⟨hZ, ?_⟩
  rw [hZ]
  intro Q hQ x hx p hp
  have hQ' : Q = fig_separator_cut.R1 ∨ Q = fig_separator_cut.R2 ∨ Q = fig_separator_cut.R3 := by
    simpa [fig_separator_cut.linkage] using hQ
  have hnd : Q.Nodup := by rcases hQ' with rfl | rfl | rfl <;> decide
  rw [precedes_iff_idxOf hnd]
  have hxQ : x ∈ Q ∧ (x = 3 ∨ x = 8 ∨ x = 13) := by
    rcases hx with ⟨-, hxS, hxQ⟩ | ⟨rfl, rfl⟩
    · refine ⟨hxQ, ?_⟩
      have : x = 8 ∨ x = 13 := by simpa [fig_separator_cut.S] using hxS
      tauto
    · exact ⟨by decide, Or.inl rfl⟩
  obtain ⟨hxQ, hx'⟩ := hxQ
  revert p
  rcases hQ' with rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl <;>
    first
    | exact absurd hxQ (by decide)
    | decide

/-- `fig:separator-cut`, line 4339 (computation, with the shaded set `Z`). -/
theorem fig_separator_cut.leaving (hZ : Paper.Statements.fig_separator_cut.Z) :
    Paper.Statements.fig_separator_cut.leaving := by
  rw [Paper.Statements.fig_separator_cut.leaving, hZ.1]
  decide

/-- `fig:separator-cut`, line 4340 (computation, with the shaded set `Z`). -/
theorem fig_separator_cut.cut (hZ : Paper.Statements.fig_separator_cut.Z) :
    Paper.Statements.fig_separator_cut.cut := by
  rw [Paper.Statements.fig_separator_cut.cut, hZ.1]
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  unfold IsCut Leaves
  decide

/-! ### `fig:residual-cycle` -/

/-- `fig:residual-cycle` (a), lines 4463-4464 and 4472 (computation: the vertices reachable from `u`
in `Γ - e` are `u, z, t₂`). -/
theorem fig_residual_cycle.no_uv_path : Paper.Statements.fig_residual_cycle.no_uv_path := by
  refine ⟨IsLinkage.insert (isLinkage_singleton (by unfold IsPath IsWalk; decide))
      (by unfold IsPath IsWalk; decide) (by decide), isSubgraph_union_right _ _, by decide,
    by decide, fun h => ?_⟩
  have := mem_of_reachable_of_closed (Z := ({1, 7, 8} : Finset ℕ)) (by decide) h (by decide)
  exact absurd this (by decide)

/-- `fig:residual-cycle`, line 4465: the residual cycle (computation). -/
theorem fig_residual_cycle.residual_cycle : Paper.Statements.fig_residual_cycle.residual_cycle := by
  have hP : IsPath (residual fig_residual_cycle.linkage fig_residual_cycle.G)
      [auxPos 1, auxNeg 7, auxPos 6, auxNeg 6, auxPos 5, auxNeg 2] := by
    unfold IsPath IsWalk; decide
  exact ⟨hP, by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, hP, auxNeg 2, auxPos 1, rfl, rfl, by decide⟩⟩

/-- `fig:residual-cycle`, lines 4466 and 4470: the arcs of `Γ` that the residual cycle follows, and
the row `R₂ ≠ R₁` along which the residual path runs backward (computation). -/
theorem fig_residual_cycle.other_row : Paper.Statements.fig_residual_cycle.other_row := by
  refine ⟨by decide, by decide, fun a ha => ?_, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  simp only [listArcs, List.zip, List.tail, List.zipWith, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨(1, 7), by decide, rfl⟩
  · exact Or.inr (Or.inl ⟨(6, 7), by decide, rfl⟩)
  · exact Or.inr (Or.inr ⟨6, rfl⟩)
  · exact Or.inr (Or.inl ⟨(5, 6), by decide, rfl⟩)
  · exact Or.inl ⟨(5, 2), by decide, rfl⟩
  · exact Or.inr (Or.inl ⟨(1, 2), by decide, rfl⟩)

/-- `fig:residual-cycle` (b), lines 4467-4468: the rerouted linkage (computation). -/
theorem fig_residual_cycle.rerouted_linkage :
    Paper.Statements.fig_residual_cycle.rerouted_linkage :=
  ⟨rerouted_link, by decide, by decide, by unfold SameOrderTerminals; decide,
    by unfold StartsAt EndsAt; decide, by unfold StartsAt EndsAt; decide⟩

/-- `fig:residual-cycle`, line 4469: "Hence, `𝓡` is not `G`-minimal" (the rerouted linkage is an
`st(𝓡)`-`en(𝓡)`-linkage of order `|𝓡|` of `Γ - e`, and `e ∈ E(𝓡) ∖ E(G)`). -/
theorem fig_residual_cycle.not_minimal (hrl : Paper.Statements.fig_residual_cycle.rerouted_linkage)
    (hnu : Paper.Statements.fig_residual_cycle.no_uv_path) :
    Paper.Statements.fig_residual_cycle.not_minimal := by
  intro hmin
  obtain ⟨-, -, he, heG, -⟩ := hnu
  obtain ⟨hL, -, -, ⟨hc, hs, hen⟩, -, -⟩ := hrl
  apply hmin (1, 2) he heG
  refine ⟨fig_residual_cycle.rerouted, ⟨hL, fun Q hQ => ?_⟩, hc⟩
  have hxy := (IsLinkage.isXYLinkage_starts_ends hL).2 Q hQ
  rw [hs, hen] at hxy
  exact hxy

end Paper.Proofs
