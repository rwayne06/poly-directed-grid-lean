import Paper.Statements.Geo
import Paper.Statements.PrelimDigraphs
import Paper.Statements.Density
import Paper.Statements.PrelimWL
import Paper.Lib.Geo
import Paper.Lib.PrelimDigraphs

/-!
# Proofs of Section 9 (`sec:geo`): distances, tight arcs, shortest paths, the sum of the two
distances, the parameters and the proof of the geodesic dense lemma

Each theorem `Paper.Proofs.X` proves the claim `Paper.Statements.X` from the claims that the paper's
proof of `X` uses, which are its hypotheses. The proofs of `lem:geosystem` and its steps are in
`Paper.Proofs.Geo_2`.
-/

set_option linter.unusedSectionVars false

open Paper.Defs Paper.Lib Paper.Lib.Geo

/-! ### `sec:geo-tight`: distances and tight arcs -/

/-- `def:geo`, line 5927: the `ω`-length of a path is the sum of `ω` over its vertex set. -/
theorem Paper.Proofs.def_geo.path_sum : Paper.Statements.def_geo.path_sum := by
  intro V _ G ω Q _ hQ
  unfold omegaLength
  exact (List.sum_toFinset ω hQ.2).symm

/-- `def:geo`, line 5932: `ω(Q) - ω(v) = ∑_{u ∈ V(Q) ∖ {v}} ω(u)`, from `def_geo.path_sum`. -/
theorem Paper.Proofs.def_geo.dist_to_sum (h : Paper.Statements.def_geo.path_sum) :
    Paper.Statements.def_geo.dist_to_sum := by
  intro V _ G ω T Q v hω _ hQ hv _
  rw [h V G ω Q hω hQ, Finset.sum_erase_eq_sub (List.mem_toFinset.2 (StartsAt.mem hv))]

/-- `def:geo`, line 5936: a digraph has finitely many paths. The proof is the theorem
`Paper.Defs.paths_finite`, which `Paper.Defs` needs to form the finite set `pathsOf` (its
well-definedness obligation coincides with this claim; see its docstring). -/
theorem Paper.Proofs.def_geo.paths_finite : Paper.Statements.def_geo.paths_finite :=
  fun _ _ G => Paper.Defs.paths_finite G

/-- `def:geo`, lines 5935-5936: each distance is `∞` if there is no admissible path, and is attained
by an admissible path otherwise, "since `G` is finite and hence has finitely many paths"
(`def_geo.paths_finite`): the distances are minima over the finite set of paths formed from this
finiteness (`pathsOf G` is the finite set of `def_geo.paths_finite`, by proof irrelevance), and a
minimum over a non-empty finite set is attained. -/
theorem Paper.Proofs.def_geo.min_exists (hpf : Paper.Statements.def_geo.paths_finite) :
    Paper.Statements.def_geo.min_exists := by
  intro V _ G ω S T v _ _ _ _
  have mem_paths : ∀ Q : List V, Q ∈ pathsOf G ↔ IsPath G Q := fun Q => by
    show Q ∈ (hpf V G).toFinset ↔ _
    exact Set.Finite.mem_toFinset _
  have gen : ∀ (P : List V → Prop) {_ : DecidablePred P} (g : List V → ℝ),
      ((¬ ∃ Q, IsPath G Q ∧ P Q) → (((pathsOf G).filter P).image g).min = ⊤) ∧
      ((∃ Q, IsPath G Q ∧ P Q) → ∃ Q, IsPath G Q ∧ P Q ∧
        ((g Q : ℝ) : WithTop ℝ) = (((pathsOf G).filter P).image g).min) := by
    intro P _ g
    constructor
    · intro hno
      rw [Finset.min_eq_top, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
      intro Q hQ hP
      exact hno ⟨Q, (mem_paths _).1 hQ, hP⟩
    · rintro ⟨Q, hQ, hP⟩
      have hne : (((pathsOf G).filter P).image g).Nonempty :=
        ⟨g Q, Finset.mem_image.2 ⟨Q, Finset.mem_filter.2 ⟨(mem_paths _).2 hQ, hP⟩, rfl⟩⟩
      obtain ⟨a, ha⟩ := Finset.min_of_nonempty hne
      obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.1 (Finset.mem_of_min ha)
      obtain ⟨hQ'1, hQ'2⟩ := Finset.mem_filter.1 hQ'
      exact ⟨Q', (mem_paths _).1 hQ'1, hQ'2, ha.symm⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold distFrom
    exact (gen (fun Q => (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v) (omegaLength ω)).1
      (fun ⟨Q, h1, h2⟩ => h ⟨Q, h1, h2.1, h2.2⟩)
  · obtain ⟨Q, h1, h2, h3⟩ := (gen (fun Q => (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q v)
      (omegaLength ω)).2 (let ⟨Q, h1, h2, h3⟩ := h; ⟨Q, h1, h2, h3⟩)
    exact ⟨Q, h1, h2.1, h2.2, h3⟩
  · unfold distTo
    exact (gen (fun Q => StartsAt Q v ∧ ∃ t ∈ T, EndsAt Q t) (fun Q => omegaLength ω Q - ω v)).1
      (fun ⟨Q, h1, h2⟩ => h ⟨Q, h1, h2.1, h2.2⟩)
  · obtain ⟨Q, h1, h2, h3⟩ := (gen (fun Q => StartsAt Q v ∧ ∃ t ∈ T, EndsAt Q t)
      (fun Q => omegaLength ω Q - ω v)).2 (let ⟨Q, h1, h2, h3⟩ := h; ⟨Q, h1, h2, h3⟩)
    exact ⟨Q, h1, h2.1, h2.2, h3⟩
  · unfold distST
    exact (gen (fun Q => IsXYPath S T Q) (omegaLength ω)).1 h
  · exact (gen (fun Q => IsXYPath S T Q) (omegaLength ω)).2 h

/-- `def:geo`, line 5940: `d_ω(S,s) = ω(s)` for `s ∈ S`: the trivial path `s` has `ω`-length `ω(s)`,
and every path ending at `s` contains `s` (and `ω ≥ 0`). The trivial path `s` is a path by
`sec_prelim_digraphs.trivial_path` (the paper's justification names it). -/
theorem Paper.Proofs.def_geo.dist_at_source
    (htriv : Paper.Statements.sec_prelim_digraphs.trivial_path) :
    Paper.Statements.def_geo.dist_at_source := by
  intro V _ G ω S hω hS s hs
  apply le_antisymm
  · have hp : IsPath G [s] := htriv V G s (hS hs)
    have := distFrom_le (ω := ω) (v := s) hp ⟨s, hs, by simp⟩ (by simp)
    simpa using this
  · apply le_distFrom
    intro Q hQ _ hen
    exact WithTop.coe_le_coe.2 (le_omegaLength_of_mem (EndsAt.mem hen) (nonneg_of_walk hω hQ.1))

/-- `sec:geo-tight`, lines 5943-5944: a walk from `x` to `y` contains a path from `x` to `y` whose
vertices are vertices of the walk (`obs:walk-path`), and its `ω`-length is at most that of the walk,
as `ω > 0`. -/
theorem Paper.Proofs.sec_geo_tight.walk_path_le (h : Paper.Statements.obs_walk_path) :
    Paper.Statements.sec_geo_tight.walk_path_le := by
  intro V _ G ω W x y hω hW hx hy
  obtain ⟨P, hP, hPx, hPy, hPW, _⟩ := h V G W x y hW hx hy
  exact ⟨P, hP, hPx, hPy, hPW, omegaLength_le_of_nodup_subset hP.2 hPW (nonneg_of_walk hω hW)⟩

/-- `sec:geo-tight`, lines 5945-5946: walks may replace paths in upper bounds on distances. -/
theorem Paper.Proofs.sec_geo_tight.walk_bound (h : Paper.Statements.sec_geo_tight.walk_path_le) :
    Paper.Statements.sec_geo_tight.walk_bound := by
  intro V _ G ω S T W x y hω _ _ hW hx hy
  obtain ⟨P, hP, hPx, hPy, _, hle⟩ := h V G ω W x y hω hW hx hy
  refine ⟨fun hxS => ?_, fun hyT => ?_, fun hxS hyT => ?_⟩
  · exact (distFrom_le hP ⟨x, hxS, hPx⟩ hPy).trans (WithTop.coe_le_coe.2 hle)
  · exact (distTo_le hP hPx ⟨y, hyT, hPy⟩).trans (WithTop.coe_le_coe.2 (by linarith))
  · exact (distST_le hP ⟨⟨x, hxS, hPx⟩, ⟨y, hyT, hPy⟩⟩).trans (WithTop.coe_le_coe.2 hle)

/-- `eq:geo-triangle`, lines 5948-5957: appending the arc `(u,v)` to a shortest path from `S` to `u`,
or prepending it to a shortest path from `v` to `T`, gives a walk (by the definition of a walk, a
sequence of vertices in which consecutive vertices form arcs; no claim of Section 3.1 is involved, so
the generic list lemmas `IsWalk.append`, `IsWalk.cons` are used); walks may replace paths in upper
bounds on distances; if a right-hand side is infinite, the inequality is trivial. -/
theorem Paper.Proofs.eq_geo_triangle (hwb : Paper.Statements.sec_geo_tight.walk_bound)
    (hmin : Paper.Statements.def_geo.min_exists) : Paper.Statements.eq_geo_triangle := by
  intro V _ G ω S T hω hS hT u v huv
  have hu : u ∈ G.verts := Digraph.tail_mem_verts huv
  have hv : v ∈ G.verts := Digraph.head_mem_verts huv
  obtain ⟨h1, h2, -, -, -, -⟩ := hmin V G ω S T u hω hS hT hu
  obtain ⟨-, -, h3, h4, -, -⟩ := hmin V G ω S T v hω hS hT hv
  constructor
  · by_cases hex : ∃ Q, IsPath G Q ∧ (∃ s ∈ S, StartsAt Q s) ∧ EndsAt Q u
    · obtain ⟨Q, hQ, ⟨s, hs, hQs⟩, hQu, hQeq⟩ := h2 hex
      have hW : IsWalk G (Q ++ [v]) :=
        IsWalk.append hQ.1 (isWalk_singleton hv) hQu (by simp) huv
      have hb := (hwb V G ω S T (Q ++ [v]) s v hω hS hT hW (StartsAt.append hQs _)
        (EndsAt.append (by simp) _)).1 hs
      rw [omegaLength_append, omegaLength_singleton, WithTop.coe_add, hQeq] at hb
      exact hb
    · rw [h1 hex, WithTop.top_add]; exact le_top
  · by_cases hex : ∃ Q, IsPath G Q ∧ StartsAt Q v ∧ ∃ t ∈ T, EndsAt Q t
    · obtain ⟨Q, hQ, hQv, ⟨t, ht, hQt⟩, hQeq⟩ := h4 hex
      have hW : IsWalk G (u :: Q) := IsWalk.cons hQ.1 hQv huv
      have hQne := StartsAt.ne_nil hQv
      have hb := (hwb V G ω S T (u :: Q) u t hω hS hT hW (by simp)
        ((endsAt_cons_of_ne_nil hQne).2 hQt)).2.1 ht
      have e : omegaLength ω (u :: Q) - ω u = ω v + (omegaLength ω Q - ω v) := by
        rw [omegaLength_cons]; ring
      rw [e, WithTop.coe_add, hQeq] at hb
      exact hb
    · rw [h3 hex, WithTop.add_top]; exact le_top

/-- Proof of `lem:shortest`, lines 5977-5978: `φ(x)` and `ψ(x)` are finite at every vertex `x` of a
shortest `S`-`T`-path `Q`, since `Q[st(Q),x]` is a path from `S` to `x` and `Q[x,en(Q)]` a path from
`x` to `T` (`sec_prelim_digraphs.subpath_wd`, the well-definedness of these subpaths, which the
paper's sentence invokes). -/
theorem Paper.Proofs.lem_shortest.finite (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_shortest.finite := by
  intro V _ G ω S T Q x _ _ _ hQ hx
  obtain ⟨hQp, ⟨⟨a, ha, hQa⟩, ⟨b, hb, hQb⟩⟩, -⟩ := hQ
  obtain ⟨hp1, hp1a, hp1x⟩ := prefix_props hsw hQp hQa hx
  obtain ⟨hp2, hp2x, hp2b⟩ := suffix_props hsw hQp hQb hx
  exact ⟨ne_top_of_le_ne_top WithTop.coe_ne_top (distFrom_le hp1 ⟨a, ha, hp1a⟩ hp1x),
    ne_top_of_le_ne_top WithTop.coe_ne_top (distTo_le hp2 hp2x ⟨b, hb, hp2b⟩)⟩

/-- Proof of `lem:shortest`, lines 5979-5985: the display
`d_ω(S,T) ≤ φ(x) + ψ(x) ≤ ω(Q[st(Q),x]) + ω(Q[x,en(Q)]) - ω(x) = d_ω(S,T)`. The first inequality
comes from the concatenation of a shortest path from `S` to `x` and a shortest path from `x` to `T`
(an `S`-`T`-walk; `φ(x)`, `ψ(x)` are finite by `lem_shortest.finite`, so these shortest paths exist
by `def_geo.min_exists`), the second from the two subpaths of `Q`, and the equality from
`ω(Q[st(Q),x]) + ω(Q[x,en(Q)]) = ω(Q) + ω(x)`. The concatenation is a walk from `S` to `T` by
`sec_prelim_digraphs.concat_wd`, and the two subpaths of `Q` are a path from `S` to `x` and a path
from `x` to `T` by `sec_prelim_digraphs.subpath_wd` (the paper's sentence concatenates and uses
the subpaths explicitly). -/
theorem Paper.Proofs.lem_shortest.chain (hfin : Paper.Statements.lem_shortest.finite)
    (hmin : Paper.Statements.def_geo.min_exists)
    (hwb : Paper.Statements.sec_geo_tight.walk_bound)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.lem_shortest.chain := by
  intro V _ G ω S T Q a b x hω hS hT hQ ha hb hx
  obtain ⟨hQp, hQst, hQeq⟩ := hQ
  have haS : a ∈ S := IsXYPath.startsAt_mem hQst ha
  have hbT : b ∈ T := IsXYPath.endsAt_mem hQst hb
  have hxV : x ∈ G.verts := IsPath.mem_verts hQp hx
  obtain ⟨hp1, hp1a, hp1x⟩ := prefix_props hsw hQp ha hx
  obtain ⟨hp2, hp2x, hp2b⟩ := suffix_props hsw hQp hb hx
  obtain ⟨hφ, hψ⟩ := hfin V G ω S T Q x hω hS hT ⟨hQp, hQst, hQeq⟩ hx
  obtain ⟨hm1, hm2, hm3, hm4, -, -⟩ := hmin V G ω S T x hω hS hT hxV
  have hex1 : ∃ P, IsPath G P ∧ (∃ s ∈ S, StartsAt P s) ∧ EndsAt P x := by
    by_contra hno; exact hφ (hm1 hno)
  have hex2 : ∃ P, IsPath G P ∧ StartsAt P x ∧ ∃ t ∈ T, EndsAt P t := by
    by_contra hno; exact hψ (hm3 hno)
  obtain ⟨P1, hP1, ⟨s, hs, hP1s⟩, hP1x, hP1eq⟩ := hm2 hex1
  obtain ⟨P2, hP2, hP2x, ⟨t, ht, hP2t⟩, hP2eq⟩ := hm4 hex2
  obtain ⟨hW, hWs', hWt'⟩ := hcw V G P1 P2 x hP1.1 hP2.1 hP1x hP2x
  have hWs : StartsAt (concat P1 P2) s := hWs' s hP1s
  have hWt : EndsAt (concat P1 P2) t := hWt' t hP2t
  refine ⟨?_, ?_, ?_⟩
  · have hb := (hwb V G ω S T (concat P1 P2) s t hω hS hT hW hWs hWt).2.2 hs ht
    rw [omegaLength_concat hP2x, WithTop.coe_add, hP1eq, hP2eq] at hb
    exact hb
  · have e : omegaLength ω (subpath Q a x) + omegaLength ω (subpath Q x b) - ω x =
        omegaLength ω (subpath Q a x) + (omegaLength ω (subpath Q x b) - ω x) := by ring
    rw [e, WithTop.coe_add]
    exact add_le_add (distFrom_le hp1 ⟨a, haS, hp1a⟩ hp1x) (distTo_le hp2 hp2x ⟨b, hbT, hp2b⟩)
  · rw [subpath_eq_take ha, subpath_eq_drop hQp.2 hb hx, omegaLength_take_add_drop hx,
      add_sub_cancel_right]
    exact hQeq

/-- Proof of `lem:shortest`, lines 5986-5992: equality holds throughout the display of
`lem_shortest.chain`, and hence `φ(x) = ω(Q[st(Q),x])` and `ψ(x) = ω(Q[x,en(Q)]) - ω(x)` (both are
at most these values, as the subpaths are a path from `S` to `x` and a path from `x` to `T`, by
`sec_prelim_digraphs.subpath_wd`: tacit use). -/
theorem Paper.Proofs.lem_shortest.prefix_suffix_eq (hchain : Paper.Statements.lem_shortest.chain)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_shortest.prefix_suffix_eq := by
  intro V _ G ω S T Q a b hω hS hT hQ ha hb x hx
  obtain ⟨c1, c2, c3⟩ := hchain V G ω S T Q a b x hω hS hT hQ ha hb hx
  obtain ⟨hQp, hQst, -⟩ := hQ
  obtain ⟨hp1, hp1a, hp1x⟩ := prefix_props hsw hQp ha hx
  obtain ⟨hp2, hp2x, hp2b⟩ := suffix_props hsw hQp hb hx
  have hb1 := distFrom_le (ω := ω) hp1 ⟨a, IsXYPath.startsAt_mem hQst ha, hp1a⟩ hp1x
  have hb2 := distTo_le (ω := ω) hp2 hp2x ⟨b, IsXYPath.endsAt_mem hQst hb, hp2b⟩
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hb1)
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hb2)
  rw [← hp] at hb1 c1 c2 ⊢
  rw [← hq] at hb2 c1 c2 ⊢
  rw [← c3, ← WithTop.coe_add] at c1
  rw [← WithTop.coe_add] at c2
  have h1 := WithTop.coe_le_coe.1 hb1
  have h2 := WithTop.coe_le_coe.1 hb2
  have h3 := WithTop.coe_le_coe.1 c1
  exact ⟨WithTop.coe_inj.2 (by linarith), WithTop.coe_inj.2 (by linarith)⟩

/-- Proof of `lem:shortest`, lines 5993-5994: taking the differences of the equalities of
`lem_shortest.prefix_suffix_eq` at the two ends of an arc of `Q` shows that the arc is `φ`-tight and
`ψ`-tight. -/
theorem Paper.Proofs.lem_shortest.arcs_tight
    (hpse : Paper.Statements.lem_shortest.prefix_suffix_eq) :
    Paper.Statements.lem_shortest.arcs_tight := by
  intro V _ G ω S T Q hω hS hT hQ e he
  obtain ⟨u, v⟩ := e
  have hQp := hQ.1
  obtain ⟨a, ha⟩ := exists_startsAt (IsPath.ne_nil hQp)
  obtain ⟨b, hb⟩ := exists_endsAt (IsPath.ne_nil hQp)
  have hu : u ∈ Q := fst_mem_of_mem_listArcs he
  have hv : v ∈ Q := snd_mem_of_mem_listArcs he
  obtain ⟨hpu1, hpu2⟩ := hpse V G ω S T Q a b hω hS hT hQ ha hb u hu
  obtain ⟨hpv1, hpv2⟩ := hpse V G ω S T Q a b hω hS hT hQ ha hb v hv
  obtain ⟨htake, hdrop⟩ := take_idxOf_of_mem_listArcs hQp.2 he
  have harc : (u, v) ∈ G.arcs := IsPath.mem_arcs hQp he
  rw [subpath_eq_take ha] at hpu1 hpv1
  rw [subpath_eq_drop hQp.2 hb hu] at hpu2
  rw [subpath_eq_drop hQp.2 hb hv] at hpv2
  refine ⟨⟨harc, ?_⟩, ⟨harc, ?_⟩⟩
  · show distFrom G ω S v = distFrom G ω S u + ((ω v : ℝ) : WithTop ℝ)
    rw [hpv1, hpu1, htake, omegaLength_append, omegaLength_singleton, WithTop.coe_add]
  · show distTo G ω u T = ((ω v : ℝ) : WithTop ℝ) + distTo G ω v T
    rw [hpu2, hpv2, hdrop, omegaLength_cons, ← WithTop.coe_add]
    congr 1; ring

/-- `lem:shortest` (i): every arc of a union `U = D(𝒬)` of shortest `S`-`T`-paths lies on one of
these paths, so it is `φ`-tight and `ψ`-tight by `lem_shortest.arcs_tight`. -/
theorem Paper.Proofs.lem_shortest.i (harcs : Paper.Statements.lem_shortest.arcs_tight) :
    Paper.Statements.lem_shortest.i := by
  intro V _ G ω S T 𝒬 hω hS hT h𝒬 e he
  obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
  exact harcs V G ω S T Q hω hS hT (h𝒬 Q hQ) e (mem_listGraph_arcs.1 heQ).1

/-- Proof of `lem:shortest`, lines 5996-5997: for an `S`-`T`-path `R ⊆ U` ending at `t`,
`φ(st(R)) = ω(st(R))` (`def_geo.dist_at_source`), and telescoping along `R` the `φ`-tightness
equalities of (i) gives `ω(R) = φ(t)`. -/
theorem Paper.Proofs.lem_shortest.telescope (hsrc : Paper.Statements.def_geo.dist_at_source)
    (hi : Paper.Statements.lem_shortest.i) : Paper.Statements.lem_shortest.telescope := by
  intro V _ G ω S T 𝒬 hω hS hT h𝒬 R t hR hRst ht
  obtain ⟨⟨s, hs, hRs⟩, -⟩ := hRst
  have key := telescope_walk (ω := ω) (f := distFrom G ω S) R s t (ω s) hRs ht
    (hsrc V G ω S hω hS s hs)
    (fun e he => ((hi V G ω S T 𝒬 hω hS hT h𝒬 e (IsPath.mem_arcs hR he)).1).2)
  rw [key]; congr 1; ring

/-- Proof of `lem:shortest`, lines 5998-5999: a vertex `t` of `U` lies on a shortest `S`-`T`-path `P`,
and `φ(t) ≤ ω(P[st(P),t]) ≤ ω(P) = d_ω(S,T)` (as `ω > 0`). `P[st(P),t]` is a path from `S` to `t`
by `sec_prelim_digraphs.subpath_wd` (the paper's sentence invokes it). -/
theorem Paper.Proofs.lem_shortest.upper (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_shortest.upper := by
  intro V _ G ω S T 𝒬 hω _ _ h𝒬 t ht
  obtain ⟨P, hP, htP⟩ := exists_mem_of_mem_linkGraph_verts ht
  obtain ⟨hPp, ⟨⟨a, ha, hPa⟩, -⟩, hPeq⟩ := h𝒬 P hP
  obtain ⟨hp1, hp1a, hp1t⟩ := prefix_props hsw hPp hPa htP
  calc distFrom G ω S t ≤ ((omegaLength ω (subpath P a t) : ℝ) : WithTop ℝ) :=
        distFrom_le hp1 ⟨a, ha, hp1a⟩ hp1t
    _ ≤ ((omegaLength ω P : ℝ) : WithTop ℝ) :=
        WithTop.coe_le_coe.2 (omegaLength_le_of_sublist (subpath_sublist P a t)
          (nonneg_of_walk hω hPp.1))
    _ = distST G ω S T := hPeq

/-- Proof of `lem:shortest`, line 6000: `φ(t) ≥ d_ω(S,T)` for `t ∈ T`, since every path from `S` to
`t` is an `S`-`T`-path. -/
theorem Paper.Proofs.lem_shortest.lower : Paper.Statements.lem_shortest.lower := by
  intro V _ G ω S T _ _ _ t ht
  apply le_distFrom
  intro Q hQ hs hQt
  exact distST_le hQ ⟨hs, ⟨t, ht, hQt⟩⟩

/-- `lem:shortest` (ii): an `S`-`T`-path `R` of `U` ending at `t` has `ω(R) = φ(t)`
(`lem_shortest.telescope`), `φ(t) ≤ d_ω(S,T)` (`lem_shortest.upper`) and `φ(t) ≥ d_ω(S,T)`
(`lem_shortest.lower`); `R` is a path of `G` as `U ⊆ G` (the union of paths of `G` is a subgraph of
`G`, from `sec_prelim_digraphs.path_subgraph`: tacit use). -/
theorem Paper.Proofs.lem_shortest.ii (htel : Paper.Statements.lem_shortest.telescope)
    (hup : Paper.Statements.lem_shortest.upper) (hlow : Paper.Statements.lem_shortest.lower)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph) :
    Paper.Statements.lem_shortest.ii := by
  intro V _ G ω S T 𝒬 hω hS hT h𝒬 R hR hRst
  obtain ⟨t, ht⟩ := exists_endsAt (IsPath.ne_nil hR)
  have htT : t ∈ T := IsXYPath.endsAt_mem hRst ht
  have hsub : (linkGraph 𝒬).IsSubgraph G := linkGraph_isSubgraph hps (fun Q hQ => (h𝒬 Q hQ).1)
  refine ⟨IsPath.mono hsub hR, hRst, ?_⟩
  rw [htel V G ω S T 𝒬 hω hS hT h𝒬 R t hR hRst ht]
  exact le_antisymm (hup V G ω S T 𝒬 hω hS hT h𝒬 t (IsPath.mem_verts hR (EndsAt.mem ht)))
    (hlow V G ω S T hω hS hT t htT)

/-- `sec:geo-tight`, line 6004: the two subpaths of a shortest `S`-`T`-path that meet at `x` are
shortest, by the equalities `lem_shortest.prefix_suffix_eq`. That the two subpaths are a path from
`S` to `x` and a path from `x` to `T` is `sec_prelim_digraphs.subpath_wd` (tacit use). -/
theorem Paper.Proofs.sec_geo_tight.subpaths_shortest
    (hpse : Paper.Statements.lem_shortest.prefix_suffix_eq)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.sec_geo_tight.subpaths_shortest := by
  intro V _ G ω S T Q a b hω hS hT hQ ha hb x hx
  obtain ⟨h1, h2⟩ := hpse V G ω S T Q a b hω hS hT hQ ha hb x hx
  obtain ⟨hQp, hQst, -⟩ := hQ
  obtain ⟨hp1, hp1a, hp1x⟩ := prefix_props hsw hQp ha hx
  obtain ⟨hp2, hp2x, hp2b⟩ := suffix_props hsw hQp hb hx
  exact ⟨⟨hp1, ⟨a, IsXYPath.startsAt_mem hQst ha, hp1a⟩, hp1x, h1.symm⟩,
    ⟨hp2, hp2x, ⟨b, IsXYPath.endsAt_mem hQst hb, hp2b⟩, h2.symm⟩⟩

/-! ### `sec:geo-sum`: the sum of the two distances -/

/-- Proof of `lem:monotone`, lines 6089-6090: for a `φ`-tight arc `(u,v)`,
`Φ(v) = φ(u) + ω(v) + ψ(v) ≥ Φ(u)`, using `ψ(u) ≤ ω(v) + ψ(v)` from `eq:geo-triangle`. -/
theorem Paper.Proofs.lem_monotone.phi_tight_arc (htri : Paper.Statements.eq_geo_triangle) :
    Paper.Statements.lem_monotone.phi_tight_arc := by
  intro V _ G ω S T u v hω hS hT htight
  obtain ⟨harc, heq⟩ := htight
  have h2 := (htri V G ω S T hω hS hT u v harc).2
  have e : distSum G ω S T v = distFrom G ω S u + ((ω v : ℝ) : WithTop ℝ) + distTo G ω v T := by
    unfold distSum; rw [heq]
  refine ⟨e, ?_⟩
  rw [e, add_assoc]
  unfold distSum
  exact add_le_add_right h2 _

/-- Proof of `lem:monotone`, lines 6090-6091: for a `ψ`-tight arc `(u,v)`,
`Φ(u) = φ(u) + ω(v) + ψ(v) ≥ Φ(v)`, using `φ(v) ≤ φ(u) + ω(v)` from `eq:geo-triangle`. -/
theorem Paper.Proofs.lem_monotone.psi_tight_arc (htri : Paper.Statements.eq_geo_triangle) :
    Paper.Statements.lem_monotone.psi_tight_arc := by
  intro V _ G ω S T u v hω hS hT htight
  obtain ⟨harc, heq⟩ := htight
  have h1 := (htri V G ω S T hω hS hT u v harc).1
  have e : distSum G ω S T u = distFrom G ω S u + ((ω v : ℝ) : WithTop ℝ) + distTo G ω v T := by
    unfold distSum; rw [heq, add_assoc]
  refine ⟨e, ?_⟩
  rw [e]
  unfold distSum
  exact add_le_add_left h1 _

/-- `lem:monotone` (i): by the two arc steps, `Φ` does not decrease along the arcs of the paths of
`𝒯` and does not increase along those of `𝒱`; it suffices to check the two ends of every arc
(`sec_prelim_digraphs.monotone_on_arcs`). -/
theorem Paper.Proofs.lem_monotone.i (hphi : Paper.Statements.lem_monotone.phi_tight_arc)
    (hpsi : Paper.Statements.lem_monotone.psi_tight_arc)
    (hmono : Paper.Statements.sec_prelim_digraphs.monotone_on_arcs) :
    Paper.Statements.lem_monotone.i := by
  intro V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t
  refine ⟨fun R hR => ?_, fun R hR => ?_⟩
  · apply (hmono V G R (WithTop ℝ) (distSum G ω S T) (h𝒯.1 R hR)).1
    intro e he
    exact (hphi V G ω S T e.1 e.2 hω hS hT ((h𝒯t R hR).1 e he)).2
  · apply (hmono V G R (WithTop ℝ) (distSum G ω S T) (h𝒱.1 R hR)).2
    intro e he
    exact (hpsi V G ω S T e.1 e.2 hω hS hT ((h𝒱t R hR).1 e he)).2

/-- Proof of `lem:monotone`, line 6094: `Φ` is monotone along every path of `𝒯 ∪ 𝒱` by (i), so by
`obs:prefix` (iii) every non-empty level of `Φ` on such a path is the vertex set of a subpath; the
level-`c` segment (the entries with `Φ = c`, in their order) is then this subpath. -/
theorem Paper.Proofs.lem_monotone.levels_subpath (hi : Paper.Statements.lem_monotone.i)
    (hlev : Paper.Statements.obs_prefix.iii_levels) :
    Paper.Statements.lem_monotone.levels_subpath := by
  intro V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c R hR hne
  obtain ⟨hmon𝒯, hmon𝒱⟩ := hi V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t
  have hRp : IsPath G R := (Finset.mem_union.1 hR).elim (h𝒯.1 R) (h𝒱.1 R)
  have hmon : NondecAlong (distSum G ω S T) R ∨ NonincAlong (distSum G ω S T) R :=
    (Finset.mem_union.1 hR).elim (fun h => Or.inl (hmon𝒯 R h)) (fun h => Or.inr (hmon𝒱 R h))
  obtain ⟨hl, -⟩ := hlev V G R (WithTop ℝ) (distSum G ω S T) ((c : ℝ) : WithTop ℝ)
    ((c : ℝ) : WithTop ℝ) hRp hmon
  rcases hl with h0 | ⟨Y, ⟨u, v, hu, hor, rfl⟩, hY⟩
  · exfalso
    apply hne
    rw [List.eq_nil_iff_forall_not_mem]
    intro x hx
    rw [mem_levelSeg] at hx
    have : x ∈ R.toFinset.filter (fun x => distSum G ω S T x = ((c : ℝ) : WithTop ℝ)) :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 hx.1, hx.2⟩
    rw [h0] at this
    exact Finset.notMem_empty _ this
  · have e : levelSeg (distSum G ω S T) c R = subpath R u v := by
      rw [← filter_mem_infix hRp.2 (subpath_infix R u v)]
      classical
      unfold levelSeg
      apply List.filter_congr
      intro x hx
      rw [decide_eq_decide]
      have hmem := congrArg (fun X : Finset V => x ∈ X) hY
      simp only [Finset.mem_filter, List.mem_toFinset, eq_iff_iff] at hmem
      rw [← hmem]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    rw [e]
    exact subpath_infix R u v

/-- Proof of `lem:monotone`, lines 6095-6101: an arc `(u,v)` of a level-`c` segment is an arc of its
path (`lem_monotone.levels_subpath`), so it is `φ`-tight or `ψ`-tight; as `Φ(u) = Φ(v) = c` is finite,
the four distances are finite, and combining the tightness equality with `Φ(u) = Φ(v)` gives
`φ(v) - φ(u) = ω(v) > 0`. Tacit use of `sec_prelim_digraphs.subpath_wd`: the segment is a subpath of
its path (line 6094, "the vertex set of a subpath"), so it is a path whose arcs are arcs of that path
(Lib `isPath_of_infix`, `listGraph_isSubgraph_of_infix_path`). -/
theorem Paper.Proofs.lem_monotone.phi_increment (hlev : Paper.Statements.lem_monotone.levels_subpath)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_monotone.phi_increment := by
  intro V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c R hR u v huv
  have hne : levelSeg (distSum G ω S T) c R ≠ [] := by
    intro h; rw [h] at huv; simp at huv
  have hinf := hlev V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c R hR hne
  have hRp : IsPath G R := (Finset.mem_union.1 hR).elim (h𝒯.1 R) (h𝒱.1 R)
  have hsegP := Paper.Lib.PrelimDigraphs.isPath_of_infix hsw hRp hinf hne
  have huvR : (u, v) ∈ listArcs R := (Paper.Lib.IsWalk.mem_listGraph_arcs hRp.1).1
    ((Paper.Lib.PrelimDigraphs.listGraph_isSubgraph_of_infix_path hsw hRp hinf hne).2
      ((Paper.Lib.IsWalk.mem_listGraph_arcs hsegP.1).2 huv))
  have hu := (mem_levelSeg.1 (fst_mem_of_mem_listArcs huv)).2
  have hv := (mem_levelSeg.1 (snd_mem_of_mem_listArcs huv)).2
  have hvV : v ∈ G.verts := IsPath.mem_verts hRp (snd_mem_of_mem_listArcs huvR)
  simp only at hu hv
  unfold distSum at hu hv
  have hu' := WithTop.add_ne_top.1 (hu ▸ WithTop.coe_ne_top)
  have hv' := WithTop.add_ne_top.1 (hv ▸ WithTop.coe_ne_top)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hu'.1
  obtain ⟨a', ha'⟩ := WithTop.ne_top_iff_exists.1 hu'.2
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.1 hv'.1
  obtain ⟨b', hb'⟩ := WithTop.ne_top_iff_exists.1 hv'.2
  rw [← ha, ← ha', ← WithTop.coe_add] at hu
  rw [← hb, ← hb', ← WithTop.coe_add] at hv
  have hu2 := WithTop.coe_inj.1 hu
  have hv2 := WithTop.coe_inj.1 hv
  refine ⟨a, b, ha.symm, hb.symm, ?_, hω v hvV⟩
  rcases Finset.mem_union.1 hR with hR' | hR'
  · have ht := ((h𝒯t R hR').1 (u, v) huvR).2
    simp only at ht
    rw [← ha, ← hb, ← WithTop.coe_add] at ht
    have := WithTop.coe_inj.1 ht
    linarith
  · have ht := ((h𝒱t R hR').1 (u, v) huvR).2
    simp only at ht
    rw [← ha', ← hb', ← WithTop.coe_add] at ht
    have := WithTop.coe_inj.1 ht
    linarith

/-- Proof of `lem:monotone`, lines 6102-6104: the level-`c` segments of the paths of `𝒯` are pairwise
disjoint, as these paths are, and they are paths (subpaths, `lem_monotone.levels_subpath`); the same
holds for `𝒱`. `φ` strictly increases along every arc of the union (`lem_monotone.phi_increment`),
which is therefore acyclic. Tacit use of `sec_prelim_digraphs.subpath_wd`: a non-empty level-`c`
segment, given by `lem_monotone.levels_subpath` as a contiguous part of its path ("the vertex set of a
subpath", line 6094), is a path (Lib `isPath_of_infix`). -/
theorem Paper.Proofs.lem_monotone.segments_linkages_acyclic
    (hlev : Paper.Statements.lem_monotone.levels_subpath)
    (hinc : Paper.Statements.lem_monotone.phi_increment)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_monotone.segments_linkages_acyclic := by
  intro V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c
  have hlink : ∀ 𝒳 : Finset (List V), 𝒳 ⊆ 𝒯 ∪ 𝒱 → IsLinkage G 𝒳 →
      IsLinkage G (gdlLevel G ω S T c 𝒳) := by
    intro 𝒳 hsub h𝒳
    refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
    · obtain ⟨R, hR, rfl, hQne⟩ := mem_levelFamily.1 hQ
      exact Paper.Lib.PrelimDigraphs.isPath_of_infix hsw (h𝒳.1 R hR)
        (hlev V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c R (hsub hR) hQne) hQne
    · obtain ⟨R, hR, rfl, -⟩ := mem_levelFamily.1 hQ
      obtain ⟨R', hR', rfl, -⟩ := mem_levelFamily.1 hQ'
      have hRR' : R ≠ R' := fun h => hne (by rw [h])
      have hd := h𝒳.2 hR hR' hRR'
      simp only at hd ⊢
      exact Finset.disjoint_of_subset_left
        (fun x hx => List.mem_toFinset.2 ((levelSeg_sublist _ _ _).subset (List.mem_toFinset.1 hx)))
        (Finset.disjoint_of_subset_right
          (fun x hx => List.mem_toFinset.2 ((levelSeg_sublist _ _ _).subset (List.mem_toFinset.1 hx)))
          hd)
  have hinc' : ∀ e ∈ (linkGraph (gdlLevel G ω S T c 𝒯 ∪ gdlLevel G ω S T c 𝒱)).arcs,
      distFrom G ω S e.1 < distFrom G ω S e.2 := by
    intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_linkGraph_arcs.1 he
    have hQ' : ∃ R ∈ 𝒯 ∪ 𝒱, levelSeg (distSum G ω S T) c R = Q := by
      rcases Finset.mem_union.1 hQ with hQ | hQ
      · obtain ⟨R, hR, hRQ, -⟩ := mem_levelFamily.1 hQ
        exact ⟨R, Finset.mem_union_left _ hR, hRQ⟩
      · obtain ⟨R, hR, hRQ, -⟩ := mem_levelFamily.1 hQ
        exact ⟨R, Finset.mem_union_right _ hR, hRQ⟩
    obtain ⟨R, hR, rfl⟩ := hQ'
    obtain ⟨a, b, ha, hb, hab, hpos⟩ := hinc V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c R hR
      e.1 e.2 (mem_listGraph_arcs.1 heQ).1
    rw [ha, hb]
    exact WithTop.coe_lt_coe.2 (by linarith)
  exact ⟨hlink 𝒯 Finset.subset_union_left h𝒯, hlink 𝒱 Finset.subset_union_right h𝒱, hinc',
    isAcyclic_of_strictMono hinc'⟩

/-- `lem:monotone` (ii): the conjunction of `lem_monotone.levels_subpath` and
`lem_monotone.segments_linkages_acyclic`. -/
theorem Paper.Proofs.lem_monotone.ii (hlev : Paper.Statements.lem_monotone.levels_subpath)
    (hseg : Paper.Statements.lem_monotone.segments_linkages_acyclic) :
    Paper.Statements.lem_monotone.ii := by
  intro V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c
  exact ⟨hlev V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c,
    hseg V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t c⟩

/-! ### `sec:gdl`: the parameters of the geodesic dense lemma -/

/-- `sec:gdl`, lines 6114-6118: by the facts stated after `eq:gamma` (`sec_density.a_integer`:
`a ≥ 2^{11} w₀ L` is an integer; `sec_density.params_pos_int`: `1/ν_θ` is a positive integer and
`ν_θ > 0`) and the closed form `ν = 1/(2^9 L^2 a^2)` (`eq_dense_params.closed_forms`), the parameters
at density `ν_θ` are defined. -/
theorem Paper.Proofs.sec_gdl.params (hai : Paper.Statements.sec_density.a_integer)
    (hpp : Paper.Statements.sec_density.params_pos_int)
    (hcf : Paper.Statements.eq_dense_params.closed_forms) : Paper.Statements.sec_gdl.params := by
  intro w₀ L θ hw hL hθ _
  obtain ⟨⟨n, hn⟩, hge⟩ := hai w₀ L θ hw hL hθ
  obtain ⟨-, ⟨N, hN, hNeq⟩, -, -, -, -, hν, -⟩ := hpp w₀ L θ hw hL hθ
  obtain ⟨-, -, hνcf, -⟩ := hcf w₀ L θ hw hL hθ
  have hw0 : (0 : ℝ) < w₀ := by exact_mod_cast hw
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpos : (0 : ℝ) < 2 ^ 11 * (w₀ : ℝ) * L := by positivity
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) < n := hn ▸ lt_of_lt_of_le hpos hge
    exact_mod_cast this.le
  refine ⟨hge, ⟨n.toNat, ?_⟩, hνcf, ⟨N, hN, hNeq⟩, hν, ⟨N, ?_⟩⟩
  · rw [hn]
    have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg hn0]
    rw [← this]; norm_cast
  · rw [hNeq]; norm_cast

/-- `sec:gdl`, line 6189: since `a` is a positive integer, so are `n_A` and `h_A`. -/
theorem Paper.Proofs.sec_gdl.verify_pos (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.sec_gdl.verify_pos := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨hge, ⟨N, hN⟩, -⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hw0 : (0 : ℝ) < w₀ := by exact_mod_cast hw
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hpos : (0 : ℝ) < 2 ^ 11 * (w₀ : ℝ) * L := by positivity
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := hN ▸ lt_of_lt_of_le hpos hge
    exact_mod_cast this
  have hw0' : 0 < w₀ := by omega
  have hL0' : 0 < L := by omega
  refine ⟨⟨2 ^ 117 * w₀ ^ 2 * L ^ 22 * N ^ 14, ?_, ?_⟩, ⟨2 ^ 151 * w₀ ^ 3 * L ^ 28 * N ^ 18, ?_, ?_⟩⟩
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hw0' _)) (pow_pos hL0' _))
      (pow_pos hNpos _)
  · unfold gdlNA; rw [hN]; push_cast; ring
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hw0' _)) (pow_pos hL0' _))
      (pow_pos hNpos _)
  · unfold gdlHA; rw [hN]; push_cast; ring

/-- `sec:gdl`, line 6190: `h_A ≥ n_A`, as `w₀, L, a ≥ 1`. -/
theorem Paper.Proofs.sec_gdl.verify_hA_ge_nA (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.sec_gdl.verify_hA_ge_nA := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨hge, -⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hw1 : (1 : ℝ) ≤ w₀ := by exact_mod_cast hw
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have ha1 : (1 : ℝ) ≤ densA w₀ L θ := by
    have : (1 : ℝ) ≤ 2 ^ 11 * (w₀ : ℝ) * L := by nlinarith
    linarith
  unfold gdlNA gdlHA
  exact mul4_le_mul4 (pow_le_pow_of_one_le (by norm_num) (by norm_num))
    (pow_le_pow_of_one_le hw1 (by norm_num)) (pow_le_pow_of_one_le hL1 (by norm_num))
    (pow_le_pow_of_one_le ha1 (by norm_num)) (by positivity) (by positivity) (by positivity)
    (by positivity)

/-- `sec:gdl`, line 6125: `n_A` and `h_A` are positive integers with `h_A ≥ n_A`. -/
theorem Paper.Proofs.sec_gdl.nA_hA_pos (hvp : Paper.Statements.sec_gdl.verify_pos)
    (hge : Paper.Statements.sec_gdl.verify_hA_ge_nA) : Paper.Statements.sec_gdl.nA_hA_pos := by
  intro w₀ L θ hw hL hθ hθ1
  exact ⟨(hvp w₀ L θ hw hL hθ hθ1).1, (hvp w₀ L θ hw hL hθ hθ1).2, hge w₀ L θ hw hL hθ hθ1⟩

/-- `sec:gdl`, line 6191: `a ≥ 2^{11} w₀ L ≥ w₀` and `L, a ≥ 1` give `L^2 a^2 ≥ w₀ L`. -/
theorem Paper.Proofs.sec_gdl.verify_L2a2 (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.sec_gdl.verify_L2a2 := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨hge, -⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hw1 : (1 : ℝ) ≤ w₀ := by exact_mod_cast hw
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  set a := densA w₀ L θ
  have haw : (w₀ : ℝ) ≤ a := by nlinarith
  have ha1 : 1 ≤ a := by linarith
  have h1 : (L : ℝ) * w₀ ≤ L * a := by nlinarith
  have hLa : 1 ≤ (L : ℝ) * a := by nlinarith
  have h2 : (L : ℝ) * a ≤ (L * a) * (L * a) := le_mul_of_one_le_right (by linarith) hLa
  nlinarith

/-- `sec:gdl`, line 6192: `4/ν_θ = 2^{11} L^2 a^2 ≥ 2^{11} w₀ L`, and so `a(ν_θ) = 2^{11} L^2 a^2`. -/
theorem Paper.Proofs.sec_gdl.verify_a_nu (hL2 : Paper.Statements.sec_gdl.verify_L2a2)
    (hpar : Paper.Statements.sec_gdl.params) : Paper.Statements.sec_gdl.verify_a_nu := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨hge, -, hνcf, -⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hl := hL2 w₀ L θ hw hL hθ hθ1
  have hw0 : (0 : ℝ) < w₀ := by exact_mod_cast hw
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have ha0 : 0 < densA w₀ L θ := lt_of_lt_of_le (by positivity) hge
  have h4 : 4 / densNu w₀ L θ = 2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 := by
    rw [hνcf]; field_simp; ring
  have hle : 2 ^ 11 * (w₀ : ℝ) * L ≤ 2 ^ 11 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 := by linarith
  refine ⟨h4, hle, ?_⟩
  show max (4 / densNu w₀ L θ) (2 ^ 11 * (w₀ : ℝ) * L) = _
  rw [max_eq_left (h4 ▸ hle), h4]

/-- `sec:gdl`, lines 6193-6195: `n_*(ν_θ)/ν_θ = 2^{42} w₀^2 L^8 (2^{11} L^2 a^2)^6 · 2^9 L^2 a^2 = n_A`,
using the closed form of `n_*` at density `ν_θ` (defined, by `sec_gdl.params`) and
`a(ν_θ) = 2^{11} L^2 a^2` (`sec_gdl.verify_a_nu`). -/
theorem Paper.Proofs.sec_gdl.verify_nstar_nu (hanu : Paper.Statements.sec_gdl.verify_a_nu)
    (hcf : Paper.Statements.eq_dense_params.closed_forms)
    (hpar : Paper.Statements.sec_gdl.params) : Paper.Statements.sec_gdl.verify_nstar_nu := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, hνcf, -, hνδ⟩ := hpar w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, haν⟩ := hanu w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, -, -, hns, -⟩ := hcf w₀ L (densNu w₀ L θ) hw hL hνδ
  have hinv : 1 / densNu w₀ L θ = 2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 := by
    rw [hνcf, one_div_one_div]
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_one_div, hinv, hns, haν]
  · unfold gdlNA; ring

/-- `sec:gdl`, lines 6193-6196: `h_M(ν_θ)/ν_θ = 2^{54} w₀^3 L^{10} (2^{11} L^2 a^2)^8 · 2^9 L^2 a^2 = h_A`. -/
theorem Paper.Proofs.sec_gdl.verify_hM_nu (hanu : Paper.Statements.sec_gdl.verify_a_nu)
    (hcf : Paper.Statements.eq_dense_params.closed_forms)
    (hpar : Paper.Statements.sec_gdl.params) : Paper.Statements.sec_gdl.verify_hM_nu := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, hνcf, -, hνδ⟩ := hpar w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, haν⟩ := hanu w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, -, -, -, hhm, -⟩ := hcf w₀ L (densNu w₀ L θ) hw hL hνδ
  have hinv : 1 / densNu w₀ L θ = 2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 := by
    rw [hνcf, one_div_one_div]
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_one_div, hinv, hhm, haν]
  · unfold gdlHA; ring

/-- `sec:gdl`, line 6198: `n_*(θ) = 2^{42} w₀^2 L^8 a^6 ≤ n_A`, as `w₀, L, a ≥ 1`. -/
theorem Paper.Proofs.sec_gdl.verify_nstar_theta
    (hcf : Paper.Statements.eq_dense_params.closed_forms)
    (hpar : Paper.Statements.sec_gdl.params) : Paper.Statements.sec_gdl.verify_nstar_theta := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨hge, -⟩ := hpar w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, -, -, hns, -⟩ := hcf w₀ L θ hw hL hθ
  have hw1 : (1 : ℝ) ≤ w₀ := by exact_mod_cast hw
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have ha1 : (1 : ℝ) ≤ densA w₀ L θ := by
    have : (1 : ℝ) ≤ 2 ^ 11 * (w₀ : ℝ) * L := by nlinarith
    linarith
  refine ⟨hns, ?_⟩
  unfold gdlNA
  exact mul4_le_mul4 (pow_le_pow_of_one_le (by norm_num) (by norm_num)) le_rfl
    (pow_le_pow_of_one_le hL1 (by norm_num)) (pow_le_pow_of_one_le ha1 (by norm_num))
    (by positivity) (by positivity) (by positivity) (by positivity)

/-- `sec:gdl`, lines 6198-6199: `8 w₀ n_A/ν_θ = 2^{129} w₀^3 L^{24} a^{16} ≤ h_A`, as `w₀, L, a ≥ 1`
(with `1/ν_θ = 2^9 L^2 a^2`, from `sec_gdl.params`). -/
theorem Paper.Proofs.sec_gdl.verify_8w0 (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.sec_gdl.verify_8w0 := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨hge, -, hνcf, -⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hw1 : (1 : ℝ) ≤ w₀ := by exact_mod_cast hw
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have ha1 : (1 : ℝ) ≤ densA w₀ L θ := by
    have : (1 : ℝ) ≤ 2 ^ 11 * (w₀ : ℝ) * L := by nlinarith
    linarith
  have hinv : 1 / densNu w₀ L θ = 2 ^ 9 * (L : ℝ) ^ 2 * densA w₀ L θ ^ 2 := by
    rw [hνcf, one_div_one_div]
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_one_div, hinv]; unfold gdlNA; ring
  · unfold gdlHA
    exact mul4_le_mul4 (pow_le_pow_of_one_le (by norm_num) (by norm_num)) le_rfl
      (pow_le_pow_of_one_le hL1 (by norm_num)) (pow_le_pow_of_one_le ha1 (by norm_num))
      (by positivity) (by positivity) (by positivity) (by positivity)

/-- `eq:gdl-ineq`, lines 6126-6131 and 6199 ("This proves (`eq:gdl-ineq`)"): the four relations, from
the verification steps; `ν_θ ≠ 0` by `sec_gdl.params`. -/
theorem Paper.Proofs.eq_gdl_ineq (hnt : Paper.Statements.sec_gdl.verify_nstar_theta)
    (hnn : Paper.Statements.sec_gdl.verify_nstar_nu) (h8 : Paper.Statements.sec_gdl.verify_8w0)
    (hhm : Paper.Statements.sec_gdl.verify_hM_nu) (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.eq_gdl_ineq := by
  intro w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, -, -, hνδ⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hν0 : densNu w₀ L θ ≠ 0 := ne_of_gt hνδ.1
  obtain ⟨hnt1, hnt2⟩ := hnt w₀ L θ hw hL hθ hθ1
  obtain ⟨hnn1, hnn2⟩ := hnn w₀ L θ hw hL hθ hθ1
  obtain ⟨h81, h82⟩ := h8 w₀ L θ hw hL hθ hθ1
  obtain ⟨hhm1, hhm2⟩ := hhm w₀ L θ hw hL hθ hθ1
  have e1 := hnn1.trans hnn2
  have e2 := hhm1.trans hhm2
  rw [div_eq_iff hν0] at e1 e2
  refine ⟨hnt1.trans_le hnt2, ?_, h81.trans_le h82, ?_⟩
  · rw [e1]; ring
  · rw [e2]; ring

/-! ### `sec:gdl`: the steps of the proof of the geodesic dense lemma -/

set_option maxRecDepth 10000 in
/-- Proof of `thm:gdl`, lines 6171-6176: from `ν r h < e ≤ r_c h_c` with `r_c ≤ r = n_A`, `h_c ≤ h`
and `h ≥ h_A`, by `eq:gdl-ineq` (second and fourth relation): `r_c > ν r = n_*(ν)`,
`h_c > ν h ≥ h_M(ν)`, `e/(r_c h_c) > ν`. Positivity of `n_A`, `h_A` (`sec_gdl.nA_hA_pos`) and of `ν`
(`sec_gdl.params`) is used. -/
theorem Paper.Proofs.thm_gdl.case2_ineq (hineq : Paper.Statements.eq_gdl_ineq)
    (hpos : Paper.Statements.sec_gdl.nA_hA_pos) (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.thm_gdl.case2_ineq := by
  intro w₀ L θ hw hL hθ hθ1 h rc hc e hh hrc hhc he1 he2
  obtain ⟨-, hnn, -, hhm⟩ := hineq w₀ L θ hw hL hθ hθ1
  obtain ⟨⟨NA, hNA, hNAeq⟩, ⟨HA, hHA, hHAeq⟩, -⟩ := hpos w₀ L θ hw hL hθ hθ1
  obtain ⟨-, -, -, -, hνδ⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hν : 0 < densNu w₀ L θ := hνδ.1
  have hnA : 0 < gdlNA w₀ L θ := by rw [hNAeq]; exact_mod_cast hNA
  have hhA : 0 < gdlHA w₀ L θ := by rw [hHAeq]; exact_mod_cast hHA
  have hh0 : (0 : ℝ) < h := lt_of_lt_of_le hhA hh
  have he2' : (e : ℝ) ≤ rc * hc := by exact_mod_cast he2
  have hhc' : (hc : ℝ) ≤ h := by exact_mod_cast hhc
  have hrc0 : (0 : ℝ) ≤ rc := Nat.cast_nonneg _
  have hhc0 : (0 : ℝ) ≤ hc := Nat.cast_nonneg _
  refine ⟨?_, hnn, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : (rc : ℝ) * hc ≤ rc * h := mul_le_mul_of_nonneg_left hhc' hrc0
    have h2 : (rc : ℝ) * h ≤ densNu w₀ L θ * gdlNA w₀ L θ * h :=
      mul_le_mul_of_nonneg_right hcon hh0.le
    linarith
  · by_contra hcon
    push Not at hcon
    have h1 : (rc : ℝ) * hc ≤ gdlNA w₀ L θ * hc := mul_le_mul_of_nonneg_right hrc hhc0
    have h2 : gdlNA w₀ L θ * (hc : ℝ) ≤ gdlNA w₀ L θ * (densNu w₀ L θ * h) :=
      mul_le_mul_of_nonneg_left hcon hnA.le
    linarith
  · rw [← hhm]; exact mul_le_mul_of_nonneg_left hh hν.le
  · have hprod : (rc : ℝ) * hc ≤ gdlNA w₀ L θ * h := mul_le_mul hrc hhc' hhc0 hnA.le
    have hepos : 0 < (e : ℝ) := lt_of_le_of_lt (by positivity) he1
    have hrchc : 0 < (rc : ℝ) * hc := lt_of_lt_of_le hepos he2'
    rw [lt_div_iff₀ hrchc]
    have := mul_le_mul_of_nonneg_left hprod hν.le
    linarith

/-- Proof of `thm:gdl`, lines 6148-6151: `𝒯'` consists of the `n_A` rows that meet the most columns
(such a set exists, as `n_A` is a positive integer at most `|𝒯|`, `sec_gdl.nA_hA_pos`), and for every
such choice, by `obs:dens-rows`, at least `(n_A/|𝒯|) θ |𝒯||𝒱| = θ n_A |𝒱|` pairs in `𝒯' × 𝒱`
meet. -/
theorem Paper.Proofs.thm_gdl.rows (hdr : Paper.Statements.obs_dens_rows)
    (hpos : Paper.Statements.sec_gdl.nA_hA_pos) : Paper.Statements.thm_gdl.rows := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hn hh hmeet
  obtain ⟨⟨N, hN, hNeq⟩, -, -⟩ := hpos w₀ L θ hw hL hθ hθ1
  have hNle : N ≤ 𝒯.card := by rw [hNeq] at hn; exact_mod_cast hn
  obtain ⟨𝒯₀, hsub, hcard, htop⟩ := exists_top_subset 𝒯 (colDeg 𝒱) N hNle
  refine ⟨N, hNeq.symm, ⟨𝒯₀, hsub, hcard, htop⟩, fun 𝒯' htr => ?_⟩
  have hd := hdr V G 𝒯 𝒱 𝒯' N h𝒯 h𝒱 hN hNle htr
  have hT0 : (0 : ℝ) < 𝒯.card := by exact_mod_cast (lt_of_lt_of_le hN hNle)
  rw [hNeq]
  calc θ * (N : ℝ) * 𝒱.card = (N : ℝ) / 𝒯.card * (θ * 𝒯.card * 𝒱.card) := by
        field_simp
    _ ≤ (N : ℝ) / 𝒯.card * (meetPairs 𝒯 𝒱).card :=
        mul_le_mul_of_nonneg_left hmeet (by positivity)
    _ ≤ _ := hd

/-- Proof of `thm:gdl`, lines 6152-6154: the rank time `t` is strictly order-preserving on
`X = V(𝒯' ∪ 𝒱)`, so it has the same levels as `Φ` there, and it is monotone in `Φ`; by `lem:monotone`
(i) (applied to `𝒯' ⊆ 𝒯` and `𝒱`), it is non-decreasing along the rows and non-increasing along the
columns. -/
theorem Paper.Proofs.thm_gdl.time (hi : Paper.Statements.lem_monotone.i) :
    Paper.Statements.thm_gdl.time := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub
  classical
  obtain ⟨hmonT, hmonV⟩ := hi V G ω S T 𝒯' 𝒱 hω hS hT (IsLinkage.subset h𝒯 hsub)
    (fun R hR => h𝒯t R (hsub hR)) h𝒱 h𝒱t
  have hmono : ∀ u v, distSum G ω S T u ≤ distSum G ω S T v →
      gdlTime G ω S T 𝒯' 𝒱 u ≤ gdlTime G ω S T 𝒯' 𝒱 v := by
    intro u v huv
    unfold gdlTime rankTime
    apply Nat.cast_le.2
    apply Finset.card_le_card
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, lt_of_lt_of_le hy.2 huv⟩
  have hstrict : ∀ u v, u ∈ linkVerts (𝒯' ∪ 𝒱) → distSum G ω S T u < distSum G ω S T v →
      gdlTime G ω S T 𝒯' 𝒱 u < gdlTime G ω S T 𝒯' 𝒱 v := by
    intro u v hu huv
    unfold gdlTime rankTime
    apply Nat.cast_lt.2
    apply Finset.card_lt_card
    refine ⟨fun y hy => ?_, fun hsub' => ?_⟩
    · rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, lt_trans hy.2 huv⟩
    · have : distSum G ω S T u ∈ ((linkVerts (𝒯' ∪ 𝒱)).image (distSum G ω S T)).filter
          (fun y => y < distSum G ω S T v) :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hu, huv⟩
      exact lt_irrefl _ (Finset.mem_filter.1 (hsub' this)).2
  refine ⟨fun u hu v hv => ⟨fun heq => ?_, fun heq => ?_⟩, fun R hR x y hxy => ?_,
    fun C hC x y hxy => ?_⟩
  · rcases lt_trichotomy (distSum G ω S T u) (distSum G ω S T v) with h | h | h
    · exact absurd heq (ne_of_lt (hstrict u v hu h))
    · exact h
    · exact absurd heq (ne_of_gt (hstrict v u hv h))
  · unfold gdlTime rankTime; rw [heq]
  · exact hmono x y (hmonT R hR x y hxy)
  · exact hmono y x (hmonV C hC x y hxy)

/-- Proof of `thm:gdl`, lines 6156-6162 (first case): the hypotheses of `thm:density` at
`(w₀, L, θ)` with `ξ = 0` for the rows `𝒯'`, the columns `𝒱` and the time `t`: (G1) by
`thm_gdl.time`; (G2) is the case hypothesis; (G3), second alternative with `X_i = ∅`: the vertices of
time at most `i` form a suffix of each column (`obs:prefix` (iii), as `t` is non-increasing along the
columns by `thm_gdl.time`); (G4) by `eq:gdl-ineq` (first and third relation) and `|𝒱| ≥ h_A`; (G5) by
the choice of `𝒯'`. -/
theorem Paper.Proofs.thm_gdl.case1 (hden : Paper.Statements.thm_density)
    (htime : Paper.Statements.thm_gdl.time) (hpre : Paper.Statements.obs_prefix.iii)
    (hineq : Paper.Statements.eq_gdl_ineq) : Paper.Statements.thm_gdl.case1 := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hn hh hmeet hsub hcard
    hmeet' hPi
  obtain ⟨-, hTnd, hVni⟩ := htime w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub
  obtain ⟨hns, -, h8, -⟩ := hineq w₀ L θ hw hL hθ hθ1
  apply hden w₀ L θ 0 hw hL hθ le_rfl V G 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱)
    (IsLinkage.subset h𝒯 hsub) h𝒱 hTnd
  · intro i; rw [hcard]; exact hPi i
  · right
    intro i
    refine ⟨∅, by simp, fun Q hQ _ => ?_⟩
    exact ((hpre V G Q ℤ (gdlTime G ω S T 𝒯' 𝒱) i (h𝒱.1 Q hQ)).2 (hVni Q hQ)).2
  · refine ⟨by rw [hcard]; exact hns, ?_⟩
    rw [hcard, zero_mul, add_zero, ← mul_assoc]
    exact h8.trans hh
  · rw [hcard]; exact hmeet'

set_option maxRecDepth 10000 in
/-- Proof of `thm:gdl`, lines 6164-6167: if `|Π({i})| > ν n_A |𝒱| ≥ 0` (`ν > 0` by `sec_gdl.params`),
there is a hit of time `i`; it lies on a row, which starts in `S`, and on a column, which ends in `T`,
so the prefix of the row and the suffix of the column show that `φ` and `ψ` are finite there; as `t`
has the same levels as `Φ` on `X` (`thm_gdl.time`), `Φ` takes one real value `c` at the vertices of
time `i`. The prefix of the row and the suffix of the column are paths of `G` by
`sec_prelim_digraphs.subpath_wd` (tacit use: "so `G` has a path from `S` to this hit and a path from
this hit to `T`"). -/
theorem Paper.Proofs.thm_gdl.case2_finite (htime : Paper.Statements.thm_gdl.time)
    (hpar : Paper.Statements.sec_gdl.params)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) : Paper.Statements.thm_gdl.case2_finite := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub hcard i hi
  obtain ⟨hlev, -, -⟩ := htime w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub
  obtain ⟨-, -, -, -, hνδ⟩ := hpar w₀ L θ hw hL hθ hθ1
  have hpos : (0 : ℝ) ≤ densNu w₀ L θ * gdlNA w₀ L θ * 𝒱.card := by
    rw [← hcard]; have := hνδ.1.le; positivity
  have hne : (hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (lt_of_le_of_lt hpos hi)
  obtain ⟨⟨R, C⟩, hRC⟩ := hne
  unfold hitPairs at hRC
  simp only [Finset.mem_filter, Finset.mem_product, Set.mem_singleton_iff] at hRC
  obtain ⟨⟨hR, hC⟩, v, hvR, hvC, hvt⟩ := hRC
  obtain ⟨-, s, hs, hRs⟩ := h𝒯t R (hsub hR)
  obtain ⟨-, t', ht', hCt⟩ := h𝒱t C hC
  have hRp := h𝒯.1 R (hsub hR)
  have hCp := h𝒱.1 C hC
  obtain ⟨hp1, hp1s, hp1v⟩ := prefix_props hsw hRp hRs hvR
  obtain ⟨hp2, hp2v, hp2t⟩ := suffix_props hsw hCp hCt hvC
  have hφ : distFrom G ω S v ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (distFrom_le hp1 ⟨s, hs, hp1s⟩ hp1v)
  have hψ : distTo G ω v T ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (distTo_le hp2 hp2v ⟨t', ht', hp2t⟩)
  refine ⟨⟨R, hR, C, hC, v, hvR, hvC, hvt, hφ, hψ⟩, ?_⟩
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 (WithTop.add_ne_top.2 ⟨hφ, hψ⟩)
  refine ⟨c, fun v' hv' hv't => ?_⟩
  have hvX : v ∈ linkVerts (𝒯' ∪ 𝒱) := mem_linkVerts.2 ⟨R, Finset.mem_union_left _ hR, hvR⟩
  rw [(hlev v' hv' v hvX).1 (hv't.trans hvt.symm)]
  exact hc.symm

/-- Proof of `thm:gdl`, lines 6168-6169: by `lem:monotone` (ii) (applied to `𝒯' ⊆ 𝒯` and `𝒱`), the
level-`c` segments form linkages `𝒯_c`, `𝒱_c` with an acyclic union; `r_c ≤ r` and `h_c ≤ h` as each
segment comes from a path. -/
theorem Paper.Proofs.thm_gdl.case2_levels (hii : Paper.Statements.lem_monotone.ii) :
    Paper.Statements.thm_gdl.case2_levels := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c
  obtain ⟨-, hl1, hl2, -, hac⟩ := hii V G ω S T 𝒯' 𝒱 hω hS hT (IsLinkage.subset h𝒯 hsub)
    (fun R hR => h𝒯t R (hsub hR)) h𝒱 h𝒱t c
  classical
  refine ⟨hl1, hl2, hac, ?_, ?_⟩
  · unfold gdlLevel levelFamily
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  · unfold gdlLevel levelFamily
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le

/-- Proof of `thm:gdl`, lines 6170-6171: a pair `(R, C)` with a hit `v` of time `i` (so `Φ(v) = c`)
is replaced by the pair of its level-`c` segments, which meet at `v`; distinct pairs give distinct
pairs of segments, as segments of distinct paths of a linkage are disjoint and non-empty. Hence
`e ≤ |{meeting pairs in 𝒯_c × 𝒱_c}| ≤ r_c h_c`. -/
theorem Paper.Proofs.thm_gdl.case2_pairs : Paper.Statements.thm_gdl.case2_pairs := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub i c hc
  classical
  have hT'l := IsLinkage.subset h𝒯 hsub
  have hseg : ∀ pq ∈ hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}, pq.1 ∈ 𝒯' ∧ pq.2 ∈ 𝒱 ∧
      ∃ v, v ∈ levelSeg (distSum G ω S T) c pq.1 ∧ v ∈ levelSeg (distSum G ω S T) c pq.2 := by
    intro pq hpq
    unfold hitPairs at hpq
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_singleton_iff] at hpq
    obtain ⟨⟨hR, hC⟩, v, hvR, hvC, hvt⟩ := hpq
    have hvX : v ∈ linkVerts (𝒯' ∪ 𝒱) := mem_linkVerts.2 ⟨pq.1, Finset.mem_union_left _ hR, hvR⟩
    have hΦ := hc v hvX hvt
    exact ⟨hR, hC, v, mem_levelSeg.2 ⟨hvR, hΦ⟩, mem_levelSeg.2 ⟨hvC, hΦ⟩⟩
  have key : (hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card ≤
      (meetPairs (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱)).card := by
    apply Finset.card_le_card_of_injOn
      (fun pq => (levelSeg (distSum G ω S T) c pq.1, levelSeg (distSum G ω S T) c pq.2))
    · intro pq hpq
      obtain ⟨hR, hC, v, hv1, hv2⟩ := hseg pq hpq
      have hne1 : levelSeg (distSum G ω S T) c pq.1 ≠ [] := List.ne_nil_of_mem hv1
      have hne2 : levelSeg (distSum G ω S T) c pq.2 ≠ [] := List.ne_nil_of_mem hv2
      simp only [Finset.mem_coe, meetPairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨mem_levelFamily.2 ⟨pq.1, hR, rfl, hne1⟩, mem_levelFamily.2 ⟨pq.2, hC, rfl, hne2⟩⟩,
        v, hv1, hv2⟩
    · intro pq hpq pq' hpq' heq
      obtain ⟨hR, hC, v, hv1, hv2⟩ := hseg pq (Finset.mem_coe.1 hpq)
      obtain ⟨hR', hC', -, -, -⟩ := hseg pq' (Finset.mem_coe.1 hpq')
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (eq_of_levelSeg_eq hT'l hR hR' (List.ne_nil_of_mem hv1) heq.1)
        (eq_of_levelSeg_eq h𝒱 hC hC' (List.ne_nil_of_mem hv2) heq.2)
  refine ⟨key, key.trans ?_⟩
  unfold meetPairs
  exact (Finset.card_filter_le _ _).trans (Finset.card_product _ _).le

/-- Proof of `thm:gdl`, lines 6177-6179: `cor:acyclic` at density `ν = ν_θ` (defined, `1/ν` an
integer, by `sec_gdl.params`) applies to the linkages `𝒯_c`, `𝒱_c` with acyclic union
(`thm_gdl.case2_levels`), as `|𝒯_c| > n_*(ν)`, `|𝒱_c| > h_M(ν)` and
`ν |𝒯_c||𝒱_c| < e ≤ |{meeting pairs}|`. -/
theorem Paper.Proofs.thm_gdl.case2_acyclic (hcor : Paper.Statements.cor_acyclic)
    (hlev : Paper.Statements.thm_gdl.case2_levels) (hpar : Paper.Statements.sec_gdl.params) :
    Paper.Statements.thm_gdl.case2_acyclic := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c e he hr hh hν
  obtain ⟨hl1, hl2, hac, -, -⟩ :=
    hlev w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c
  obtain ⟨-, -, -, -, hνδ⟩ := hpar w₀ L θ hw hL hθ hθ1
  apply hcor w₀ L (densNu w₀ L θ) hw hL hνδ V G _ _ hl1 hl2 hac hr.le hh.le
  have hν0 := hνδ.1
  have hprod : (0 : ℝ) < ((gdlLevel G ω S T c 𝒯').card : ℝ) * (gdlLevel G ω S T c 𝒱).card := by
    by_contra hle
    push Not at hle
    have : (e : ℝ) / (((gdlLevel G ω S T c 𝒯').card : ℝ) * (gdlLevel G ω S T c 𝒱).card) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    linarith
  rw [lt_div_iff₀ hprod] at hν
  have : (e : ℝ) ≤ (meetPairs (gdlLevel G ω S T c 𝒯') (gdlLevel G ω S T c 𝒱)).card := by
    exact_mod_cast he
  linarith

/-- Proof of `thm:gdl`, lines 6180-6181: every vertex of the path of well-linked sets lies in
`D(𝒯_c ∪ 𝒱_c)`, whose vertices are vertices of level-`c` segments, so it has `Φ = c`; the vertices
with `Φ = c` of a path are those of its level-`c` segment (definition); hence the vertices of a path
outside its segment lie outside the path of well-linked sets. -/
theorem Paper.Proofs.thm_gdl.case2_outside : Paper.Statements.thm_gdl.case2_outside := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c p hp
  have h1 : ∀ v ∈ (p.part 1 (L - 2 + 1)).verts, distSum G ω S T v = ((c : ℝ) : WithTop ℝ) := by
    intro v hv
    have hvF := IsWLPath.part_verts_subset hp hv
    obtain ⟨Q, hQ, hvQ⟩ := exists_mem_of_mem_linkGraph_verts hvF
    rcases Finset.mem_union.1 hQ with hQ | hQ
    · obtain ⟨R, -, rfl, -⟩ := mem_levelFamily.1 hQ
      exact (mem_levelSeg.1 hvQ).2
    · obtain ⟨R, -, rfl, -⟩ := mem_levelFamily.1 hQ
      exact (mem_levelSeg.1 hvQ).2
  refine ⟨h1, fun R _ v => mem_levelSeg.symm, fun R _ v hvR hvseg hvp => ?_⟩
  exact hvseg (mem_levelSeg.2 ⟨hvR, h1 v hvp⟩)

/-- Proof of `thm:gdl`, lines 6181-6182 (first clause): extending each level-`c` segment to its path
(the extended paths of each linkage are disjoint, each segment is a subpath of its path by
`lem:monotone` (ii), and the added vertices lie outside the path of well-linked sets by
`thm_gdl.case2_outside`) preserves (D1)-(D3) by `rem:dense-D` (b); the extended paths are the paths of
`𝒴` (resp. `𝒵`) that have a level-`c` segment. -/
theorem Paper.Proofs.thm_gdl.case2_extend_segments
    (hext : Paper.Statements.item_dense_extension) (hout : Paper.Statements.thm_gdl.case2_outside)
    (hii : Paper.Statements.lem_monotone.ii) : Paper.Statements.thm_gdl.case2_extend_segments := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c p hp
  have hT'l := IsLinkage.subset h𝒯 hsub
  have hT't : ∀ R ∈ 𝒯', IsPhiTightPath G ω S R ∧ ∃ s ∈ S, StartsAt R s :=
    fun R hR => h𝒯t R (hsub hR)
  obtain ⟨hinf, hl1, hl2, -, -⟩ := hii V G ω S T 𝒯' 𝒱 hω hS hT hT'l hT't h𝒱 h𝒱t c
  obtain ⟨-, -, hout3⟩ :=
    hout w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c p hp
  have props : ∀ 𝒳 : Finset (List V), 𝒳 ⊆ 𝒯' ∪ 𝒱 → IsLinkage G 𝒳 →
      (∀ Q ∈ gdlLevel G ω S T c 𝒳, IsPath G (segExt (distSum G ω S T) c 𝒳 Q)) ∧
      (∀ Q ∈ gdlLevel G ω S T c 𝒳, ∀ Q' ∈ gdlLevel G ω S T c 𝒳, Q ≠ Q' →
        Disjoint (segExt (distSum G ω S T) c 𝒳 Q).toFinset
          (segExt (distSum G ω S T) c 𝒳 Q').toFinset) ∧
      (∀ Q ∈ gdlLevel G ω S T c 𝒳, Q <:+: segExt (distSum G ω S T) c 𝒳 Q) ∧
      (∀ Q ∈ gdlLevel G ω S T c 𝒳, ∀ v ∈ segExt (distSum G ω S T) c 𝒳 Q, v ∉ Q →
        v ∉ (p.part 1 (L - 2 + 1)).verts) := by
    intro 𝒳 h𝒳s h𝒳
    refine ⟨fun Q hQ => h𝒳.1 _ (segExt_spec hQ).1, fun Q hQ Q' hQ' hne => ?_, fun Q hQ => ?_,
      fun Q hQ v hv hvQ => ?_⟩
    · apply h𝒳.2 (segExt_spec hQ).1 (segExt_spec hQ').1
      intro heq
      apply hne
      rw [← (segExt_spec hQ).2, ← (segExt_spec hQ').2, heq]
    · obtain ⟨h1, h2⟩ := segExt_spec hQ
      obtain ⟨-, -, -, hQne⟩ := mem_levelFamily.1 hQ
      have hne : levelSeg (distSum G ω S T) c (segExt (distSum G ω S T) c 𝒳 Q) ≠ [] := by
        rw [h2]; exact hQne
      have := hinf _ (h𝒳s h1) hne
      rwa [h2] at this
    · obtain ⟨h1, h2⟩ := segExt_spec hQ
      exact hout3 _ (h𝒳s h1) v hv (by rw [h2]; exact hvQ)
  obtain ⟨pT1, pT2, pT3, pT4⟩ := props 𝒯' Finset.subset_union_left hT'l
  obtain ⟨pV1, pV2, pV3, pV4⟩ := props 𝒱 Finset.subset_union_right h𝒱
  have eT : (gdlLevel G ω S T c 𝒯').image (segExt (distSum G ω S T) c 𝒯') =
      gdlLevelPaths G ω S T c 𝒯' := image_segExt hT'l
  have eV : (gdlLevel G ω S T c 𝒱).image (segExt (distSum G ω S T) c 𝒱) =
      gdlLevelPaths G ω S T c 𝒱 := image_segExt h𝒱
  constructor
  · rintro ⟨d1, d2, d3⟩
    obtain ⟨e1, e2, e3⟩ := hext V _ G G p w₀ 1 (L - 2 + 1) (gdlLevel G ω S T c 𝒯')
      (gdlLevel G ω S T c 𝒱) (segExt (distSum G ω S T) c 𝒯') (segExt (distSum G ω S T) c 𝒱) hp
      hl1 hl2 pT1 pV1 pT2 pV2 pT3 pV3 pT4 pV4
    rw [eT] at e1 e2
    rw [eV] at e3
    exact ⟨e1 d1, e2 d2, e3 d3⟩
  · rintro ⟨d1, d2, d3⟩
    obtain ⟨e1, e2, e3⟩ := hext V _ G G p w₀ 1 (L - 2 + 1) (gdlLevel G ω S T c 𝒱)
      (gdlLevel G ω S T c 𝒯') (segExt (distSum G ω S T) c 𝒱) (segExt (distSum G ω S T) c 𝒯') hp
      hl2 hl1 pV1 pT1 pV2 pT2 pV3 pT3 pV4 pT4
    rw [eV] at e1 e2
    rw [eT] at e3
    exact ⟨e1 d1, e2 d2, e3 d3⟩

/-- Proof of `thm:gdl`, line 6182 (second clause): by `rem:dense-D` (a), a path of well-linked sets
entered along the paths of `𝒴` that have a level-`c` segment and missed by those of `𝒵` is entered
along `𝒴` and missed by `𝒵` (these are linkages containing the former ones). -/
theorem Paper.Proofs.thm_gdl.case2_extend (hsup : Paper.Statements.item_dense_superset) :
    Paper.Statements.thm_gdl.case2_extend := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c p hp
  have hT'l := IsLinkage.subset h𝒯 hsub
  have hs1 : gdlLevelPaths G ω S T c 𝒯' ⊆ 𝒯' := Finset.filter_subset _ _
  have hs2 : gdlLevelPaths G ω S T c 𝒱 ⊆ 𝒱 := Finset.filter_subset _ _
  exact ⟨fun h => hsup V _ G p w₀ 1 (L - 2 + 1) _ 𝒯' _ 𝒱 hp (IsLinkage.subset hT'l hs1) hT'l hs1
      (IsLinkage.subset h𝒱 hs2) h𝒱 hs2 h,
    fun h => hsup V _ G p w₀ 1 (L - 2 + 1) _ 𝒱 _ 𝒯' hp (IsLinkage.subset h𝒱 hs2) h𝒱 hs2
      (IsLinkage.subset hT'l hs1) hT'l hs1 h⟩

/-- Proof of `thm:gdl`, line 6184 (second case): `D(𝒯_c ∪ 𝒱_c) ⊆ D(𝒯' ∪ 𝒱)`, as each segment is a
subpath of its path (`lem:monotone` (ii)), and a path of well-linked sets in a subgraph is one in the
larger digraph (`obs:wl-basic` (iii)). Tacit use of `sec_prelim_digraphs.subpath_wd`: the vertices and
arcs of a subpath are vertices and arcs of its path (Lib `listGraph_isSubgraph_of_infix_path`). -/
theorem Paper.Proofs.thm_gdl.case2_sub (hwl : Paper.Statements.obs_wl_basic.iii)
    (hii : Paper.Statements.lem_monotone.ii)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) : Paper.Statements.thm_gdl.case2_sub := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c hhe
  obtain ⟨p, hp, hem⟩ := hhe
  obtain ⟨hinf, -⟩ := hii V G ω S T 𝒯' 𝒱 hω hS hT (IsLinkage.subset h𝒯 hsub)
    (fun R hR => h𝒯t R (hsub hR)) h𝒱 h𝒱t c
  have hsg : (linkGraph (gdlLevel G ω S T c 𝒯' ∪ gdlLevel G ω S T c 𝒱)).IsSubgraph
      (linkGraph (𝒯' ∪ 𝒱)) := by
    apply Paper.Lib.biUnion_isSubgraph
    intro Q hQ
    have hQ' : ∃ R ∈ 𝒯' ∪ 𝒱, levelSeg (distSum G ω S T) c R = Q ∧ Q ≠ [] := by
      rcases Finset.mem_union.1 hQ with hQ | hQ
      · obtain ⟨R, hR, hRQ, hne⟩ := mem_levelFamily.1 hQ
        exact ⟨R, Finset.mem_union_left _ hR, hRQ, hne⟩
      · obtain ⟨R, hR, hRQ, hne⟩ := mem_levelFamily.1 hQ
        exact ⟨R, Finset.mem_union_right _ hR, hRQ, hne⟩
    obtain ⟨R, hR, rfl, hne⟩ := hQ'
    have hRp : IsPath G R :=
      (Finset.mem_union.1 hR).elim ((IsLinkage.subset h𝒯 hsub).1 R) (h𝒱.1 R)
    exact IsSubgraph.trans
      (Paper.Lib.PrelimDigraphs.listGraph_isSubgraph_of_infix_path hsw hRp (hinf R hR hne) hne)
      (listGraph_isSubgraph_linkGraph hR)
  exact ⟨p, (hwl V _ _ p w₀ 1 (L - 2 + 1) hsg).1 hp, hem⟩

/-- Proof of `thm:gdl`, line 6185: by `rem:dense-D` (a) ("In particular" clause), the path lies in
`D(𝒯 ∪ 𝒱)` and is entered along one of `𝒯`, `𝒱` and missed by the other. -/
theorem Paper.Proofs.thm_gdl.conclude (hsup : Paper.Statements.item_dense_superset.sub) :
    Paper.Statements.thm_gdl.conclude := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub hhe
  obtain ⟨p, hp, hem⟩ := hhe
  obtain ⟨hp', hem'⟩ := hsup V G 𝒯 𝒯' 𝒱 p w₀ 1 (L - 2 + 1) h𝒯 h𝒱 hsub hp hem
  exact ⟨p, hp', hem'⟩

set_option maxRecDepth 10000 in
/-- `thm:gdl` (Geodesic dense lemma), lines 6147-6186: the rows `𝒯'` (`thm_gdl.rows`); first case
(`thm_gdl.case1`); second case: a real level `c` (`thm_gdl.case2_finite`), the linkages `𝒯_c`, `𝒱_c`
(`thm_gdl.case2_levels`), the pairs of segments (`thm_gdl.case2_pairs`), the inequalities
(`thm_gdl.case2_ineq`), `cor:acyclic` inside the level (`thm_gdl.case2_acyclic`), the extension of the
segments (`thm_gdl.case2_extend_segments`, `thm_gdl.case2_extend`) and `D(𝒯_c ∪ 𝒱_c) ⊆ D(𝒯' ∪ 𝒱)`
(`thm_gdl.case2_sub`); in both cases, the conclusion for `𝒯` (`thm_gdl.conclude`). -/
theorem Paper.Proofs.thm_gdl (hrows : Paper.Statements.thm_gdl.rows)
    (hcase1 : Paper.Statements.thm_gdl.case1) (hfin : Paper.Statements.thm_gdl.case2_finite)
    (hlev : Paper.Statements.thm_gdl.case2_levels) (hpairs : Paper.Statements.thm_gdl.case2_pairs)
    (hineq : Paper.Statements.thm_gdl.case2_ineq) (hacyc : Paper.Statements.thm_gdl.case2_acyclic)
    (hextS : Paper.Statements.thm_gdl.case2_extend_segments)
    (hext : Paper.Statements.thm_gdl.case2_extend) (hsub2 : Paper.Statements.thm_gdl.case2_sub)
    (hconc : Paper.Statements.thm_gdl.conclude) : Paper.Statements.thm_gdl := by
  intro w₀ L θ hw hL hθ hθ1 V _ G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hn hh hmeet
  obtain ⟨n, hn', ⟨𝒯', htr⟩, hall⟩ :=
    hrows w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hn hh hmeet
  have hmeet' := hall 𝒯' htr
  obtain ⟨hsub, hcard, -⟩ := htr
  have hcardR : (𝒯'.card : ℝ) = gdlNA w₀ L θ := by rw [hcard, hn']
  apply hconc w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub
  by_cases hcase : ∀ i : ℤ, ((hitPairs 𝒯' 𝒱 (gdlTime G ω S T 𝒯' 𝒱) {i}).card : ℝ) ≤
      densNu w₀ L θ * gdlNA w₀ L θ * 𝒱.card
  · exact hcase1 w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hn hh hmeet hsub
      hcardR hmeet' hcase
  · push Not at hcase
    obtain ⟨i, hi⟩ := hcase
    obtain ⟨-, c, hc⟩ :=
      hfin w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub hcardR i hi
    obtain ⟨hp1, hp2⟩ :=
      hpairs w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub i c hc
    obtain ⟨-, -, -, hrc, hhc⟩ :=
      hlev w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c
    have hrcR : ((gdlLevel G ω S T c 𝒯').card : ℝ) ≤ gdlNA w₀ L θ := by
      rw [← hcardR]; exact_mod_cast hrc
    obtain ⟨i1, i2, i3, i4, i5⟩ := hineq w₀ L θ hw hL hθ hθ1 𝒱.card (gdlLevel G ω S T c 𝒯').card
      (gdlLevel G ω S T c 𝒱).card _ hh hrcR hhc hi hp2
    have hr : densNStar w₀ L (densNu w₀ L θ) < (gdlLevel G ω S T c 𝒯').card := by
      rw [← i2]; exact i1
    have hh' : densHM w₀ L (densNu w₀ L θ) < (gdlLevel G ω S T c 𝒱).card := lt_of_le_of_lt i4 i3
    obtain ⟨p, hp, hem⟩ := hacyc w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t
      hsub c _ hp1 hr hh' i5
    apply hsub2 w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c
    obtain ⟨x1, x2⟩ :=
      hextS w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c p hp
    obtain ⟨y1, y2⟩ :=
      hext w₀ L θ hw hL hθ hθ1 V G ω S T 𝒯 𝒱 𝒯' hω hS hT h𝒯 h𝒯t h𝒱 h𝒱t hsub c p hp
    refine ⟨p, hp, ?_⟩
    rcases hem with h | h
    · exact Or.inl (y1 (x1 h))
    · exact Or.inr (y2 (x2 h))

/-- Section 9, line 5913: `thm:gdl` applies to two co-geodesic linkages `𝒯` (shortest `S₁`-`T₁`-paths)
and `𝒱` (shortest `S₂`-`T₂`-paths): with `S = S₁`, `T = T₂`, the paths of `𝒯` are `φ`-tight and
those of `𝒱` are `ψ`-tight by `lem:shortest` (i). -/
theorem Paper.Proofs.sec_geo.gdl_applies_cogeodesic (hgdl : Paper.Statements.thm_gdl)
    (hsi : Paper.Statements.lem_shortest.i) : Paper.Statements.sec_geo.gdl_applies_cogeodesic := by
  intro w₀ L θ hw hL hθ hθ1 V _ G S₁ T₁ S₂ T₂ 𝒯 𝒱 hco hn hh hmeet
  obtain ⟨hsets, ω, hω, hlk⟩ := hco
  have hS₁ : S₁ ⊆ G.verts := (hsets 0).1
  have hT₁ : T₁ ⊆ G.verts := (hsets 0).2
  have hS₂ : S₂ ⊆ G.verts := (hsets 1).1
  have hT₂ : T₂ ⊆ G.verts := (hsets 1).2
  have h𝒯 : IsLinkage G 𝒯 := (hlk 0).1
  have h𝒱 : IsLinkage G 𝒱 := (hlk 1).1
  have h𝒯s : ∀ Q ∈ 𝒯, IsShortestST G ω S₁ T₁ Q := (hlk 0).2
  have h𝒱s : ∀ Q ∈ 𝒱, IsShortestST G ω S₂ T₂ Q := (hlk 1).2
  apply hgdl w₀ L θ hw hL hθ hθ1 V G ω S₁ T₂ 𝒯 𝒱 hω hS₁ hT₂ h𝒯 ?_ h𝒱 ?_ hn hh hmeet
  · intro R hR
    obtain ⟨hRp, ⟨hs, -⟩, -⟩ := h𝒯s R hR
    refine ⟨fun e he => (hsi V G ω S₁ T₁ 𝒯 hω hS₁ hT₁ h𝒯s e ?_).1, hs⟩
    exact mem_linkGraph_arcs.2 ⟨R, hR, mem_listGraph_arcs.2 ⟨he, IsWalk.fst_ne_snd hRp.1 he⟩⟩
  · intro R hR
    obtain ⟨hRp, ⟨-, ht⟩, -⟩ := h𝒱s R hR
    refine ⟨fun e he => (hsi V G ω S₂ T₂ 𝒱 hω hS₂ hT₂ h𝒱s e ?_).2, ht⟩
    exact mem_linkGraph_arcs.2 ⟨R, hR, mem_listGraph_arcs.2 ⟨he, IsWalk.fst_ne_snd hRp.1 he⟩⟩
