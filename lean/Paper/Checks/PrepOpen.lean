import Paper.Checks.PrepConstruction
import Paper.Statements.Prep

/-!
# Partial checks for the open setting of Section 8.3 (`sec:prep-open`)

The statements of the proof of `lem:prep-open-system` assume the standing assumptions of Sections 8.1-8.4
(`IsPrepStanding`), the construction of Section 8.1 (`IsPrepData`), and a `q₀`-connected subgraph `Ξ'` of
the ear graph `Ξ` (`IsOpenSetting`). As for the other statements of Sections 8.1-8.4, the clause "`D`
contains no good path of well-linked sets of width `w` and length `ℓ`" of `IsPrepStanding` is not
witnessed (see `Paper.Checks.Prep`); this file witnesses all the other hypotheses at once.

The instance of `Paper.Checks.PrepConstruction` has an ear graph `Ξ` without edges, so it has no
`q₀`-connected subgraph. Here the complete digraph on `P = 0, 1, …, N-1` is enlarged by `16 G²` vertices
after the `N_p` vertices of the segments (`G = 2F`; the sizes are symbolic and never evaluated), and the
back-linkages of the first four segments `W_0, …, W_3` are rerouted through these "hub" vertices: the
`k`-th path of the back-linkage of `W_s` (`s < 4`, `k < G`) runs from the `k`-th vertex of `X_{s,K₁+1}`
through all the hub vertices `B + c` with `c` on the "ear `k` of `s`" (`onEar`), to the `k`-th vertex of
`X_{s,0}`. A hub code `c < 16 G²` is assigned to the pair of segments `a < b < 4` with `4a + b = c / G²`
and lies on the ear `(c mod G²) / G` of `a` and on the ear `(c mod G²) mod G` of `b`. So for `s ≠ t < 4`
every path of the back-linkage of `W_s` meets every path of the back-linkage of `W_t`, while the paths of
one back-linkage stay pairwise disjoint. The back-linkages are still `𝓠*`-minimal: in
`D(𝓛_s ∪ 𝓠*_s)`, every vertex of a rerouted path has the next vertex of that path as its only
out-neighbour (`minimal_of_forced`). Every pair of the first four chosen segments is then adjacent in `Ξ`
(all `F²` pairs of their ears meet, and `F² ≤ 4N_I F²`), so `Ξ` induces a complete graph `K₄` on
`{0, 1, 2, 3}`, which is `3`-connected, and `q₀ = n + g = 3` for `n = 2`, `g = 1`. The nodes `0, 1` are
mapped to the indices `0, 1` of `Ξ'`.

The partial witnesses at the end cover the open-setting statements: `lem_prep_open_system`,
`lem_prep_open_system.carriers`, `lem_prep_open_system.step_1` to `step_8`, `step_5_meet_Y`,
`step_5_bad_pairs` and `step_8_ears_subpaths`; for each, an `example` applies the statement to the witness
with the missing clause added as a hypothesis, so that Lean checks that the other hypotheses are exactly
those of the statement. Nothing here is a claim of the paper.

Since `g = 1`, the only set `Y` with `|Y| < g` is `Y = ∅`: the quantifications over such sets in
`step_3`, `step_4`, `step_5_meet_Y`, `step_5_bad_pairs`, `step_5` and `step_6` range over `Y = ∅` alone,
and their clauses "avoids `Y`" or "disjoint from `Y`" are met trivially. For `step_6` there are two
witnesses: the path `x = (0, 1)` of `Ξ'`, which has no inner index, and the path `x = (0, 2, 1)`
(`lem_prep_open_system_step_6_hyps_inner`), whose inner index `2` meets the clause on inner indices (a
relay of `Ξ'` outside `U`, the image of `u`, whose segment avoids `Y`).
-/

namespace Paper.Checks

open Paper.Defs

namespace AnchorPrep

namespace PrepOpen

/-! ### A path in a complete digraph, and `𝓠*`-minimality of forced paths -/

section Generic

variable {V : Type} [DecidableEq V]

/-- A non-empty list without repetition whose entries lie in `X` is a path of the complete digraph on
`X`. -/
theorem isPath_completeOn {X : Finset V} {Q : List V} (hne : Q ≠ []) (hX : ∀ v ∈ Q, v ∈ X)
    (hnd : Q.Nodup) : IsPath (completeOn X) Q := by
  refine ⟨⟨hne, hX, ?_⟩, hnd⟩
  have hp : Q.Pairwise (fun u v => (u, v) ∈ (completeOn X).arcs) :=
    List.Pairwise.imp_of_mem (fun ha hb hab => by
      rw [mem_completeOn_arcs]; exact ⟨hX _ ha, hX _ hb, hab⟩) hnd
  exact hp.isChain

omit [DecidableEq V] in
/-- A walk that starts at the first vertex of a list without repetition, along a digraph in which
every out-arc of a vertex of the list is an arc of the list, is a prefix of the list. -/
theorem prefix_of_forced {H : Digraph V} :
    ∀ (P Q : List V), P ≠ [] → P.head? = Q.head? → P.IsChain (fun u v => (u, v) ∈ H.arcs) →
      (∀ u w, (u, w) ∈ H.arcs → u ∈ Q → (u, w) ∈ listArcs Q) → Q.Nodup → P <+: Q
  | [], _, h, _, _, _, _ => absurd rfl h
  | [a], Q, _, hh, _, _, _ => by
    cases Q with
    | nil => simp at hh
    | cons c Q' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      exact ⟨Q', rfl⟩
  | a :: b :: P', Q, _, hh, hch, hforced, hnd => by
    cases Q with
    | nil => simp at hh
    | cons c Q' =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      rw [List.isChain_cons_cons] at hch
      have hab := hforced a b hch.1 (List.mem_cons_self)
      cases Q' with
      | nil => simp [Paper.Lib.listArcs_singleton] at hab
      | cons c' Q'' =>
        rw [Paper.Lib.listArcs_cons_cons, List.mem_cons] at hab
        have hnd' := hnd
        rw [List.nodup_cons] at hnd'
        have hbc : b = c' := by
          rcases hab with h | h
          · exact (Prod.mk.inj h).2
          · exact absurd (Paper.Lib.fst_mem_of_mem_listArcs h) hnd'.1
        subst hbc
        have ih := prefix_of_forced (b :: P') (b :: Q'') (List.cons_ne_nil _ _) rfl hch.2
          (fun u w huw hu => by
            have h := hforced u w huw (List.mem_cons_of_mem _ hu)
            rw [Paper.Lib.listArcs_cons_cons, List.mem_cons] at h
            rcases h with h | h
            · exact absurd ((Prod.mk.inj h).1 ▸ hu) hnd'.1
            · exact h) hnd'.2
        obtain ⟨T, hT⟩ := ih
        exact ⟨T, by simp only [List.cons_append] at hT ⊢; rw [hT]⟩

omit [DecidableEq V] in
/-- A prefix of a list without repetition that ends at the last vertex of the list is the whole list. -/
theorem eq_of_prefix_of_endsAt {P Q : List V} (hpre : P <+: Q) (hnd : Q.Nodup) {y : V}
    (hP : EndsAt P y) (hQ : EndsAt Q y) : P = Q := by
  obtain ⟨T, rfl⟩ := hpre
  cases T with
  | nil => simp
  | cons t T =>
    exfalso
    have hyP : y ∈ P := List.mem_of_getLast? hP
    have hyT : y ∈ t :: T := by
      unfold EndsAt at hQ
      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hQ
      exact List.mem_of_getLast? hQ
    exact List.disjoint_of_nodup_append hnd hyP hyT

/-- `𝓠`-minimality of a linkage all of whose paths are forced: if every out-arc, in `D(𝓡 ∪ G)`, of a vertex
of a path `Q` of `𝓡` is an arc of `Q`, and the only vertex of `Q` in `en(𝓡)` is its last vertex, then `𝓡`
is `G`-minimal. A linkage of `D(𝓡 ∪ G) - e` from `st(𝓡)` to `en(𝓡)` of order `|𝓡|` would have a path from
the start of the path `Q ∋ e`, which is forced along `Q`, so it is `Q` and uses `e`. -/
theorem minimal_of_forced {D : Digraph V} {R : Finset (List V)} {G : Digraph V} (hR : IsLinkage D R)
    (hforced : ∀ Q ∈ R, ∀ u w, (u, w) ∈ (linkUnion R G).arcs → u ∈ Q → (u, w) ∈ listArcs Q)
    (hend : ∀ Q ∈ R, ∀ v ∈ Q, v ∈ ends R → EndsAt Q v) : IsMinimalWrt G R := by
  intro e he _ ⟨L, hL, hcard⟩
  rw [Paper.Lib.mem_linkGraph_arcs] at he
  obtain ⟨Q, hQR, heQ⟩ := he
  rw [Paper.Lib.mem_listGraph_arcs] at heQ
  have hQp := hR.1 Q hQR
  obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt hQp.1.1
  have hst : starts L = starts R :=
    Paper.Checks.LibCopy.IsXYLinkage.starts_eq hL
      (by rw [hcard, Paper.Checks.LibCopy.IsLinkage.card_starts hR])
  have hxL : x ∈ starts L := by rw [hst, Paper.Lib.mem_starts]; exact ⟨Q, hQR, hx⟩
  rw [Paper.Lib.mem_starts] at hxL
  obtain ⟨P, hPL, hPx⟩ := hxL
  have hPw := (hL.1.1 P hPL).1
  obtain ⟨-, ⟨y, hy, hPy⟩⟩ := hL.2 P hPL
  -- `P` is a walk of `D(𝓡 ∪ G)`, forced along `Q`
  have hch : P.IsChain (fun u v => (u, v) ∈ (linkUnion R G).arcs) :=
    hPw.2.2.imp (fun u v h => Finset.mem_of_mem_erase h)
  have hpre := prefix_of_forced P Q hPw.1 (hPx.trans hx.symm) hch (hforced Q hQR) hQp.2
  have hyQ : y ∈ Q := hpre.subset (List.mem_of_getLast? hPy)
  have hQy := hend Q hQR y hyQ hy
  have hPQ := eq_of_prefix_of_endsAt hpre hQp.2 hPy hQy
  subst hPQ
  -- `e` is an arc of `P`, which is a walk of `D(𝓡 ∪ G) - e`
  have := Paper.Lib.IsWalk.mem_arcs hPw heQ.1
  simp [Digraph.deleteArc] at this


/-- The trim (`def:trim`) of a list `x, M, y` without repetition from `S ∋ x` to `T ∋ y`, whose other
entries lie outside `S ∪ T`, is the whole list. -/
theorem trim_frame {x y : V} {M : List V} {S T : Finset V}
    (hnd : (x :: (M ++ [y])).Nodup) (hxS : x ∈ S) (hxT : x ∉ T) (hM : ∀ v ∈ M, v ∉ S ∧ v ∉ T)
    (hyS : y ∉ S) (hyT : y ∈ T) : trim (x :: (M ++ [y])) S T = x :: (M ++ [y]) := by
  have hxy : x ≠ y := by
    intro h; rw [List.nodup_cons] at hnd; exact hnd.1 (by simp [h])
  have hyM : y ∉ M := by
    intro h; rw [List.nodup_cons, List.nodup_append] at hnd
    exact hnd.2.2.2 y h y (List.mem_singleton_self y) rfl
  have hf : firstIn (x :: (M ++ [y])) T = some y := by
    unfold firstIn
    rw [List.find?_cons]
    simp only [hxT, decide_false]
    rw [List.find?_append, List.find?_eq_none.2 (fun v hv => by simp [(hM v hv).2])]
    simp [hyT]
  have hidx : (x :: (M ++ [y])).idxOf y = M.length + 1 := by
    rw [List.idxOf_cons_ne _ hxy, List.idxOf_append_of_notMem hyM]
    simp
  have htake : (x :: (M ++ [y])).take ((x :: (M ++ [y])).idxOf y + 1) = x :: (M ++ [y]) := by
    rw [hidx]; apply List.take_of_length_le; simp
  have hl : lastIn (x :: (M ++ [y])) S = some x := by
    unfold lastIn
    have : (x :: (M ++ [y])).reverse = y :: (M.reverse ++ [x]) := by simp
    rw [this, List.find?_cons]
    simp only [hyS, decide_false]
    rw [List.find?_append, List.find?_eq_none.2 (fun v hv => by simp [(hM v (List.mem_reverse.1 hv)).1])]
    simp [hxS]
  unfold trim
  rw [hf]
  simp only
  rw [htake, hl]
  simp only
  unfold subpath
  rw [List.idxOf_cons_self, hidx, List.drop_zero]
  apply List.take_of_length_le; simp

omit [DecidableEq V] in
/-- A two-entry infix of a three-entry list is one of its two consecutive pairs. -/
theorem infix_pair_three {a b x y z : V} (h : [a, b] <:+: [x, y, z]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = z) := by
  obtain ⟨s, t, hst⟩ := h
  rcases s with _ | ⟨c, _ | ⟨c', s⟩⟩
  · left
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at hst
    exact ⟨hst.1, hst.2.1⟩
  · right
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst
    exact ⟨hst.2.1, hst.2.2.1⟩
  · have := congrArg List.length hst
    simp only [List.cons_append, List.append_assoc, List.length_cons, List.length_append,
      List.length_nil] at this
    omega

end Generic

/-! ### Hub codes -/

/-- The hub code `c` lies on the ear `k` of the segment `s`: with `p = c / G²` and `q = c mod G²`, the code
belongs to the pair of segments `a = p / 4 < b = p mod 4`, to the ear `q / G` of `a` and to the ear
`q mod G` of `b`. -/
def onEar (G s k c : ℕ) : Prop :=
  c / (G * G) / 4 < c / (G * G) % 4 ∧
    ((s = c / (G * G) / 4 ∧ c % (G * G) / G = k) ∨ (s = c / (G * G) % 4 ∧ c % (G * G) % G = k))

instance (G s k : ℕ) : DecidablePred (onEar G s k) := fun c => by unfold onEar; infer_instance

/-- A code lies on at most one ear of each segment. -/
theorem onEar_unique {G s k k' c : ℕ} (h : onEar G s k c) (h' : onEar G s k' c) : k = k' := by
  obtain ⟨hab, h1 | h1⟩ := h <;> obtain ⟨-, h2 | h2⟩ := h' <;> omega

theorem code_div_mod {G p i j : ℕ} (hG : 0 < G) (hi : i < G) (hj : j < G) :
    (G * G * p + (G * i + j)) / (G * G) = p ∧ (G * G * p + (G * i + j)) % (G * G) = G * i + j ∧
      (G * i + j) / G = i ∧ (G * i + j) % G = j := by
  have hq : G * i + j < G * G := by nlinarith
  have hGG : 0 < G * G := Nat.mul_pos hG hG
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_add_div hGG, Nat.div_eq_of_lt hq, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  · rw [Nat.mul_add_div hG, Nat.div_eq_of_lt hj, add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem code_lt {G p i j : ℕ} (_hG : 0 < G) (hi : i < G) (hj : j < G) (hp : p + 1 ≤ 16) :
    G * G * p + (G * i + j) < 16 * (G * G) := by
  have hq : G * i + j < G * G := by nlinarith
  have : G * G * p + G * G ≤ 16 * (G * G) := by nlinarith
  omega

/-- The ears `k` of `s` and `k'` of `t` meet, for distinct segments `s, t < 4`: the code of the pair `{s, t}`
and of the two ears. -/
theorem onEar_meet {G s t k k' : ℕ} (hG : 0 < G) (hs : s < 4) (ht : t < 4) (hst : s ≠ t) (hk : k < G)
    (hk' : k' < G) : ∃ c < 16 * (G * G), onEar G s k c ∧ onEar G t k' c := by
  rcases Nat.lt_or_gt_of_ne hst with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := code_div_mod (p := 4 * s + t) hG hk hk'
    refine ⟨G * G * (4 * s + t) + (G * k + k'), code_lt hG hk hk' (by omega), ?_, ?_⟩
    · unfold onEar; rw [h1, h2, h3]; omega
    · unfold onEar; rw [h1, h2, h4]; omega
  · obtain ⟨h1, h2, h3, h4⟩ := code_div_mod (p := 4 * t + s) hG hk' hk
    refine ⟨G * G * (4 * t + s) + (G * k' + k), code_lt hG hk' hk (by omega), ?_, ?_⟩
    · unfold onEar; rw [h1, h2, h4]; omega
    · unfold onEar; rw [h1, h2, h3]; omega

/-! ### The instance -/

/-- `G = 2F`, the order of a back-linkage, at `(n,g,w,ℓ) = (2,1,1,1)`. -/
noncomputable def oG : ℕ := 2 * prepF 2 1 1 1

/-- The first hub vertex `B = N_p(2,1,1,1) + 1`, after all the segments. -/
noncomputable def oB : ℕ := prepNp 2 1 1 1 + 1

/-- The number of vertices `N = B + 16 G²` (not evaluated). -/
noncomputable def oN : ℕ := oB + 16 * (oG * oG)

/-- The inputs `P = 0, …, N-1`, `A = {0, …, N-1}`, `n = 2`, `g = w = ℓ = 1`. -/
noncomputable def oI : PrepInput ℕ := ⟨List.range oN, Finset.range oN, 2, 1, 1, 1⟩

/-- The digraph: complete on `{0, …, N-1}`. -/
noncomputable def oD : Digraph ℕ := completeOn (Finset.range oN)

/-- The pair set `𝒥 = {(0,1)}`. -/
def oJ : Finset (Fin oI.n × Fin oI.n) := ({(0, 1)} : Finset (Fin 2 × Fin 2))

theorem oI_range : RangeInput oI oN :=
  ⟨rfl, rfl, by show prepNp 2 1 1 1 < oN; unfold oN oB; omega,
    prepF_pos (n := 2) (g := 1) (ℓ := 1) le_rfl, prepK1_pos (n := 2) (g := 1) (ℓ := 1) le_rfl⟩

theorem oG_eq : oG = 2 * oI.F := rfl

theorem oB_eq : oB = oI.Np + 1 := rfl

theorem oG_pos : 0 < oG := by have := oI_range.hF; rw [oG_eq]; omega

theorem oI_standing : StandingButGood oD oI oJ :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, by unfold IsPrepPairSet oJ; decide,
    range_isPath (by unfold oN oB; omega), by intro x hx; simpa [oI] using hx,
    isLinkedSet_completeOn subset_rfl,
    by simp only [oI, PrepInput.Np, Finset.card_range]; unfold oN oB; omega⟩

theorem oI_NI_pos : 1 ≤ oI.NI := prepNI_pos (n := 2) (g := 1) (w := 1) (ℓ := 1) (by norm_num) le_rfl

theorem oI_r_eq : oI.r = 24 * oI.NI := by
  show 8 * prepQ0 2 1 * prepNI 2 1 1 1 = 24 * prepNI 2 1 1 1
  unfold prepQ0; ring

theorem oI_r_ge : 4 ≤ oI.r := by have := oI_NI_pos; rw [oI_r_eq]; omega

theorem oI_ng_ge : 4 ≤ oI.ng := le_trans oI_r_ge oI_range.ng_ge_r

/-- The groups end before `N_p`: `iΣ + Σ ≤ N_p` for `i < n_g`. -/
theorem group_le_Np {i : ℕ} (hi : i < oI.ng) : i * oI.Sigma + oI.Sigma ≤ oI.Np := by
  have h1 : (i + 1) * oI.Sigma ≤ oI.ng * oI.Sigma := Nat.mul_le_mul_right _ hi
  rw [oI_range.np_eq]; rw [add_one_mul] at h1; exact h1

/-! ### The rerouted back-linkages of `W_0, …, W_3` -/

/-- The `k`-th vertex of the last block `X_{s,K₁+1}` of the segment `W_s`. -/
noncomputable def xv (s k : ℕ) : ℕ := s * oI.Sigma + (oI.K1 + 1) * (2 * oI.F) + k

/-- The `k`-th vertex of the first block `X_{s,0}`. -/
noncomputable def yv (s k : ℕ) : ℕ := s * oI.Sigma + k

/-- The hub vertices `B + c` of the ear `k` of `s`, in increasing order. -/
noncomputable def hubPart (s k : ℕ) : List ℕ :=
  ((List.range (16 * (oG * oG))).filter (fun c => decide (onEar oG s k c))).map (oB + ·)

/-- The `k`-th path of the back-linkage of `W_s` (`s < 4`, `k < G`). -/
noncomputable def hubPath (s k : ℕ) : List ℕ := xv s k :: (hubPart s k ++ [yv s k])

/-- The back-linkage of `W_s`, `s < 4`. -/
noncomputable def hubL (s : ℕ) : Finset (List ℕ) := (Finset.range oG).image (hubPath s)

/-- The ears of the chosen segment `s < 4`: the first `F` paths of its back-linkage. -/
noncomputable def hubEars (s : ℕ) : Finset (List ℕ) := (Finset.range oI.F).image (hubPath s)

theorem mem_hubPart {s k v : ℕ} :
    v ∈ hubPart s k ↔ ∃ c < 16 * (oG * oG), onEar oG s k c ∧ oB + c = v := by
  unfold hubPart
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨c, ⟨hc, ho⟩, rfl⟩; exact ⟨c, hc, ho, rfl⟩
  · rintro ⟨c, hc, ho, rfl⟩; exact ⟨c, ⟨hc, ho⟩, rfl⟩

theorem hubPart_nodup (s k : ℕ) : (hubPart s k).Nodup :=
  (List.nodup_range.filter _).map (fun a b h => by simpa using h)

theorem hub_bounds {s k v : ℕ} (hv : v ∈ hubPart s k) : oB ≤ v ∧ v < oN := by
  obtain ⟨c, hc, -, rfl⟩ := mem_hubPart.1 hv
  unfold oN; omega

/-- Linear facts: the offset `b = (K₁+1)·2F` of the last block, `b + 2F = Σ`, `b ≥ 4F`, `F ≥ 1`. -/
theorem offs : (oI.K1 + 1) * (2 * oI.F) + 2 * oI.F = oI.Sigma ∧ 4 * oI.F ≤ (oI.K1 + 1) * (2 * oI.F) ∧
    1 ≤ oI.F := oI_range.offsets

theorem mem_hubPath {s k v : ℕ} :
    v ∈ hubPath s k ↔ v = xv s k ∨ v ∈ hubPart s k ∨ v = yv s k := by
  unfold hubPath
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]

/-- The positions of the vertices of `W_s`'s rerouted paths: `xv` in the last block, `yv` in the first. -/
theorem xv_yv_bounds {s k : ℕ} (hs : s < oI.ng) (hk : k < oG) :
    s * oI.Sigma + 4 * oI.F ≤ xv s k ∧ xv s k < s * oI.Sigma + oI.Sigma ∧
      s * oI.Sigma ≤ yv s k ∧ yv s k < s * oI.Sigma + 2 * oI.F ∧ s * oI.Sigma + oI.Sigma ≤ oI.Np := by
  obtain ⟨h1, h2, h3⟩ := offs
  have hg := group_le_Np hs
  rw [oG_eq] at hk
  unfold xv yv
  omega

theorem hubPath_ne_nil (s k : ℕ) : hubPath s k ≠ [] := List.cons_ne_nil _ _

theorem hubPath_nodup {s k : ℕ} (hs : s < oI.ng) (hk : k < oG) : (hubPath s k).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
  have hB := oB_eq
  unfold hubPath
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, hubPart_nodup s k, List.nodup_singleton _, ?_⟩
  · rw [List.mem_append, List.mem_singleton, not_or]
    refine ⟨fun h => ?_, by omega⟩
    have := (hub_bounds h).1; omega
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    have := (hub_bounds ha).1; omega

theorem hubPath_verts {s k v : ℕ} (hs : s < oI.ng) (hk : k < oG) (hv : v ∈ hubPath s k) : v < oN := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
  have hB := oB_eq
  rcases mem_hubPath.1 hv with rfl | hv | rfl
  · unfold oN; omega
  · exact (hub_bounds hv).2
  · unfold oN; omega

theorem hubPath_isPath {s k : ℕ} (hs : s < oI.ng) (hk : k < oG) : IsPath oD (hubPath s k) :=
  isPath_completeOn (hubPath_ne_nil s k) (fun _ hv => Finset.mem_range.2 (hubPath_verts hs hk hv))
    (hubPath_nodup hs hk)

theorem hubPath_disjoint {s k k' : ℕ} (hs : s < oI.ng) (hk : k < oG) (hk' : k' < oG) (hkk : k ≠ k') :
    Disjoint (hubPath s k).toFinset (hubPath s k').toFinset := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
  obtain ⟨h1', h2', h3', h4', h5'⟩ := xv_yv_bounds hs hk'
  have hB := oB_eq
  rw [Finset.disjoint_left]
  intro v hv hv'
  rw [List.mem_toFinset, mem_hubPath] at hv hv'
  rcases hv with rfl | hv | rfl <;> rcases hv' with h | hv' | h
  · unfold xv at h; omega
  · have := (hub_bounds hv').1; omega
  · omega
  · have := (hub_bounds hv).1; omega
  · obtain ⟨c, -, hc, rfl⟩ := mem_hubPart.1 hv
    obtain ⟨c', -, hc', hcc⟩ := mem_hubPart.1 hv'
    have : c' = c := by omega
    subst this
    exact hkk (onEar_unique hc hc')
  · have := (hub_bounds hv).1; omega
  · omega
  · have := (hub_bounds hv').1; omega
  · unfold yv at h; omega

theorem startsAt_hubPath (s k : ℕ) : StartsAt (hubPath s k) (xv s k) := rfl

theorem endsAt_hubPath (s k : ℕ) : EndsAt (hubPath s k) (yv s k) := by
  unfold hubPath EndsAt
  rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

theorem hubPath_inj {s k k' : ℕ} (h : hubPath s k = hubPath s k') : k = k' := by
  have := congrArg List.head? h
  simp only [hubPath, List.head?_cons, Option.some.injEq] at this
  unfold xv at this; omega

theorem hubL_isLinkage {s : ℕ} (hs : s < oI.ng) : IsLinkage oD (hubL s) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    exact hubPath_isPath hs (Finset.mem_range.1 hk)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact hubPath_disjoint hs (Finset.mem_range.1 hk) (Finset.mem_range.1 hk')
      (fun h => hne (by rw [h]))

theorem mem_starts_hubL {s v : ℕ} : v ∈ starts (hubL s) ↔ ∃ k < oG, xv s k = v := by
  rw [Paper.Lib.mem_starts]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨k, Finset.mem_range.1 hk, Option.some_injective _ ((startsAt_hubPath s k).symm.trans hv)⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hubPath s k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩, startsAt_hubPath s k⟩

theorem mem_ends_hubL {s v : ℕ} : v ∈ ends (hubL s) ↔ ∃ k < oG, yv s k = v := by
  rw [Paper.Lib.mem_ends]
  constructor
  · rintro ⟨Q, hQ, hv⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨k, Finset.mem_range.1 hk, Option.some_injective _ ((endsAt_hubPath s k).symm.trans hv)⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hubPath s k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩, endsAt_hubPath s k⟩

/-- No vertex of a rerouted path of `W_s` lies on a path of `𝓠*_s` (the other segments and the inner
blocks of `W_s`). -/
theorem hubPath_not_mem_Qstar {s k v : ℕ} (hs : s < oI.ng) (hk : k < oG) (hv : v ∈ hubPath s k) :
    ∀ Q ∈ oI.Qstar s, v ∉ Q := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
  obtain ⟨o1, o2, o3⟩ := offs
  have hB := oB_eq
  intro Q hQ hvQ
  unfold PrepInput.Qstar at hQ
  rcases Finset.mem_union.1 hQ with hQ | hQ
  · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.1 hi'
    have hi'' := Finset.mem_range.1 hi'
    rw [oI_range.seg_eq hi'', List.mem_range'_1] at hvQ
    have hg := group_le_Np hi''
    rcases mem_hubPath.1 hv with rfl | hv | rfl
    · exact oI_range.group_disjoint (x := xv s k) (Ne.symm hne) (by omega) (by omega)
    · have := (hub_bounds hv).1; omega
    · exact oI_range.group_disjoint (x := yv s k) (Ne.symm hne) (by omega) (by omega)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.1 hj
    rw [oI_range.block_eq hs (by omega), List.mem_range'_1] at hvQ
    have hjb : (j + 1) * (2 * oI.F) ≤ (oI.K1 + 1) * (2 * oI.F) := Nat.mul_le_mul_right _ (by omega)
    have hj2 : 1 * (2 * oI.F) ≤ j * (2 * oI.F) := Nat.mul_le_mul_right _ hj1
    rw [add_one_mul] at hjb
    rcases mem_hubPath.1 hv with rfl | hv | rfl
    · unfold xv at hvQ; omega
    · have := (hub_bounds hv).1; omega
    · omega

theorem hubL_isBackLinkage {s : ℕ} (hs : s < oI.ng) : IsBackLinkage oD oI s (hubL s) := by
  classical
  obtain ⟨o1, o2, o3⟩ := offs
  have hg := group_le_Np hs
  have hB := oB_eq
  have hL := hubL_isLinkage hs
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · rw [hubL, Finset.card_image_of_injective _ (fun a b h => hubPath_inj h), Finset.card_range, oG_eq]
  · ext v
    rw [mem_starts_hubL, Finset.mem_inter, List.mem_toFinset, oI_range.block_eq hs le_rfl,
      List.mem_range'_1]
    show (∃ k < oG, xv s k = v) ↔ v ∈ Finset.range oN ∧ _
    rw [Finset.mem_range, oG_eq]
    unfold xv
    constructor
    · rintro ⟨k, hk, rfl⟩; refine ⟨?_, by omega, by omega⟩; unfold oN; omega
    · rintro ⟨-, h4, h5⟩; exact ⟨v - (s * oI.Sigma + (oI.K1 + 1) * (2 * oI.F)), by omega, by omega⟩
  · ext v
    rw [mem_ends_hubL, Finset.mem_inter, List.mem_toFinset, oI_range.block_eq hs (by omega),
      List.mem_range'_1]
    show (∃ k < oG, yv s k = v) ↔ v ∈ Finset.range oN ∧ _
    rw [Finset.mem_range, oG_eq, zero_mul, add_zero]
    unfold yv
    constructor
    · rintro ⟨k, hk, rfl⟩; refine ⟨?_, by omega, by omega⟩; unfold oN; omega
    · rintro ⟨-, h4, h5⟩; exact ⟨v - s * oI.Sigma, by omega, by omega⟩
  · refine minimal_of_forced hL (fun Q hQ u w huw hu => ?_) (fun Q hQ v hv hve => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
      rw [Finset.mem_range] at hk
      simp only [linkUnion, Digraph.union, Finset.mem_union] at huw
      rcases huw with huw | huw
      · rw [Paper.Lib.mem_linkGraph_arcs] at huw
        obtain ⟨Q', hQ', hQ'a⟩ := huw
        rw [Paper.Lib.mem_listGraph_arcs] at hQ'a
        obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hQ'
        rw [Finset.mem_range] at hk'
        by_cases hkk : k = k'
        · subst hkk; exact hQ'a.1
        · exact absurd (List.mem_toFinset.2 (Paper.Lib.fst_mem_of_mem_listArcs hQ'a.1))
            (Finset.disjoint_left.1 (hubPath_disjoint hs hk hk' hkk) (List.mem_toFinset.2 hu))
      · rw [Paper.Lib.mem_linkGraph_arcs] at huw
        obtain ⟨Q', hQ', hQ'a⟩ := huw
        rw [Paper.Lib.mem_listGraph_arcs] at hQ'a
        exact absurd (Paper.Lib.fst_mem_of_mem_listArcs hQ'a.1) (hubPath_not_mem_Qstar hs hk hu Q' hQ')
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
      rw [Finset.mem_range] at hk
      obtain ⟨k', hk', rfl⟩ := mem_ends_hubL.1 hve
      obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
      obtain ⟨h1', h2', h3', h4', h5'⟩ := xv_yv_bounds hs hk'
      rcases mem_hubPath.1 hv with h | h | h
      · omega
      · have := (hub_bounds h).1; omega
      · rw [h]; exact endsAt_hubPath s k

/-! ### The construction of Section 8.1 in the instance -/

/-- A rerouted path of `W_s` misses the block `X_{s,1}` (the light block). -/
theorem hubPath_disj_block1 {s k : ℕ} (hs : s < oI.ng) (hk : k < oG) :
    Disjoint (hubPath s k).toFinset (oI.block s 1).toFinset := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
  obtain ⟨o1, o2, o3⟩ := offs
  have hB := oB_eq
  rw [oI_range.block_eq hs (by have := oI_range.hK; omega), Finset.disjoint_left]
  intro v hv hv'
  rw [List.mem_toFinset, List.mem_range'_1, one_mul] at hv'
  rw [List.mem_toFinset, mem_hubPath] at hv
  rcases hv with rfl | hv | rfl
  · omega
  · have := (hub_bounds hv).1; omega
  · omega

/-- A rerouted path of `W_s` misses every other segment `W_t`. -/
theorem hubPath_disj_seg {s t k : ℕ} (hs : s < oI.ng) (ht : t < oI.ng) (hst : s ≠ t) (hk : k < oG) :
    Disjoint (hubPath s k).toFinset (oI.seg t).toFinset := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds hs hk
  have hg := group_le_Np ht
  have hB := oB_eq
  rw [oI_range.seg_eq ht, Finset.disjoint_left]
  intro v hv hv'
  rw [List.mem_toFinset, List.mem_range'_1] at hv'
  rw [List.mem_toFinset, mem_hubPath] at hv
  rcases hv with rfl | hv | rfl
  · exact oI_range.group_disjoint (x := xv s k) hst (by omega) (by omega)
  · have := (hub_bounds hv).1; omega
  · exact oI_range.group_disjoint (x := yv s k) hst (by omega) (by omega)

theorem meetCount_eq_zero_of_disj {X : List ℕ} {R : Finset (List ℕ)}
    (h : ∀ Q ∈ R, Disjoint Q.toFinset X.toFinset) : meetCount X R = 0 := by
  unfold meetCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro Q hQ ⟨v, hv, hvQ⟩
  exact Finset.disjoint_left.1 (h Q hQ) (List.mem_toFinset.2 hvQ) (List.mem_toFinset.2 hv)

theorem trim_hubPath {t k : ℕ} (ht : t < oI.ng) (hk : k < oG) :
    trim (hubPath t k) (oI.Wplus t 1).toFinset (oI.Wminus t 1).toFinset = hubPath t k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := xv_yv_bounds ht hk
  obtain ⟨o1, o2, o3⟩ := offs
  have hB := oB_eq
  have hnd := hubPath_nodup ht hk
  unfold hubPath at hnd ⊢
  refine trim_frame hnd ?_ ?_ (fun v hv => ?_) ?_ ?_
  · rw [oI_range.wplus_eq ht, List.mem_toFinset, List.mem_range'_1]; omega
  · rw [oI_range.wminus_eq ht, List.mem_toFinset, List.mem_range'_1]; omega
  · have := (hub_bounds hv).1
    rw [oI_range.wplus_eq ht, oI_range.wminus_eq ht, List.mem_toFinset, List.mem_range'_1,
      List.mem_toFinset, List.mem_range'_1]
    omega
  · rw [oI_range.wplus_eq ht, List.mem_toFinset, List.mem_range'_1]; omega
  · rw [oI_range.wminus_eq ht, List.mem_toFinset, List.mem_range'_1]; omega

/-- The back-linkages of the instance: rerouted for `W_0, …, W_3`, the single arcs `backL` for the other
segments. -/
noncomputable def oL (i : ℕ) : Finset (List ℕ) := if i < 4 then hubL i else backL oI i

/-- The ears: the first `F` paths of the back-linkage of every chosen segment. -/
noncomputable def oE (t : ℕ) : Finset (List ℕ) := if t < 4 then hubEars t else earsE oI t

/-- The choices of Section 8.1: back-linkages `oL`, light blocks `X_{i,1}`, chosen segments
`W_0, …, W_{r-1}`, ears `oE`. -/
noncomputable def oData : PrepData ℕ := ⟨oL, fun _ => 1, id, oE⟩

theorem hubEars_card (s : ℕ) : (hubEars s).card = oI.F := by
  rw [hubEars, Finset.card_image_of_injective _ (fun a b h => hubPath_inj h), Finset.card_range]

theorem oData_isPrepData : IsPrepData oD oI oData := by
  obtain ⟨hBk, hLc, hSc, hEc⟩ := oI_range.isPrepData
  have hr := oI_range.ng_ge_r
  obtain ⟨o1, o2, o3⟩ := offs
  refine ⟨fun i hi => ?_, fun i hi => ⟨le_rfl, oI_range.hK, ?_⟩,
    ⟨fun t ht => by simp only [oData, id]; omega, fun s hs t ht hst => ⟨hst, ?_⟩⟩,
    fun t ht => ?_⟩
  · simp only [oData, oL]
    split_ifs with h4
    · exact hubL_isBackLinkage hi
    · exact hBk i hi
  · simp only [oData, oL]
    split_ifs with h4
    · rw [meetCount_eq_zero_of_disj (fun Q hQ => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
        exact hubPath_disj_block1 hi (Finset.mem_range.1 hk)), mul_zero]
      omega
    · exact (hLc i hi).2.2
  · intro hmem
    unfold PrepInput.badSet at hmem
    rw [Finset.mem_filter] at hmem
    simp only [oData, oL, id] at hmem
    split_ifs at hmem with h4
    · rw [meetCount_eq_zero_of_disj (fun Q hQ => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hQ
        exact hubPath_disj_seg (by omega) (by omega) hst (Finset.mem_range.1 hk)), mul_zero] at hmem
      omega
    · refine (hSc.2 s hs t ht hst).2 ?_
      unfold PrepInput.badSet
      rw [Finset.mem_filter]
      exact hmem
  · have htn : t < oI.ng := by omega
    by_cases h4 : t < 4
    · have hE : oData.ears t = hubEars t := by simp only [oData, oE, h4, ite_true]
      refine ⟨by rw [hE, hubEars_card], fun e he => ?_⟩
      rw [hE] at he
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 he
      rw [Finset.mem_range] at hk
      have hkG : k < oG := by rw [oG_eq]; omega
      refine ⟨hubPath t k, ?_, (trim_hubPath htn hkG).symm⟩
      unfold PrepInput.remaining
      simp only [oData, oL, id, h4, ite_true, Finset.mem_filter]
      exact ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkG, rfl⟩, hubPath_disj_block1 htn hkG,
        fun s hs hst => hubPath_disj_seg htn (by omega) (Ne.symm hst) hkG⟩
    · have hE : oData.ears t = earsE oI t := by simp only [oData, oE, h4, ite_false]
      have hrem : oI.remaining oData.backLink oData.light oData.chosen t =
          oI.remaining (backL oI) (fun _ => 1) id t := by
        unfold PrepInput.remaining
        simp only [oData, oL, id, h4, ite_false]
      rw [hE, hrem]
      exact hEc t ht

/-! ### The graph `Ξ` contains a complete graph on `{0, 1, 2, 3}` -/

/-- Every ear of `W_s` meets every ear of `W_t`, for `s ≠ t < 4`. -/
theorem hubEars_meet {s t : ℕ} (hs : s < 4) (ht : t < 4) (hst : s ≠ t) :
    meetPairs (hubEars s) (hubEars t) = hubEars s ×ˢ hubEars t := by
  unfold meetPairs
  rw [Finset.filter_true_of_mem]
  intro pq hpq
  rw [Finset.mem_product] at hpq
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1 hpq.1
  obtain ⟨k', hk2, hk2'⟩ := Finset.mem_image.1 hpq.2
  rw [Finset.mem_range] at hk hk2
  obtain ⟨c, hc, h1, h2⟩ := onEar_meet oG_pos hs ht hst (k := k) (k' := k')
    (by rw [oG_eq]; omega) (by rw [oG_eq]; omega)
  refine ⟨oB + c, ?_, ?_⟩
  · rw [← hk', mem_hubPath]; exact Or.inr (Or.inl (mem_hubPart.2 ⟨c, hc, h1, rfl⟩))
  · rw [← hk2', mem_hubPath]; exact Or.inr (Or.inl (mem_hubPart.2 ⟨c, hc, h2, rfl⟩))

/-- Two distinct indices among the first four chosen segments are adjacent in `Ξ`: all `F²` pairs of their
ears meet, and `F² ≤ 4N_I F²` (`ρ₀ = 1/(4N_I)`). -/
theorem oXi_adj {s t : Fin oI.r} (hs : s.val < 4) (ht : t.val < 4) (hst : s ≠ t) :
    (oData.Xi oI).Adj s t := by
  unfold PrepData.Xi PrepInput.Xi
  rw [SimpleGraph.fromRel_adj]
  refine ⟨hst, Or.inl ?_⟩
  simp only [oData, oE, hs, ht, ite_true]
  rw [hubEars_meet hs ht (fun h => hst (Fin.ext h)), Finset.card_product, hubEars_card, hubEars_card]
  have := oI_NI_pos
  have h1 : oI.F ^ 2 = 1 * (oI.F * oI.F) := by ring
  rw [h1]
  exact Nat.mul_le_mul_right _ (by omega)

/-- The indices `0, 1, 2, 3` of `Ξ` (the first four chosen segments). -/
noncomputable def S4 : Set (Fin oI.r) := Set.range (Fin.castLE oI_r_ge : Fin 4 → Fin oI.r)

theorem mem_S4 {v : Fin oI.r} : v ∈ S4 ↔ v.val < 4 := by
  constructor
  · rintro ⟨i, rfl⟩; exact i.isLt
  · intro h; exact ⟨⟨v.val, h⟩, Fin.ext rfl⟩

theorem S4_ncard : S4.ncard = 4 := by
  rw [S4, Set.ncard_range_of_injective (Fin.castLE_injective _), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `Ξ' = Ξ[{0, 1, 2, 3}]`, a complete graph on four vertices. -/
noncomputable def oXi' : (oData.Xi oI).Subgraph := (⊤ : (oData.Xi oI).Subgraph).induce S4

theorem oXi'_verts : oXi'.verts = S4 := rfl

theorem oXi'_adj {s t : Fin oI.r} (hs : s.val < 4) (ht : t.val < 4) (hst : s ≠ t) : oXi'.Adj s t := by
  unfold oXi'
  rw [SimpleGraph.Subgraph.induce_adj]
  exact ⟨mem_S4.2 hs, mem_S4.2 ht, oXi_adj hs ht hst⟩

/-- `Ξ'` is `q₀`-connected (`q₀ = n + g = 3`): it has `4 > 3` vertices, and deleting at most two of them
leaves a non-empty complete graph. -/
theorem oXi'_qconn : IsQConnected oXi' oI.q0 := by
  have hq : oI.q0 = 3 := rfl
  refine ⟨by rw [oXi'_verts, S4_ncard, hq]; omega, fun X hX hXc => ?_⟩
  rw [hq] at hXc
  rw [oXi'_verts] at hX
  rw [SimpleGraph.Subgraph.connected_iff]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj]
      have hu : u.1 ∈ S4 \ X := u.2
      have hv : v.1 ∈ S4 \ X := v.2
      refine ⟨hu.1, hu.2, hv.1, hv.2, oXi'_adj (mem_S4.1 hu.1) (mem_S4.1 hv.1)
        (fun h => huv (Subtype.ext h))⟩
  · rw [SimpleGraph.Subgraph.deleteVerts_verts, oXi'_verts]
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have := Set.ncard_le_ncard hne (Set.toFinite X)
    rw [S4_ncard] at this
    omega

/-- The nodes `0, 1` mapped to the indices `0, 1` of `Ξ'`. -/
noncomputable def oU : Fin oI.n → Fin oI.r :=
  fun h => ⟨h.val, lt_of_lt_of_le (show h.val < 2 from h.isLt) (le_trans (by norm_num) oI_r_ge)⟩

theorem oU_inj : Function.Injective oU := fun a b h => Fin.ext (by simpa [oU] using congrArg Fin.val h)

theorem oU_mem (h : Fin oI.n) : oU h ∈ oXi'.verts := by
  rw [oXi'_verts, mem_S4]
  show h.val < 4
  have : h.val < 2 := h.isLt
  omega

/-- `IsOpenSetting` is `StandingButGood`, the clause "no good path", and the rest of the open setting. -/
theorem isOpenSetting_iff {V : Type} [DecidableEq V] (D : Digraph V) (I : PrepInput V)
    (J : Finset (Fin I.n × Fin I.n)) (d : PrepData V) (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r) :
    IsOpenSetting D I J d Ξ' u ↔
      (StandingButGood D I J ∧ ¬ HasGoodWLPath D I.w I.ℓ) ∧ IsPrepData D I d ∧ IsQConnected Ξ' I.q0 ∧
        Function.Injective u ∧ ∀ h, u h ∈ Ξ'.verts := by
  unfold IsOpenSetting
  rw [isPrepStanding_iff]

/-- The open setting in the instance, without the clause "no good path". -/
theorem oOpen : StandingButGood oD oI oJ ∧ IsPrepData oD oI oData ∧ IsQConnected oXi' oI.q0 ∧
    Function.Injective oU ∧ ∀ h, oU h ∈ oXi'.verts :=
  ⟨oI_standing, oData_isPrepData, oXi'_qconn, oU_inj, oU_mem⟩

/-! ### Facts used by the witnesses -/

/-- The nodes `0` and `1`. -/
def n0 : Fin oI.n := ⟨0, by decide⟩

/-- See `n0`. -/
def n1 : Fin oI.n := ⟨1, by decide⟩

theorem oU_n0 : (oU n0).val = 0 := rfl

theorem oU_n1 : (oU n1).val = 1 := rfl

theorem oU_n0_ne_n1 : oU n0 ≠ oU n1 := fun h => by simpa [oU, n0, n1] using congrArg Fin.val h

/-- The index `2` of `Ξ'` (the third chosen segment), which is not an image of `u`. -/
noncomputable def v2 : Fin oI.r := ⟨2, lt_of_lt_of_le (by norm_num) oI_r_ge⟩

theorem v2_val : v2.val = 2 := rfl

theorem v2_not_mem_image : v2 ∉ Finset.univ.image oU := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  have h1 : a.val = 2 := congrArg Fin.val ha
  have h2 : a.val < 2 := a.isLt
  omega

theorem oE_lt {t : ℕ} (ht : t < 4) : oData.ears t = hubEars t := by
  simp only [oData, oE, ht, ite_true]

theorem xv_mem_starts {s k : ℕ} (hk : k < oI.F) : xv s k ∈ starts (hubEars s) :=
  Paper.Lib.mem_starts.2 ⟨hubPath s k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩,
    startsAt_hubPath s k⟩

theorem yv_mem_ends {s k : ℕ} (hk : k < oI.F) : yv s k ∈ ends (hubEars s) :=
  Paper.Lib.mem_ends.2 ⟨hubPath s k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩,
    endsAt_hubPath s k⟩

/-- A hub vertex lies on no chosen segment. -/
theorem hub_not_mem_WWall {v : ℕ} (hv : oB ≤ v) : v ∉ oData.WWall oI := by
  have hr := oI_range.ng_ge_r
  have hB := oB_eq
  unfold PrepData.WWall PrepData.WW PrepData.cseg
  rw [Finset.mem_biUnion]
  rintro ⟨t, -, ht⟩
  have htn : t.val < oI.ng := lt_of_lt_of_le t.isLt hr
  have hg := group_le_Np htn
  simp only [oData, id] at ht
  rw [oI_range.seg_eq htn, List.mem_toFinset, List.mem_range'_1] at ht
  omega

/-- The arc `x_{0,0} → y_{1,0}` from the first vertex of the last block of `W_0` to the first vertex of
`W_1`: a path of `D`. -/
theorem isPath_x0_y1 : IsPath oD [xv 0 0, yv 1 0] := by
  have h0 := xv_yv_bounds (s := 0) (k := 0) (by have := oI_ng_ge; omega) oG_pos
  have h1 := xv_yv_bounds (s := 1) (k := 0) (by have := oI_ng_ge; omega) oG_pos
  refine isPath_completeOn (List.cons_ne_nil _ _) (fun v hv => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    have hB := oB_eq
    rw [Finset.mem_range]
    rcases hv with rfl | rfl <;> unfold oN <;> omega
  · rw [List.nodup_cons, List.mem_singleton]
    refine ⟨?_, List.nodup_singleton _⟩
    obtain ⟨-, -, -, -, -⟩ := h0
    unfold xv yv
    obtain ⟨o1, o2, o3⟩ := offs
    simp only [zero_mul, zero_add, one_mul, add_zero]
    have : 0 < oI.Sigma := by rw [← o1]; omega
    omega

/-! ### The open setting without "no good path" -/

/-- The setting `IsOpenSetting` without the clause "no good path" of `IsPrepStanding`. -/
def OpenButGood {V : Type} [DecidableEq V] (D : Digraph V) (I : PrepInput V)
    (J : Finset (Fin I.n × Fin I.n)) (d : PrepData V) (Ξ' : (d.Xi I).Subgraph)
    (u : Fin I.n → Fin I.r) : Prop :=
  StandingButGood D I J ∧ IsPrepData D I d ∧ IsQConnected Ξ' I.q0 ∧ Function.Injective u ∧
    ∀ h, u h ∈ Ξ'.verts

theorem isOpenSetting_of {V : Type} [DecidableEq V] {D : Digraph V} {I : PrepInput V}
    {J : Finset (Fin I.n × Fin I.n)} {d : PrepData V} {Ξ' : (d.Xi I).Subgraph}
    {u : Fin I.n → Fin I.r} (h : OpenButGood D I J d Ξ' u) (hng : ¬ HasGoodWLPath D I.w I.ℓ) :
    IsOpenSetting D I J d Ξ' u :=
  (isOpenSetting_iff D I J d Ξ' u).2 ⟨⟨h.1, hng⟩, h.2⟩

theorem oOpenButGood : OpenButGood oD oI oJ oData oXi' oU := oOpen

end PrepOpen

end AnchorPrep

open AnchorPrep PrepOpen

/-! ### Partial witnesses (all hypotheses except "no good path"), with the applying examples -/

/-- Partial witness for `lem_prep_open_system` and `lem_prep_open_system.carriers`: the standing
assumptions without "no good path", the construction of Section 8.1, and a `q₀`-connected subgraph of
`Ξ` (`Ξ' = Ξ[{0,1,2,3}]`). -/
theorem lem_prep_open_system_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧ ∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0 :=
  ⟨oD, oI, oJ, oData, oI_standing, oData_isPrepData, oXi', oXi'_qconn⟩

/-- Partial witness for `lem_prep_open_system.carriers` (the hypotheses of `lem_prep_open_system`). -/
theorem lem_prep_open_system_carriers_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧ ∃ H : (d.Xi I).Subgraph, IsQConnected H I.q0 :=
  lem_prep_open_system_hyps

/-- Partial witness for `lem_prep_open_system.step_1`: as for `lem_prep_open_system`, with `Ξ'` named. -/
theorem lem_prep_open_system_step_1_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ),
      StandingButGood D I J ∧ IsPrepData D I d ∧ ∃ Ξ' : (d.Xi I).Subgraph, IsQConnected Ξ' I.q0 :=
  lem_prep_open_system_hyps

/-- Partial witness for `lem_prep_open_system.step_2`: the open setting without "no good path". -/
theorem lem_prep_open_system_step_2_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u :=
  ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood⟩

/-- Partial witness for `lem_prep_open_system.step_3`: the open setting without "no good path", the
indices `i = u(0) = 0`, `j = u(1) = 1`, and, for the only set `Y = ∅` with `|Y| < g = 1`, the arc from the
start `x_{0,0}` of an ear of `W_0` to the end `y_{1,0}` of an ear of `W_1`, which avoids the other
vertices of the chosen segments. -/
theorem lem_prep_open_system_step_3_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ i j : Fin I.r, i ∈ Finset.univ.image u ∧ j ∈ Finset.univ.image u ∧ i ≠ j ∧
        ∀ Y : Finset ℕ, Y.card < I.g →
          ∃ Q, IsPath ((D.deleteVerts (d.WW I (Finset.univ.image u) \
              (starts (d.ears i) ∪ ends (d.ears j)))).deleteVerts Y) Q ∧
            IsXYPath (starts (d.ears i)) (ends (d.ears j)) Q := by
  have hF := oI_range.hF
  refine ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, oU n1,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    oU_n0_ne_n1, fun Y hY => ⟨[xv 0 0, yv 1 0], ?_, ?_⟩⟩
  · have hY0 : Y = ∅ := Finset.card_eq_zero.1 (by have : oI.g = 1 := rfl; omega)
    subst hY0
    rw [oU_n0, oU_n1, oE_lt (by norm_num), oE_lt (by norm_num), Paper.Lib.isPath_deleteVerts_iff,
      Paper.Lib.isPath_deleteVerts_iff]
    refine ⟨⟨isPath_x0_y1, fun v hv hvW => ?_⟩, fun v _ hv => Finset.notMem_empty v hv⟩
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hvW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact hvW.2.1 (xv_mem_starts (by omega))
    · exact hvW.2.2 (yv_mem_ends (by omega))
  · rw [oU_n0, oU_n1, oE_lt (by norm_num), oE_lt (by norm_num)]
    exact ⟨⟨xv 0 0, xv_mem_starts (by omega), rfl⟩, ⟨yv 1 0, yv_mem_ends (by omega), rfl⟩⟩

/-- Partial witness for `lem_prep_open_system.step_4`: the open setting without "no good path", `i = 0`,
`j = 1`, `Y = ∅`. -/
theorem lem_prep_open_system_step_4_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ i j : Fin I.r, i ∈ Finset.univ.image u ∧ j ∈ Finset.univ.image u ∧ i ≠ j ∧
        ∃ Y : Finset ℕ, Y.card < I.g :=
  ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, oU n1,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    oU_n0_ne_n1, ∅, by rw [Finset.card_empty]; show 0 < 1; norm_num⟩

/-- Partial witness for `lem_prep_open_system.step_5_meet_Y`: the open setting without "no good path",
the index `0`, `Y = ∅`. -/
theorem lem_prep_open_system_step_5_meet_Y_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ (_ : Fin I.r) (Y : Finset ℕ), Y.card < I.g :=
  ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, ∅, by rw [Finset.card_empty]; show 0 < 1; norm_num⟩

/-- Partial witness for `lem_prep_open_system.step_5_bad_pairs` and `lem_prep_open_system.step_5`: the
open setting without "no good path", the adjacent indices `0, 1` of `Ξ'`, `Y = ∅`. -/
theorem lem_prep_open_system_step_5_bad_pairs_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ x y : Fin I.r, Ξ'.Adj x y ∧ ∃ Y : Finset ℕ, Y.card < I.g :=
  ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, oU n1,
    oXi'_adj (by rw [oU_n0]; norm_num) (by rw [oU_n1]; norm_num) oU_n0_ne_n1, ∅, by rw [Finset.card_empty]; show 0 < 1; norm_num⟩

/-- Partial witness for `lem_prep_open_system.step_5` (the hypotheses of `step_5_bad_pairs`). -/
theorem lem_prep_open_system_step_5_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ x y : Fin I.r, Ξ'.Adj x y ∧ ∃ Y : Finset ℕ, Y.card < I.g :=
  lem_prep_open_system_step_5_bad_pairs_hyps

/-- Partial witness for `lem_prep_open_system.step_6`: the open setting without "no good path", `i = 0`,
`j = 1`, `Y = ∅`, the path `x = (0, 1)` of `Ξ'` (no inner index), and for its only pair the ears
`P_{0,0}`, `P_{1,0}`, which meet at a hub vertex outside the chosen segments. -/
theorem lem_prep_open_system_step_6_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ i j : Fin I.r, i ∈ Finset.univ.image u ∧ j ∈ Finset.univ.image u ∧ i ≠ j ∧
      ∃ Y : Finset ℕ, Y.card < I.g ∧
      ∃ x : List (Fin I.r), x.head? = some i ∧ x.getLast? = some j ∧ x.Nodup ∧
        x.IsChain (fun a b => Ξ'.Adj a b) ∧
        (∀ y ∈ (x.drop 1).dropLast, y ∈ Ξ'.verts ∧ y ∉ Finset.univ.image u ∧
          Disjoint (d.cseg I y).toFinset Y) ∧
        (∀ a b, [a, b] <:+: x → ∃ e ∈ d.ears a, ∃ e' ∈ d.ears b, Disjoint e.toFinset Y ∧
          Disjoint e'.toFinset Y ∧ ∃ v ∈ e, v ∈ e' ∧ v ∉ d.WWall I) := by
  have hF := oI_range.hF
  have h01 := oU_n0_ne_n1
  refine ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, oU n1,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    h01, ∅, by rw [Finset.card_empty]; show 0 < 1; norm_num, [oU n0, oU n1], rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.mem_singleton]; exact ⟨h01, List.nodup_singleton _⟩
  · rw [List.isChain_cons_cons]
    exact ⟨oXi'_adj (by rw [oU_n0]; norm_num) (by rw [oU_n1]; norm_num) h01, List.isChain_singleton _⟩
  · intro y hy; simp at hy
  · intro a b hab
    have heq := hab.eq_of_length rfl
    simp only [List.cons.injEq, and_true] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨c, hc, h1, h2⟩ := onEar_meet (s := 0) (t := 1) (k := 0) (k' := 0) oG_pos (by norm_num)
      (by norm_num) (by norm_num) oG_pos oG_pos
    rw [oU_n0, oU_n1, oE_lt (by norm_num), oE_lt (by norm_num)]
    refine ⟨hubPath 0 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩, hubPath 1 0,
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_right _, oB + c, ?_, ?_, hub_not_mem_WWall (by omega)⟩
    · rw [mem_hubPath]; exact Or.inr (Or.inl (mem_hubPart.2 ⟨c, hc, h1, rfl⟩))
    · rw [mem_hubPath]; exact Or.inr (Or.inl (mem_hubPart.2 ⟨c, hc, h2, rfl⟩))

/-- Second partial witness for `lem_prep_open_system.step_6`, with an inner index: the open setting
without "no good path", `i = 0`, `j = 1`, `Y = ∅`, the path `x = (0, 2, 1)` of `Ξ'`, whose inner index
`2` is a vertex of `Ξ'` that is not an image of `u` (its segment `W_2` avoids `Y = ∅`), and for its pairs
`(0,2)` and `(2,1)` the ears `P_{0,0}`, `P_{2,0}` and `P_{2,0}`, `P_{1,0}`, which meet at hub vertices
outside the chosen segments. So the clause on inner indices is met by an index, not vacuously; the last
conjunct, which is not a hypothesis of the statement, records that `x` has an inner entry. -/
theorem lem_prep_open_system_step_6_hyps_inner :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ i j : Fin I.r, i ∈ Finset.univ.image u ∧ j ∈ Finset.univ.image u ∧ i ≠ j ∧
      ∃ Y : Finset ℕ, Y.card < I.g ∧
      ∃ x : List (Fin I.r), x.head? = some i ∧ x.getLast? = some j ∧ x.Nodup ∧
        x.IsChain (fun a b => Ξ'.Adj a b) ∧
        (∀ y ∈ (x.drop 1).dropLast, y ∈ Ξ'.verts ∧ y ∉ Finset.univ.image u ∧
          Disjoint (d.cseg I y).toFinset Y) ∧
        (∀ a b, [a, b] <:+: x → ∃ e ∈ d.ears a, ∃ e' ∈ d.ears b, Disjoint e.toFinset Y ∧
          Disjoint e'.toFinset Y ∧ ∃ v ∈ e, v ∈ e' ∧ v ∉ d.WWall I) ∧
        (x.drop 1).dropLast ≠ [] := by
  have hF := oI_range.hF
  have h01 := oU_n0_ne_n1
  have h02 : oU n0 ≠ v2 := fun h => by simpa [oU_n0, v2_val] using congrArg Fin.val h
  have h21 : v2 ≠ oU n1 := fun h => by simpa [oU_n1, v2_val] using congrArg Fin.val h
  have hmeet : ∀ s t : ℕ, s < 4 → t < 4 → s ≠ t → ∃ e ∈ oData.ears s, ∃ e' ∈ oData.ears t,
      Disjoint e.toFinset (∅ : Finset ℕ) ∧ Disjoint e'.toFinset (∅ : Finset ℕ) ∧
        ∃ v ∈ e, v ∈ e' ∧ v ∉ oData.WWall oI := by
    intro s t hs ht hst
    obtain ⟨c, hc, h1, h2⟩ := onEar_meet (s := s) (t := t) (k := 0) (k' := 0) oG_pos hs ht hst
      oG_pos oG_pos
    rw [oE_lt hs, oE_lt ht]
    refine ⟨hubPath s 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩, hubPath t 0,
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), rfl⟩, Finset.disjoint_empty_right _,
      Finset.disjoint_empty_right _, oB + c, ?_, ?_, hub_not_mem_WWall (by omega)⟩
    · rw [mem_hubPath]; exact Or.inr (Or.inl (mem_hubPart.2 ⟨c, hc, h1, rfl⟩))
    · rw [mem_hubPath]; exact Or.inr (Or.inl (mem_hubPart.2 ⟨c, hc, h2, rfl⟩))
  refine ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, oU n1,
    Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
    h01, ∅, by rw [Finset.card_empty]; show 0 < 1; norm_num, [oU n0, v2, oU n1], rfl, rfl, ?_, ?_, ?_,
    ?_, List.cons_ne_nil _ _⟩
  · simp [List.nodup_cons, h02, h01, h21]
  · rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨oXi'_adj (by rw [oU_n0]; norm_num) (by rw [v2_val]; norm_num) h02,
      oXi'_adj (by rw [v2_val]; norm_num) (by rw [oU_n1]; norm_num) h21, List.isChain_singleton _⟩
  · intro y hy
    have hy' : y = v2 := by simpa using hy
    subst hy'
    exact ⟨by rw [oXi'_verts, mem_S4, v2_val]; norm_num, v2_not_mem_image,
      Finset.disjoint_empty_right _⟩
  · intro a b hab
    rcases infix_pair_three hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [oU_n0, v2_val]; exact hmeet 0 2 (by norm_num) (by norm_num) (by norm_num)
    · rw [oU_n1, v2_val]; exact hmeet 2 1 (by norm_num) (by norm_num) (by norm_num)

/-- Partial witness for `lem_prep_open_system.step_7`: the open setting without "no good path" and the pair
`(0,1) ∈ 𝒥`. -/
theorem lem_prep_open_system_step_7_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ hh, hh ∈ J :=
  ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, (n0, n1), by decide⟩

/-- Partial witness for `lem_prep_open_system.step_8_ears_subpaths`: the open setting without "no good
path" and the index `0`. -/
theorem lem_prep_open_system_step_8_ears_subpaths_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ _ : Fin I.r, True :=
  ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, oU n0, trivial⟩

/-- Partial witness for `lem_prep_open_system.step_8`: the open setting without "no good path", the pair
`(0,1) ∈ 𝒥`, and the linkage consisting of the arc from the start `x_{0,0}` of an ear of `W_0` to the end
`y_{1,0}` of an ear of `W_1`. -/
theorem lem_prep_open_system_step_8_hyps :
    ∃ (D : Digraph ℕ) (I : PrepInput ℕ) (J : Finset (Fin I.n × Fin I.n)) (d : PrepData ℕ)
      (Ξ' : (d.Xi I).Subgraph) (u : Fin I.n → Fin I.r), OpenButGood D I J d Ξ' u ∧
      ∃ hh ∈ J, ∃ C, IsXYLinkage D (starts (d.ears (u hh.1))) (ends (d.ears (u hh.2))) C := by
  have hF := oI_range.hF
  refine ⟨oD, oI, oJ, oData, oXi', oU, oOpenButGood, (n0, n1), by decide, {[xv 0 0, yv 1 0]}, ?_, ?_⟩
  · refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
    · rw [Finset.mem_singleton] at hQ; rw [hQ]; exact isPath_x0_y1
    · rw [Finset.coe_singleton, Set.mem_singleton_iff] at hQ hQ'
      exact absurd (hQ.trans hQ'.symm) hne
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    show IsXYPath (starts (oData.ears (oU n0))) (ends (oData.ears (oU n1))) _
    rw [oU_n0, oU_n1, oE_lt (by norm_num), oE_lt (by norm_num)]
    exact ⟨⟨xv 0 0, xv_mem_starts (by omega), rfl⟩, ⟨yv 1 0, yv_mem_ends (by omega), rfl⟩⟩

example (h : Paper.Statements.lem_prep_open_system) : True := by
  obtain ⟨D, I, J, d, h₁, h₂, h₃⟩ := lem_prep_open_system_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ => h ℕ D I J d ((isPrepStanding_iff D I J).2 ⟨h₁, hng⟩) h₂ h₃
  trivial

example (h : Paper.Statements.lem_prep_open_system.carriers) : True := by
  obtain ⟨D, I, J, d, h₁, h₂, h₃⟩ := lem_prep_open_system_carriers_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ => h ℕ D I J d ((isPrepStanding_iff D I J).2 ⟨h₁, hng⟩) h₂ h₃
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_1) : True := by
  obtain ⟨D, I, J, d, h₁, h₂, Ξ', h₃⟩ := lem_prep_open_system_step_1_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d ((isPrepStanding_iff D I J).2 ⟨h₁, hng⟩) h₂ Ξ' h₃
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_2) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁⟩ := lem_prep_open_system_step_2_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ => h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng)
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_3) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, i, j, hi, hj, hij, hY⟩ := lem_prep_open_system_step_3_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) i j hi hj hij hY
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_4) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, i, j, hi, hj, hij, Y, hY⟩ := lem_prep_open_system_step_4_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) i j hi hj hij Y hY
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_5_meet_Y) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, x, Y, hY⟩ := lem_prep_open_system_step_5_meet_Y_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ => h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) x Y hY
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_5_bad_pairs) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, x, y, hxy, Y, hY⟩ := lem_prep_open_system_step_5_bad_pairs_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) x y hxy Y hY
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_5) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, x, y, hxy, Y, hY⟩ := lem_prep_open_system_step_5_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) x y hxy Y hY
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_6) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, i, j, hi, hj, hij, Y, hY, x, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆⟩ :=
    lem_prep_open_system_step_6_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) i j hi hj hij Y hY x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_6) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, i, j, hi, hj, hij, Y, hY, x, hx₁, hx₂, hx₃, hx₄, hx₅, hx₆, -⟩ :=
    lem_prep_open_system_step_6_hyps_inner
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) i j hi hj hij Y hY x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_7) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, hh, hhJ⟩ := lem_prep_open_system_step_7_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ => h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) hh hhJ
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_8_ears_subpaths) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, t, -⟩ := lem_prep_open_system_step_8_ears_subpaths_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ => h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) t
  trivial

example (h : Paper.Statements.lem_prep_open_system.step_8) : True := by
  obtain ⟨D, I, J, d, Ξ', u, h₁, hh, hhJ, C, hC⟩ := lem_prep_open_system_step_8_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d Ξ' u (isOpenSetting_of h₁ hng) hh hhJ C hC
  trivial

/-- `lem_prep_closed.step_4_on_segment` applied to its partial witness
(`lem_prep_closed_step_4_on_segment_hyps`, in `Paper.Checks.PrepConstruction`), with the clause "no good
path" of the closed setting added as a hypothesis. -/
example (h : Paper.Statements.lem_prep_closed.step_4_on_segment) : True := by
  obtain ⟨D, I, J, d, S, S', e, h₁, h₂, h₃, h₄, h₅, h₆, h₇, b, hb, x, y, hx, hy⟩ :=
    lem_prep_closed_step_4_on_segment_hyps
  have _ := fun hng : ¬ HasGoodWLPath D I.w I.ℓ =>
    h ℕ D I J d S S' e ((isClosedSetting_iff D I J d S S' e).2 ⟨⟨h₁, hng⟩, h₂, h₃, h₄, h₅, h₆, h₇⟩)
      b hb x y hx hy
  trivial

end Paper.Checks
