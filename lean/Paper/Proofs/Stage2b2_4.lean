import Paper.Statements.Stage2b
import Paper.Statements.Stage2a
import Paper.Statements.Density
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage2b2
import Paper.Lib.Stage2b1

/-!
# Proofs of Section 12, second half, part 2: the return walks of the proof of `thm:closing`

One theorem `Paper.Proofs.X` for each of the claims `thm_closing.step_walks`,
`thm_closing.step_visit_ends`, `thm_closing.step_congestion` and `thm_closing.step_in_barD` (lines
7973-7992), whose hypotheses are the claims that the paper's proof of `X` uses.

The return walks are `Λ = X_j[b_j,x_j] · M · Y_k[y_k,y'_k] · M' · X'_m[x'_m,c_m]`: the private lemma
`walk_structure` describes every member of `returnWalks` in this form, from the precedences and the
equalities of starts and ends of `thm_closing.step_walks`.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage2b2

variable {V : Type} [DecidableEq V]

/-- The ends of the concatenations of a first piece `F`, a path `P1`, a middle piece `N`, a path `P2` and
a last piece `L`, walks of a digraph `G` each starting at the end of the previous one
(`sec_prelim_digraphs.concat_wd`, which is an argument). -/
private theorem chain_facts (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {G : Digraph V}
    {F P1 N P2 L : List V} {b x y y' x' c : V}
    (wF : IsWalk G F) (wP1 : IsWalk G P1) (wN : IsWalk G N) (wP2 : IsWalk G P2) (wL : IsWalk G L)
    (sF : StartsAt F b) (eF : EndsAt F x) (s1 : StartsAt P1 x) (e1 : EndsAt P1 y)
    (sN : StartsAt N y) (eN : EndsAt N y') (s2 : StartsAt P2 y') (e2 : EndsAt P2 x')
    (sL : StartsAt L x') (eL : EndsAt L c) :
    EndsAt (concat F P1) y ∧ EndsAt (concat (concat F P1) N) y' ∧
      EndsAt (concat (concat (concat F P1) N) P2) x' ∧
      IsWalk G (concat (concat (concat (concat F P1) N) P2) L) ∧
      StartsAt (concat (concat (concat (concat F P1) N) P2) L) b ∧
      EndsAt (concat (concat (concat (concat F P1) N) P2) L) c := by
  obtain ⟨w1, st1, en1⟩ := hC V G F P1 x wF wP1 eF s1
  obtain ⟨w2, st2, en2⟩ := hC V G _ N y w1 wN (en1 y e1) sN
  obtain ⟨w3, st3, en3⟩ := hC V G _ P2 y' w2 wP2 (en2 y' eN) s2
  obtain ⟨w4, st4, en4⟩ := hC V G _ L x' w3 wL (en3 x' e2) sL
  exact ⟨en1 y e1, en2 y' eN, en3 x' e2, w4, st4 b (st3 b (st2 b (st1 b sF))), en4 c eL⟩

/-- The shape of the return walks: every member of `returnWalks` is the concatenation of a first piece,
a path of `𝓜`, a middle piece, a path of `𝓜'` and a last piece, each starting at the end of the
previous one. The pieces and the paths of `𝓜`, `𝓜'` are walks of some digraph `G`, and the ends of
their concatenations are given by `sec_prelim_digraphs.concat_wd` (an argument). -/
private theorem walk_structure (hC : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (τ : Stage2Slab V) (c : ReturnChoice V) (tm : Terminals V)
    (M M' : Finset (List V)) (G : Digraph V)
    (hF : ∀ j ∈ Finset.Icc 1 τ.w0, StartsAt (subpath (c.X j) (c.bv j) (tm.x j)) (c.bv j) ∧
      EndsAt (subpath (c.X j) (c.bv j) (tm.x j)) (tm.x j) ∧
      IsWalk G (subpath (c.X j) (c.bv j) (tm.x j)))
    (hN : ∀ k ∈ Finset.Icc 1 τ.w0, StartsAt (subpath (c.Y k) (tm.y k) (tm.y' k)) (tm.y k) ∧
      EndsAt (subpath (c.Y k) (tm.y k) (tm.y' k)) (tm.y' k) ∧
      IsWalk G (subpath (c.Y k) (tm.y k) (tm.y' k)))
    (hL : ∀ m ∈ Finset.Icc 1 τ.w0, StartsAt (subpath (c.X' m) (tm.x' m) (c.cv m)) (tm.x' m) ∧
      EndsAt (subpath (c.X' m) (tm.x' m) (c.cv m)) (c.cv m) ∧
      IsWalk G (subpath (c.X' m) (tm.x' m) (c.cv m)))
    (hMw : ∀ P ∈ M, IsWalk G P) (hM'w : ∀ P ∈ M', IsWalk G P)
    (e1 : starts M = ends (τ.firstPieces c tm)) (e2 : starts (τ.middlePieces c tm) = ends M)
    (e3 : starts M' = ends (τ.middlePieces c tm)) (e4 : starts (τ.lastPieces c tm) = ends M') :
    ∀ Λ ∈ τ.returnWalks c tm M M', ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M, ∃ k ∈ Finset.Icc 1 τ.w0,
      ∃ P2 ∈ M', ∃ m ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) ∧ EndsAt P1 (tm.y k) ∧
        StartsAt P2 (tm.y' k) ∧ EndsAt P2 (tm.x' m) ∧
        Λ = concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m)) := by
  have endsAt_eq : ∀ {Q : List V} {a b : V}, EndsAt Q a → EndsAt Q b → a = b :=
    fun ha hb => Option.some.inj (ha.symm.trans hb)
  have startsAt_eq : ∀ {Q : List V} {a b : V}, StartsAt Q a → StartsAt Q b → a = b :=
    fun ha hb => Option.some.inj (ha.symm.trans hb)
  have lastEx : ∀ P : List V, P ≠ [] → ∃ e, EndsAt P e := by
    intro P hP; exact ⟨P.getLast hP, List.getLast?_eq_some_getLast hP⟩
  have hMne : ∀ P ∈ M, P ≠ [] := fun P hP => (hMw P hP).1
  have hM'ne : ∀ P ∈ M', P ≠ [] := fun P hP => (hM'w P hP).1
  -- walks and ends of the partial concatenations
  have c1 : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ P1 ∈ M, StartsAt P1 (tm.x j) →
      IsWalk G (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1) ∧
      ∀ e, EndsAt P1 e → EndsAt (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1) e := by
    intro j hj P1 hP1 hs
    obtain ⟨w, -, en⟩ := hC V G _ _ _ (hF j hj).2.2 (hMw P1 hP1) (hF j hj).2.1 hs
    exact ⟨w, en⟩
  have c2 : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ P1 ∈ M, ∀ k ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) →
      EndsAt P1 (tm.y k) →
      IsWalk G (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
        (subpath (c.Y k) (tm.y k) (tm.y' k))) ∧
      EndsAt (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
        (subpath (c.Y k) (tm.y k) (tm.y' k))) (tm.y' k) := by
    intro j hj P1 hP1 k hk hs hy
    obtain ⟨w1, en1⟩ := c1 j hj P1 hP1 hs
    obtain ⟨w, -, en⟩ := hC V G _ _ _ w1 (hN k hk).2.2 (en1 _ hy) (hN k hk).1
    exact ⟨w, en _ (hN k hk).2.1⟩
  have c3 : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ P1 ∈ M, ∀ k ∈ Finset.Icc 1 τ.w0, ∀ P2 ∈ M',
      StartsAt P1 (tm.x j) → EndsAt P1 (tm.y k) → StartsAt P2 (tm.y' k) → ∀ e, EndsAt P2 e →
      EndsAt (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
        (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) e := by
    intro j hj P1 hP1 k hk P2 hP2 hs hy hs2 e he
    obtain ⟨w2, en2⟩ := c2 j hj P1 hP1 k hk hs hy
    exact (hC V G _ _ _ w2 (hM'w P2 hP2) en2 hs2).2.2 e he
  -- stage 1
  have h1 : ∀ Λ1 ∈ famConcat (τ.firstPieces c tm) M, ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M,
      StartsAt P1 (tm.x j) ∧ Λ1 = concat (subpath (c.X j) (c.bv j) (tm.x j)) P1 := by
    intro Λ1 h
    obtain ⟨Q, hQ, e, he, R, hR, hRs, rfl⟩ := mem_famConcat h (by
      intro Q hQ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
      refine ⟨tm.x j, (hF j hj).2.1, ?_⟩
      have : tm.x j ∈ starts M := by
        rw [e1]; exact Paper.Lib.mem_ends_of_endsAt (Finset.mem_image_of_mem _ hj) (hF j hj).2.1
      exact Paper.Lib.mem_starts.mp this)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
    have := endsAt_eq he (hF j hj).2.1
    subst this
    exact ⟨j, hj, R, hR, hRs, rfl⟩
  -- stage 2
  have h2 : ∀ Λ2 ∈ famConcat (famConcat (τ.firstPieces c tm) M) (τ.middlePieces c tm),
      ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M, ∃ k ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) ∧
        EndsAt P1 (tm.y k) ∧ Λ2 = concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k)) := by
    intro Λ2 h
    obtain ⟨Q, hQ, e, he, R, hR, hRs, rfl⟩ := mem_famConcat h (by
      intro Q hQ
      obtain ⟨j, hj, P1, hP1, hs, rfl⟩ := h1 Q hQ
      obtain ⟨e, he⟩ := lastEx P1 (hMne P1 hP1)
      refine ⟨e, (c1 j hj P1 hP1 hs).2 e he, ?_⟩
      have : e ∈ starts (τ.middlePieces c tm) := by
        rw [e2]; exact Paper.Lib.mem_ends_of_endsAt hP1 he
      exact Paper.Lib.mem_starts.mp this)
    obtain ⟨j, hj, P1, hP1, hs, rfl⟩ := h1 Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨e', he'⟩ := lastEx P1 (hMne P1 hP1)
    have hee : e = e' := endsAt_eq he ((c1 j hj P1 hP1 hs).2 e' he')
    have hey : e = tm.y k := startsAt_eq hRs (hN k hk).1
    subst hee
    refine ⟨j, hj, P1, hP1, k, hk, hs, hey ▸ he', rfl⟩
  -- stage 3
  have h3 : ∀ Λ3 ∈ famConcat (famConcat (famConcat (τ.firstPieces c tm) M) (τ.middlePieces c tm)) M',
      ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M, ∃ k ∈ Finset.Icc 1 τ.w0, ∃ P2 ∈ M',
        StartsAt P1 (tm.x j) ∧ EndsAt P1 (tm.y k) ∧ StartsAt P2 (tm.y' k) ∧
        Λ3 = concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2 := by
    intro Λ3 h
    obtain ⟨Q, hQ, e, he, R, hR, hRs, rfl⟩ := mem_famConcat h (by
      intro Q hQ
      obtain ⟨j, hj, P1, hP1, k, hk, hs, hy, rfl⟩ := h2 Q hQ
      refine ⟨tm.y' k, (c2 j hj P1 hP1 k hk hs hy).2, ?_⟩
      have : tm.y' k ∈ starts M' := by
        rw [e3]; exact Paper.Lib.mem_ends_of_endsAt (Finset.mem_image_of_mem _ hk) (hN k hk).2.1
      exact Paper.Lib.mem_starts.mp this)
    obtain ⟨j, hj, P1, hP1, k, hk, hs, hy, rfl⟩ := h2 Q hQ
    have hee : e = tm.y' k := endsAt_eq he (c2 j hj P1 hP1 k hk hs hy).2
    subst hee
    exact ⟨j, hj, P1, hP1, k, hk, R, hR, hs, hy, hRs, rfl⟩
  -- stage 4
  intro Λ hΛ
  unfold Stage2Slab.returnWalks at hΛ
  obtain ⟨Q, hQ, e, he, R, hR, hRs, rfl⟩ := mem_famConcat hΛ (by
    intro Q hQ
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, hs, hy, hs2, rfl⟩ := h3 Q hQ
    obtain ⟨e, he⟩ := lastEx P2 (hM'ne P2 hP2)
    refine ⟨e, c3 j hj P1 hP1 k hk P2 hP2 hs hy hs2 e he, ?_⟩
    have : e ∈ starts (τ.lastPieces c tm) := by
      rw [e4]; exact Paper.Lib.mem_ends_of_endsAt hP2 he
    exact Paper.Lib.mem_starts.mp this)
  obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, hs, hy, hs2, rfl⟩ := h3 Q hQ
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨e', he'⟩ := lastEx P2 (hM'ne P2 hP2)
  have hee : e = e' := endsAt_eq he (c3 j hj P1 hP1 k hk P2 hP2 hs hy hs2 e' he')
  have hex : e = tm.x' m := startsAt_eq hRs (hL m hm).1
  subst hee
  exact ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs, hy, hs2, hex ▸ he', rfl⟩

/-- The windows of the layout are non-empty intervals of `[1, ℓ']` (from `sec_stage2_slab.layout_bounds`). -/
private theorem window_bounds' (τ : Stage2Slab V)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds) (t k : ℕ) (ht : t ≤ τ.cP + 1)
    (hk : k < τ.b) :
    (τ.layout.window t k).1 ≤ (τ.layout.window t k).2 ∧ (τ.layout.window t k).2 ≤ τ.ℓ' := by
  obtain ⟨h1, h2, -⟩ := hlb V τ.toStage2Setting
  have hg : τ.layout.g = τ.cG := by
    simp only [Stage2Setting.layout, LayoutParams.g, Stage2Setting.cG, closingG, closingL]
  have hper : τ.layout.period = τ.b * τ.cG + τ.s := by
    simp only [LayoutParams.period, hg]; rfl
  have hbnd : ((τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s : ℕ) < τ.ℓ' := by
    have : (((τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s : ℕ) : ℝ) < τ.ℓ' := by
      push_cast; linarith
    exact_mod_cast this
  simp only [LayoutParams.window, hper, hg]
  have hG1 : 1 ≤ τ.cG := by
    have := τ.hw
    unfold Stage2Setting.cG closingG closingH0 closingL
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · nlinarith
  · have e1 : t * (τ.b * τ.cG + τ.s) ≤ (τ.cP + 1) * (τ.b * τ.cG + τ.s) := Nat.mul_le_mul_right _ ht
    have e2 : (k + 1) * τ.cG ≤ τ.b * τ.cG := Nat.mul_le_mul_right _ hk
    have e3 : (τ.cP + 1) * (τ.b * τ.cG + τ.s) + τ.b * τ.cG =
        (τ.cP + 2) * τ.b * τ.cG + (τ.cP + 1) * τ.s := by ring
    omega

/-- The windows `U`, `U'` are windows of the layout (`0 ≤ t ≤ P+1`, `k < b`). -/
private theorem U_window' (τ : Stage2Slab V) (side : Bool) :
    (τ.tU side ≤ τ.cP + 1 ∧ τ.kU side < τ.b) ∧ (τ.tU' side ≤ τ.cP + 1 ∧ τ.kU' side < τ.b) := by
  cases side
  · exact ⟨⟨le_rfl, τ.hkc.2.1⟩, ⟨Nat.zero_le _, τ.hk0.2.1⟩⟩
  · exact ⟨⟨Nat.zero_le _, τ.hk0.2.1⟩, ⟨le_rfl, τ.hkc.2.1⟩⟩

/-- The families `𝓧` and `𝓨` consist of paths of `D(𝓡₀ ∪ D₀)` and are pairwise disjoint (the rows lie
in `D(𝓡₀ ∪ D₀)` and form a linkage, `sec_stage2_linkages.rows_order`; the retained forward paths form a
linkage of `D₀`, `def_slab.Fret_linkage`). -/
private theorem XY_facts (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage) (τ : Stage2Slab V) (side : Bool) :
    (∀ Q ∈ τ.Xfam side, IsPath (linkUnion τ.R0 τ.D0) Q) ∧
    (∀ Q ∈ τ.Yfam side, IsPath (linkUnion τ.R0 τ.D0) Q) ∧
    (τ.Xfam side : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) ∧
    (τ.Yfam side : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) := by
  have hp := goodRows_Fret_isPath hro hFr τ
  obtain ⟨hg, hf⟩ := goodRows_Fret_pairwise hro hFr τ
  have hpg : ∀ Q ∈ τ.goodRows, IsPath (linkUnion τ.R0 τ.D0) Q :=
    fun Q hQ => hp Q (Finset.mem_union_left _ hQ)
  have hpf : ∀ Q ∈ τ.Fret, IsPath (linkUnion τ.R0 τ.D0) Q :=
    fun Q hQ => hp Q (Finset.mem_union_right _ hQ)
  cases side
  · exact ⟨hpf, hpg, hf, hg⟩
  · exact ⟨hpg, hpf, hg, hf⟩

/-- Two members `f j`, `f j'` (`j, j' ∈ [1,w₀]`, `f` injective there) of a pairwise disjoint family that
share a vertex have the same index. -/
private theorem idx_eq_of_mem {F : Finset (List V)} {f : ℕ → List V} {n : ℕ}
    (hd : (F : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset))
    (hf : ∀ j ∈ Finset.Icc 1 n, f j ∈ F) (hinj : Set.InjOn f (Finset.Icc 1 n : Set ℕ))
    {j j' : ℕ} (hj : j ∈ Finset.Icc 1 n) (hj' : j' ∈ Finset.Icc 1 n) {v : V} (hv : v ∈ f j)
    (hv' : v ∈ f j') : j = j' := by
  by_contra hne
  have hne' : f j ≠ f j' := fun e => hne (hinj (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj') e)
  exact Finset.disjoint_left.mp (hd (hf j hj) (hf j' hj') hne') (List.mem_toFinset.mpr hv)
    (List.mem_toFinset.mpr hv')

/-- Proof of `thm:closing` (lines 7973-7981). Besides the claims cited in the paper's proof, the proof
uses tacitly: that a linkage of order `w₀` from a set of `w₀` terminals to a set of `w₀` terminals starts
at every terminal of the first set and ends at every terminal of the second (`obs_full_linkage`, applied
to `𝓜` and `𝓜'`), which the paper uses in "Let `M_j` and `M'_j` be the paths of `𝓜` and of `𝓜'` that
start at `x_j` and at `y'_j`" and in "These walks have distinct ends in `{c₁,…,c_{w₀}}`"; that the bands `B_p`, `p ≤ 2w₀ ≤ h₀`, exist (`sec_stage2_slab.bands_exist`) and lie in their
window (the definition of the layout, `Paper.Lib.Stage2b1.band_sub_window`), so that the terminals lie
in `U` and `U'`; that the windows lie in `[0, ℓ']` (`sec_stage2_slab.layout_bounds`), so that the paths
of `𝓜` and `𝓜'` are walks of `D`; that the rows lie in `D(𝓡₀ ∪ D₀)` and form a linkage
(`sec_stage2_linkages.rows_order`) and that the retained forward paths form a linkage
(`def_slab.Fret_linkage`); that `D(𝓡₀ ∪ D₀)` and `D₀` are subgraphs of `D`, as paths of `D` are
subgraphs (`sec_prelim_digraphs.path_subgraph`); that the displayed subpaths are paths with the named
ends (`sec_prelim_digraphs.subpath_wd`); that the concatenations are walks with the expected ends
(`sec_prelim_digraphs.concat_wd`); and that two paths of a linkage with a common start or a common end
are equal (`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem thm_closing.step_walks (hord : Paper.Statements.thm_closing.step_orders)
    (hfl : Paper.Statements.obs_full_linkage)
    (hrow : Paper.Statements.lem_ordered_middle.om_row)
    (hfwd : Paper.Statements.lem_ordered_middle.om_forward)
    (hbe : Paper.Statements.sec_stage2_slab.bands_exist)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hlde : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.thm_closing.step_walks := by
  intro V _ τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hW, hS, -⟩ := hS1
  obtain ⟨hbv, hcv, hXm, hXinj, hX'm, hX'inj, hYm, hYinj⟩ := hRC
  obtain ⟨hXp, hYp, hXd, hYd⟩ := XY_facts hro hFr τ side
  have hℓ1 : 1 ≤ τ.ℓ := by have := τ.hℓ; omega
  obtain ⟨h6, -⟩ := hbe V τ.toStage2Setting
  have hw0h : 2 * τ.w0 ≤ τ.cH0 := by
    have : τ.w0 = 3 * τ.w := rfl
    change 6 * τ.w ≤ τ.cH0 at h6
    omega
  obtain ⟨⟨htU, hkU⟩, ⟨htU', hkU'⟩⟩ := U_window' τ side
  -- a vertex lying in a band `B_q` (`q ∈ [1, h₀]`) of a window lies in the window
  have hbw : ∀ t k q (v : V), t ≤ τ.cP + 1 → k < τ.b → q ∈ Finset.Icc 1 τ.cH0 →
      τ.LiesIn v (τ.layout.band t k q) → τ.LiesIn v (τ.layout.window t k) := by
    intro t k q v _ _ hq hv
    exact ⟨hv.1, Paper.Lib.Stage2b1.band_sub_window τ.layout t k q (Finset.mem_Icc.1 hq).1
      (Finset.mem_Icc.1 hq).2 hv.2⟩
  have hq1 : ∀ j ∈ Finset.Icc 1 τ.w0, j ∈ Finset.Icc 1 τ.cH0 := by
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  have hq2 : ∀ j ∈ Finset.Icc 1 τ.w0, τ.w0 + j ∈ Finset.Icc 1 τ.cH0 := by
    intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  -- interfaces lie in `Slab`
  have hBslab : ∀ b ∈ p.B τ.ℓ, b ∈ τ.slab := by
    intro b hb
    exact hS (mem_part_of_mem_S p (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩)
      ((hW.2.2.2.2.1 τ.ℓ hℓ1 le_rfl).2.1 hb))
  have hAslab : ∀ a ∈ p.A 1, a ∈ τ.slab := by
    intro a ha
    exact hS (mem_part_of_mem_S p (Finset.mem_Icc.mpr ⟨le_rfl, hℓ1⟩)
      ((hW.2.2.2.2.1 1 le_rfl hℓ1).1 ha))
  have hslabSub : ∀ (Q : List V) (v : V), v ∈ Q → v ∈ τ.slab → v ∈ τ.slabSub Q := by
    intro Q v hv hs
    exact List.mem_filter.mpr ⟨hv, by simpa using hs⟩
  -- slab subpaths of the paths of `𝓨` are non-empty
  have hYne : ∀ Q ∈ τ.Yfam side, ∃ v, v ∈ τ.slabSub Q := by
    intro Q hQ
    have hne : τ.slabSub Q ≠ [] := by
      cases side
      · exact (hrow V τ Q hQ).1.1
      · exact (hfwd V τ Q hQ).1.1
    exact List.exists_mem_of_ne_nil _ hne
  have ho := hord V τ side
  -- (1) the precedences
  have hpx : ∀ j ∈ Finset.Icc 1 τ.w0, Precedes (c.X j) (c.bv j) (tm.x j) := by
    intro j hj
    exact (ho.1 (c.X j) (hXm j hj).1).1 (tm.x j) (hT j hj).1.1
      (hbw _ _ _ _ htU hkU (hq1 j hj) (hT j hj).1.2) (c.bv j)
      (hslabSub _ _ (hXm j hj).2 (hBslab _ (hbv.1 (Finset.mem_coe.mpr hj))))
  have hpy : ∀ k ∈ Finset.Icc 1 τ.w0, Precedes (c.Y k) (tm.y k) (tm.y' k) := by
    intro k hk
    obtain ⟨v, hv⟩ := hYne (c.Y k) (hYm k hk).1
    have a1 := (ho.2 (c.Y k) (hYm k hk).1).1 (tm.y k) (hT k hk).2.1.1
      (hbw _ _ _ _ htU hkU (hq2 k hk) (hT k hk).2.1.2) v hv
    have a2 := (ho.2 (c.Y k) (hYm k hk).1).2 (tm.y' k) (hT k hk).2.2.1.1
      (hbw _ _ _ _ htU' hkU' (hq1 k hk) (hT k hk).2.2.1.2) v hv
    exact Paper.Lib.Precedes.trans (hYp _ (hYm k hk).1).2 a1 a2
  have hpx' : ∀ m ∈ Finset.Icc 1 τ.w0, Precedes (c.X' m) (tm.x' m) (c.cv m) := by
    intro m hm
    exact (ho.1 (c.X' m) (hX'm m hm).1).2 (tm.x' m) (hT m hm).2.2.2.1
      (hbw _ _ _ _ htU' hkU' (hq2 m hm) (hT m hm).2.2.2.2) (c.cv m)
      (hslabSub _ _ (hX'm m hm).2 (hAslab _ (hcv.1 (Finset.mem_coe.mpr hm))))
  -- the pieces: starts, ends, paths of `D`
  have hRD : (linkUnion τ.R0 τ.D0).IsSubgraph τ.D := linkUnion_R0_D0_sub_D hps τ.toStage2Normal
  have piece : ∀ (Q : List V) (u v : V), IsPath (linkUnion τ.R0 τ.D0) Q → u ∈ Q → Precedes Q u v →
      StartsAt (subpath Q u v) u ∧ EndsAt (subpath Q u v) v ∧ IsPath τ.D (subpath Q u v) := by
    intro Q u v hQ hu h
    exact ⟨Paper.Lib.startsAt_subpath' hswd hQ.2 hu (Or.inr h),
      Paper.Lib.endsAt_subpath' hswd hQ.2 hu (Or.inr h),
      Paper.Lib.IsPath.mono hRD (Paper.Lib.IsPath.subpath hswd hQ hu (Or.inr h))⟩
  have hF := fun j (hj : j ∈ Finset.Icc 1 τ.w0) =>
    piece (c.X j) (c.bv j) (tm.x j) (hXp _ (hXm j hj).1) (hXm j hj).2 (hpx j hj)
  have hN := fun k (hk : k ∈ Finset.Icc 1 τ.w0) =>
    piece (c.Y k) (tm.y k) (tm.y' k) (hYp _ (hYm k hk).1) (hT k hk).2.1.1 (hpy k hk)
  have hL := fun m (hm : m ∈ Finset.Icc 1 τ.w0) =>
    piece (c.X' m) (tm.x' m) (c.cv m) (hXp _ (hX'm m hm).1) (hT m hm).2.2.2.1 (hpx' m hm)
  -- the paths of `𝓜` and `𝓜'` are paths of `D`
  have hUD : ∀ t k, t ≤ τ.cP + 1 → k < τ.b → (τ.D0On (τ.layout.window t k)).IsSubgraph τ.D := by
    intro t k ht hk
    obtain ⟨-, b2⟩ := window_bounds' τ hlb t k ht hk
    exact Paper.Lib.IsSubgraph.trans (part_mono τ.nf (Nat.zero_le _) b2) (part_isSubgraph hps τ.hnf)
  have hMD : ∀ P ∈ M, IsPath τ.D P := fun P hP =>
    Paper.Lib.IsPath.mono (hUD _ _ htU hkU) (hM.1.1 P hP)
  have hM'D : ∀ P ∈ M', IsPath τ.D P := fun P hP =>
    Paper.Lib.IsPath.mono (hUD _ _ htU' hkU') (hM'.1.1 P hP)
  -- the terminals are distinct
  have injOf : ∀ (g : ℕ → V) (f : ℕ → List V) (F : Finset (List V)),
      (F : Set (List V)).Pairwise (fun Q Q' => Disjoint Q.toFinset Q'.toFinset) →
      (∀ j ∈ Finset.Icc 1 τ.w0, f j ∈ F ∧ g j ∈ f j) → Set.InjOn f (Finset.Icc 1 τ.w0 : Set ℕ) →
      ((Finset.Icc 1 τ.w0).image g).card = τ.w0 := by
    intro g f F hd hfg hinj
    rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j hj j' hj' he
    exact idx_eq_of_mem hd (fun j hj => (hfg j hj).1) hinj (Finset.mem_coe.mp hj)
      (Finset.mem_coe.mp hj') (hfg j (Finset.mem_coe.mp hj)).2
      (he ▸ (hfg j' (Finset.mem_coe.mp hj')).2)
  have cx := injOf tm.x c.X _ hXd (fun j hj => ⟨(hXm j hj).1, (hT j hj).1.1⟩) hXinj
  have cy := injOf tm.y c.Y _ hYd (fun j hj => ⟨(hYm j hj).1, (hT j hj).2.1.1⟩) hYinj
  have cy' := injOf tm.y' c.Y _ hYd (fun j hj => ⟨(hYm j hj).1, (hT j hj).2.2.1.1⟩) hYinj
  have cx' := injOf tm.x' c.X' _ hXd (fun j hj => ⟨(hX'm j hj).1, (hT j hj).2.2.2.1⟩) hX'inj
  -- (2) starts and ends
  obtain ⟨sM, eM⟩ := hfl V _ _ _ τ.w0 M cx cy hM hMc
  obtain ⟨sM', eM'⟩ := hfl V _ _ _ τ.w0 M' cy' cx' hM' hM'c
  have endsImage : ∀ (f : ℕ → List V) (g : ℕ → V), (∀ j ∈ Finset.Icc 1 τ.w0, EndsAt (f j) (g j)) →
      ends ((Finset.Icc 1 τ.w0).image f) = (Finset.Icc 1 τ.w0).image g := by
    intro f g h
    ext v
    rw [Paper.Lib.mem_ends, Finset.mem_image]
    constructor
    · rintro ⟨Q, hQ, hv⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
      exact ⟨j, hj, Option.some.inj ((h j hj).symm.trans hv)⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨f j, Finset.mem_image_of_mem _ hj, h j hj⟩
  have startsImage : ∀ (f : ℕ → List V) (g : ℕ → V), (∀ j ∈ Finset.Icc 1 τ.w0, StartsAt (f j) (g j)) →
      starts ((Finset.Icc 1 τ.w0).image f) = (Finset.Icc 1 τ.w0).image g := by
    intro f g h
    ext v
    rw [Paper.Lib.mem_starts, Finset.mem_image]
    constructor
    · rintro ⟨Q, hQ, hv⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ
      exact ⟨j, hj, Option.some.inj ((h j hj).symm.trans hv)⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨f j, Finset.mem_image_of_mem _ hj, h j hj⟩
  have e1 : starts M = ends (τ.firstPieces c tm) := by
    rw [sM]; exact (endsImage _ _ (fun j hj => (hF j hj).2.1)).symm
  have e2 : starts (τ.middlePieces c tm) = ends M := by
    rw [eM]; exact startsImage _ _ (fun j hj => (hN j hj).1)
  have e3 : starts M' = ends (τ.middlePieces c tm) := by
    rw [sM']; exact (endsImage _ _ (fun j hj => (hN j hj).2.1)).symm
  have e4 : starts (τ.lastPieces c tm) = ends M' := by
    rw [eM']; exact startsImage _ _ (fun j hj => (hL j hj).1)
  have hstruct := walk_structure hcw τ c tm M M' τ.D
    (fun j hj => ⟨(hF j hj).1, (hF j hj).2.1, (hF j hj).2.2.1⟩)
    (fun k hk => ⟨(hN k hk).1, (hN k hk).2.1, (hN k hk).2.2.1⟩)
    (fun m hm => ⟨(hL m hm).1, (hL m hm).2.1, (hL m hm).2.2.1⟩)
    (fun P hP => (hMD P hP).1) (fun P hP => (hM'D P hP).1) e1 e2 e3 e4
  have endsAt_eq : ∀ {Q : List V} {a b : V}, EndsAt Q a → EndsAt Q b → a = b :=
    fun ha hb => Option.some.inj (ha.symm.trans hb)
  have startsAt_eq : ∀ {Q : List V} {a b : V}, StartsAt Q a → StartsAt Q b → a = b :=
    fun ha hb => Option.some.inj (ha.symm.trans hb)
  -- the first vertex, the last vertex and walks
  have hchain : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ P1 ∈ M, ∀ k ∈ Finset.Icc 1 τ.w0, ∀ P2 ∈ M',
      ∀ m ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) → EndsAt P1 (tm.y k) → StartsAt P2 (tm.y' k) →
      EndsAt P2 (tm.x' m) →
      StartsAt (concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m))) (c.bv j) ∧
      EndsAt (concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m))) (c.cv m) ∧
      IsWalk τ.D (concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m))) := by
    intro j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2
    obtain ⟨-, -, -, hw, hst, hen⟩ := chain_facts hcw (hF j hj).2.2.1 (hMD P1 hP1).1
      (hN k hk).2.2.1 (hM'D P2 hP2).1 (hL m hm).2.2.1 (hF j hj).1 (hF j hj).2.1 hs1 he1 (hN k hk).1
      (hN k hk).2.1 hs2 he2 (hL m hm).1 (hL m hm).2.1
    exact ⟨hst, hen, hw⟩
  have hfacts : ∀ Λ ∈ τ.returnWalks c tm M M', ∃ j ∈ Finset.Icc 1 τ.w0, ∃ m ∈ Finset.Icc 1 τ.w0,
      StartsAt Λ (c.bv j) ∧ EndsAt Λ (c.cv m) ∧ IsWalk τ.D Λ := by
    intro Λ hΛ
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl⟩ := hstruct Λ hΛ
    exact ⟨j, hj, m, hm, hchain j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2⟩
  -- the walk is determined by its first vertex, and by its last vertex
  have hdet : ∀ Λ ∈ τ.returnWalks c tm M M', ∀ Λ' ∈ τ.returnWalks c tm M M',
      (Λ.head? = Λ'.head? ∨ Λ.getLast? = Λ'.getLast?) → Λ = Λ' := by
    intro Λ hΛ Λ' hΛ' hor
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl⟩ := hstruct Λ hΛ
    obtain ⟨j', hj', P1', hP1', k', hk', P2', hP2', m', hm', hs1', he1', hs2', he2', rfl⟩ :=
      hstruct Λ' hΛ'
    obtain ⟨hb, hc, -⟩ := hchain j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2
    obtain ⟨hb', hc', -⟩ := hchain j' hj' P1' hP1' k' hk' P2' hP2' m' hm' hs1' he1' hs2' he2'
    have kk : ∀ {k k' : ℕ}, k ∈ Finset.Icc 1 τ.w0 → k' ∈ Finset.Icc 1 τ.w0 →
        (tm.y k = tm.y k' ∨ tm.y' k = tm.y' k') → k = k' := by
      intro k k' hk hk' h
      rcases h with h | h
      · exact idx_eq_of_mem hYd (fun j hj => (hYm j hj).1) hYinj hk hk' (hT k hk).2.1.1
          (h ▸ (hT k' hk').2.1.1)
      · exact idx_eq_of_mem hYd (fun j hj => (hYm j hj).1) hYinj hk hk' (hT k hk).2.2.1.1
          (h ▸ (hT k' hk').2.2.1.1)
    rcases hor with h | h
    · have hbb : c.bv j = c.bv j' := Option.some.inj (hb.symm.trans (h.trans hb'))
      have hjj : j = j' := hbv.2.1 (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj') hbb
      subst hjj
      have hP1 : P1 = P1' := Paper.Lib.IsLinkage.eq_of_startsAt hlde hM.1 hP1 hP1' hs1 hs1'
      subst hP1
      have hkk : k = k' := kk hk hk' (Or.inl (endsAt_eq he1 he1'))
      subst hkk
      have hP2 : P2 = P2' := Paper.Lib.IsLinkage.eq_of_startsAt hlde hM'.1 hP2 hP2' hs2 hs2'
      subst hP2
      have hmm : m = m' := idx_eq_of_mem hXd (fun j hj => (hX'm j hj).1) hX'inj hm hm'
        (hT m hm).2.2.2.1 ((endsAt_eq he2 he2') ▸ (hT m' hm').2.2.2.1)
      subst hmm
      rfl
    · have hcc : c.cv m = c.cv m' := Option.some.inj (hc.symm.trans (h.trans hc'))
      have hmm : m = m' := hcv.2.1 (Finset.mem_coe.mpr hm) (Finset.mem_coe.mpr hm') hcc
      subst hmm
      have hP2 : P2 = P2' := Paper.Lib.IsLinkage.eq_of_endsAt hlde hM'.1 hP2 hP2' he2 he2'
      subst hP2
      have hkk : k = k' := kk hk hk' (Or.inr (startsAt_eq hs2 hs2'))
      subst hkk
      have hP1 : P1 = P1' := Paper.Lib.IsLinkage.eq_of_endsAt hlde hM.1 hP1 hP1' he1 he1'
      subst hP1
      have hjj : j = j' := idx_eq_of_mem hXd (fun j hj => (hXm j hj).1) hXinj hj hj'
        (hT j hj).1.1 ((startsAt_eq hs1 hs1') ▸ (hT j' hj').1.1)
      subst hjj
      rfl
  -- the number of walks
  have hcard : (τ.returnWalks c tm M M').card = τ.w0 := by
    obtain ⟨g1, e1', hg1⟩ := famConcat_eq_image (τ.firstPieces c tm) M
    obtain ⟨g2, e2', hg2⟩ := famConcat_eq_image (famConcat (τ.firstPieces c tm) M) (τ.middlePieces c tm)
    obtain ⟨g3, e3', hg3⟩ := famConcat_eq_image (famConcat (famConcat (τ.firstPieces c tm) M)
      (τ.middlePieces c tm)) M'
    obtain ⟨g4, e4', hg4⟩ := famConcat_eq_image (famConcat (famConcat (famConcat
      (τ.firstPieces c tm) M) (τ.middlePieces c tm)) M') (τ.lastPieces c tm)
    have hR : τ.returnWalks c tm M M' = (Finset.Icc 1 τ.w0).image
        (fun j => g4 (g3 (g2 (g1 (subpath (c.X j) (c.bv j) (tm.x j)))))) := by
      unfold Stage2Slab.returnWalks
      rw [e4', e3', e2', e1']
      simp only [Stage2Slab.firstPieces, Finset.image_image]
      rfl
    have hhead : ∀ j ∈ Finset.Icc 1 τ.w0,
        (g4 (g3 (g2 (g1 (subpath (c.X j) (c.bv j) (tm.x j)))))).head? = some (c.bv j) := by
      intro j hj
      have n0 := (hF j hj).2.2.1.1
      obtain ⟨n1, h1⟩ := hg1 _ n0
      obtain ⟨n2, h2⟩ := hg2 _ n1
      obtain ⟨n3, h3⟩ := hg3 _ n2
      obtain ⟨-, h4⟩ := hg4 _ n3
      rw [h4, h3, h2, h1]; exact (hF j hj).1
    rw [hR, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro j hj j' hj' he
    have := (hhead j (Finset.mem_coe.mp hj)).symm.trans ((congrArg List.head? he).trans
      (hhead j' (Finset.mem_coe.mp hj')))
    exact hbv.2.1 hj hj' (Option.some.inj this)
  refine ⟨fun j hj => ⟨hpx j hj, hpy j hj, hpx' j hj⟩, e1, e2, e3, e4, hcard, ?_, ?_, ?_, ?_, ?_⟩
  · intro Λ hΛ
    obtain ⟨-, -, -, -, -, -, hw⟩ := hfacts Λ hΛ
    exact hw
  · intro Λ hΛ
    obtain ⟨j, hj, -, -, hb, -, -⟩ := hfacts Λ hΛ
    exact ⟨c.bv j, hbv.1 (Finset.mem_coe.mpr hj), hb⟩
  · intro Λ hΛ Λ' hΛ' h
    exact hdet Λ hΛ Λ' hΛ' (Or.inl h)
  · intro Λ hΛ
    obtain ⟨-, -, m, hm, -, hc, -⟩ := hfacts Λ hΛ
    exact ⟨c.cv m, hcv.1 (Finset.mem_coe.mpr hm), hc⟩
  · intro Λ hΛ Λ' hΛ' h
    exact hdet Λ hΛ Λ' hΛ' (Or.inr h)

/-- The pieces `X_j[b_j,x_j]`, `Y_k[y_k,y'_k]`, `X'_m[x'_m,c_m]` are paths of `D(𝓡₀ ∪ D₀)` with the
expected ends, given the precedences of `thm_closing.step_walks` (with `sec_stage2_linkages.rows_order`,
`def_slab.Fret_linkage` and `sec_prelim_digraphs.subpath_wd` as arguments). -/
private theorem pieces_facts (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (τ : Stage2Slab V) (p : WLData V) (side : Bool) (c : ReturnChoice V)
    (tm : Terminals V) (hRC : τ.IsReturnChoice p side c) (hT : τ.IsTerminals side c tm)
    (hprec : ∀ j ∈ Finset.Icc 1 τ.w0, Precedes (c.X j) (c.bv j) (tm.x j) ∧
      Precedes (c.Y j) (tm.y j) (tm.y' j) ∧ Precedes (c.X' j) (tm.x' j) (c.cv j)) :
    (∀ j ∈ Finset.Icc 1 τ.w0, StartsAt (subpath (c.X j) (c.bv j) (tm.x j)) (c.bv j) ∧
      EndsAt (subpath (c.X j) (c.bv j) (tm.x j)) (tm.x j) ∧
      IsPath (linkUnion τ.R0 τ.D0) (subpath (c.X j) (c.bv j) (tm.x j))) ∧
    (∀ k ∈ Finset.Icc 1 τ.w0, StartsAt (subpath (c.Y k) (tm.y k) (tm.y' k)) (tm.y k) ∧
      EndsAt (subpath (c.Y k) (tm.y k) (tm.y' k)) (tm.y' k) ∧
      IsPath (linkUnion τ.R0 τ.D0) (subpath (c.Y k) (tm.y k) (tm.y' k))) ∧
    (∀ m ∈ Finset.Icc 1 τ.w0, StartsAt (subpath (c.X' m) (tm.x' m) (c.cv m)) (tm.x' m) ∧
      EndsAt (subpath (c.X' m) (tm.x' m) (c.cv m)) (c.cv m) ∧
      IsPath (linkUnion τ.R0 τ.D0) (subpath (c.X' m) (tm.x' m) (c.cv m))) := by
  obtain ⟨-, -, hXm, -, hX'm, -, hYm, -⟩ := hRC
  obtain ⟨hXp, hYp, -, -⟩ := XY_facts hro hFr τ side
  have piece : ∀ (Q : List V) (u v : V), IsPath (linkUnion τ.R0 τ.D0) Q → u ∈ Q → Precedes Q u v →
      StartsAt (subpath Q u v) u ∧ EndsAt (subpath Q u v) v ∧
        IsPath (linkUnion τ.R0 τ.D0) (subpath Q u v) := by
    intro Q u v hQ hu h
    exact ⟨Paper.Lib.startsAt_subpath' hswd hQ.2 hu (Or.inr h),
      Paper.Lib.endsAt_subpath' hswd hQ.2 hu (Or.inr h),
      Paper.Lib.IsPath.subpath hswd hQ hu (Or.inr h)⟩
  exact ⟨fun j hj => piece _ _ _ (hXp _ (hXm j hj).1) (hXm j hj).2 (hprec j hj).1,
    fun k hk => piece _ _ _ (hYp _ (hYm k hk).1) (hT k hk).2.1.1 (hprec k hk).2.1,
    fun m hm => piece _ _ _ (hXp _ (hX'm m hm).1) (hT m hm).2.2.2.1 (hprec m hm).2.2⟩

/-- Proof of `thm:closing` (lines 7983-7987). Tacit uses: the paths of `𝓧` are paths, as the rows and
the retained forward paths are (`sec_stage2_linkages.rows_order`, `def_slab.Fret_linkage`); the pieces
are paths with the named ends (`sec_prelim_digraphs.subpath_wd`); and the walks are the concatenations
of their pieces, each starting at the end of the previous one (`sec_prelim_digraphs.concat_wd`). -/
theorem thm_closing.step_visit_ends (hslab : Paper.Statements.lem_ordered_middle.om_slab)
    (hwk : Paper.Statements.thm_closing.step_walks)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.thm_closing.step_visit_ends := by
  intro V _ τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hprec, e1, e2, e3, e4, -⟩ := hwk V τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hF, hN, hL⟩ := pieces_facts hro hFr hswd τ p side c tm hRC hT hprec
  obtain ⟨hW, hS, -, ⟨hD2a, hD2b⟩, -⟩ := hS1
  obtain ⟨hbv, hcv, hXm, -, hX'm, -, hYm, -⟩ := hRC
  obtain ⟨hXp, hYp, -, -⟩ := XY_facts hro hFr τ side
  -- (i) and (ii)
  have hi : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ v ∈ subpath (c.X j) (c.bv j) (tm.x j),
      v ∈ (p.part 1 τ.ℓ).verts → v = c.bv j := by
    intro j hj v hv hvp
    have hnd := (hXp _ (hXm j hj).1).2
    rcases (Paper.Lib.mem_subpath_iff_precedes hnd (hXm j hj).2 (Or.inr (hprec j hj).1)).mp hv with
      h | h | ⟨h, -⟩
    · exact h
    · subst h
      exact absurd hvp (hD2b _ (hXm j hj).1 _ (hbv.1 (Finset.mem_coe.mpr hj)) _ (hprec j hj).1)
    · exact absurd hvp (hD2b _ (hXm j hj).1 _ (hbv.1 (Finset.mem_coe.mpr hj)) _ h)
  have hii : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ v ∈ subpath (c.X' j) (tm.x' j) (c.cv j),
      v ∈ (p.part 1 τ.ℓ).verts → v = c.cv j := by
    intro j hj v hv hvp
    have hnd := (hXp _ (hX'm j hj).1).2
    rcases (Paper.Lib.mem_subpath_iff_precedes hnd (hT j hj).2.2.2.1 (Or.inr (hprec j hj).2.2)).mp hv
      with h | h | ⟨-, h⟩
    · subst h
      exact absurd hvp (hD2a _ (hX'm j hj).1 _ (hcv.1 (Finset.mem_coe.mpr hj)) _ (hprec j hj).2.2)
    · exact h
    · exact absurd hvp (hD2a _ (hX'm j hj).1 _ (hcv.1 (Finset.mem_coe.mpr hj)) _ h)
  -- (iii)
  have hiii : ∀ Q ∈ τ.middlePieces c tm, Disjoint Q.toFinset (p.part 1 τ.ℓ).verts := by
    intro Q hQ
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.disjoint_of_subset_left
      (fun v hv => List.mem_toFinset.mpr (Paper.Lib.mem_of_mem_subpath (List.mem_toFinset.mp hv)))
      (hYm k hk).2
  -- (iv)
  have hUs : Disjoint (τ.partV (τ.U side)) τ.slab ∧ Disjoint (τ.partV (τ.U' side)) τ.slab := by
    obtain ⟨-, -, -, h0, hc⟩ := hslab V τ
    cases side
    · exact ⟨hc, h0⟩
    · exact ⟨h0, hc⟩
  have hiv : ∀ Q ∈ M ∪ M', Disjoint Q.toFinset τ.slab ∧ Disjoint Q.toFinset (p.part 1 τ.ℓ).verts := by
    intro Q hQ
    have hs : Disjoint Q.toFinset τ.slab := by
      rcases Finset.mem_union.mp hQ with h | h
      · exact Finset.disjoint_of_subset_left
          (fun v hv => (hM.1.1 Q h).1.2.1 v (List.mem_toFinset.mp hv)) hUs.1
      · exact Finset.disjoint_of_subset_left
          (fun v hv => (hM'.1.1 Q h).1.2.1 v (List.mem_toFinset.mp hv)) hUs.2
    exact ⟨hs, Finset.disjoint_of_subset_right hS hs⟩
  refine ⟨hi, hii, hiii, hiv, ?_⟩
  -- (v)
  -- a digraph containing the pieces and the paths of `𝓜` and `𝓜'`
  have gL : (linkUnion τ.R0 τ.D0).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.isSubgraph_union_left _ _
  have gU : (τ.D0On (τ.U side)).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_left _ _) (Paper.Lib.isSubgraph_union_right _ _)
  have gU' : (τ.D0On (τ.U' side)).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _) (Paper.Lib.isSubgraph_union_right _ _)
  have hstruct := walk_structure hcw τ c tm M M' _
    (fun j hj => ⟨(hF j hj).1, (hF j hj).2.1, Paper.Lib.IsWalk.mono gL (hF j hj).2.2.1⟩)
    (fun k hk => ⟨(hN k hk).1, (hN k hk).2.1, Paper.Lib.IsWalk.mono gL (hN k hk).2.2.1⟩)
    (fun m hm => ⟨(hL m hm).1, (hL m hm).2.1, Paper.Lib.IsWalk.mono gL (hL m hm).2.2.1⟩)
    (fun P hP => Paper.Lib.IsWalk.mono gU (hM.1.1 P hP).1)
    (fun P hP => Paper.Lib.IsWalk.mono gU' (hM'.1.1 P hP).1) e1 e2 e3 e4
  intro Λ hΛ
  obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, -, -, -, -, rfl⟩ := hstruct Λ hΛ
  have miss : ∀ Q ∈ M ∪ M', ∀ v ∈ Q, v ∉ (p.part 1 τ.ℓ).verts := fun Q hQ v hv hvp =>
    Finset.disjoint_left.mp (hiv Q hQ).2 (List.mem_toFinset.mpr hv) hvp
  have missN : ∀ v ∈ subpath (c.Y k) (tm.y k) (tm.y' k), v ∉ (p.part 1 τ.ℓ).verts :=
    fun v hv hvp => Finset.disjoint_left.mp (hiii _ (Finset.mem_image_of_mem _ hk))
      (List.mem_toFinset.mpr hv) hvp
  refine visitsOnlyAtEnds_concat ?_ ?_ (hL m hm).2.2.1.1
  · refine visitsOnlyAtStart_concat (visitsOnlyAtStart_concat (visitsOnlyAtStart_concat ?_
      (miss P1 (Finset.mem_union_left _ hP1))) missN) (miss P2 (Finset.mem_union_right _ hP2))
    exact visitsOnlyAtStart_of_nodup (hF j hj).2.2.2 (hF j hj).1 (hi j hj)
  · refine visitsOnlyAtEnd_of_nodup (hL m hm).2.2.2 (hL m hm).2.1 ?_
    exact hii m hm

/-- Proof of `thm:closing` (lines 7989-7991). That the two windows are disjoint uses
`sec_stage2_slab.windows_disjoint` and `sec_stage2_base.part_disjoint`, which apply since the windows lie
in `[0, ℓ']` (`sec_stage2_slab.layout_bounds`, tacit). Further tacit uses: "the paths `Y_j` are disjoint"
and the linkage `𝓧` of `rem:dense-D` (c), because the rows lie in `D(𝓡₀ ∪ D₀)` and form a linkage
(`sec_stage2_linkages.rows_order`) and the retained forward paths form a linkage (`def_slab.Fret_linkage`);
the pieces are paths with the named ends (`sec_prelim_digraphs.subpath_wd`); the linkages are linkages of
`D` because `D(𝓡₀ ∪ D₀)` and `D₀` are subgraphs of `D` (`sec_prelim_digraphs.path_subgraph`); the walks
are the concatenations of their pieces (`sec_prelim_digraphs.concat_wd`); and two paths of a linkage with
a common end are equal (`sec_prelim_digraphs.linkage_distinct_ends`). -/
theorem thm_closing.step_congestion (hde : Paper.Statements.item_dense_ends)
    (hwk : Paper.Statements.thm_closing.step_walks)
    (hwd : Paper.Statements.sec_stage2_slab.windows_disjoint)
    (hpd : Paper.Statements.sec_stage2_base.part_disjoint)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage)
    (hps : Paper.Statements.sec_prelim_digraphs.path_subgraph)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd)
    (hlde : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.thm_closing.step_congestion := by
  intro V _ τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hprec, e1, e2, e3, e4, -, -, -, hinjH, -, hinjL⟩ :=
    hwk V τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hF, hN, hL⟩ := pieces_facts hro hFr hswd τ p side c tm hRC hT hprec
  obtain ⟨hW, hS, hD1, hD2, -⟩ := hS1
  obtain ⟨hbv, hcv, hXm, hXinj, hX'm, hX'inj, hYm, hYinj⟩ := hRC
  obtain ⟨hXp, hYp, hXd, hYd⟩ := XY_facts hro hFr τ side
  have hℓ1 : 1 ≤ τ.ℓ := by have := τ.hℓ; omega
  have hRD : (linkUnion τ.R0 τ.D0).IsSubgraph τ.D := linkUnion_R0_D0_sub_D hps τ.toStage2Normal
  have sub : ∀ (Q : List V) (u v x : V), x ∈ subpath Q u v → x ∈ Q := fun Q u v x hx =>
    Paper.Lib.mem_of_mem_subpath hx
  -- first pieces, last pieces, middle pieces: disjointness
  have hFF : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ j' ∈ Finset.Icc 1 τ.w0, ∀ v,
      v ∈ subpath (c.X j) (c.bv j) (tm.x j) → v ∈ subpath (c.X j') (c.bv j') (tm.x j') → j = j' :=
    fun j hj j' hj' v hv hv' => idx_eq_of_mem hXd (fun j hj => (hXm j hj).1) hXinj hj hj'
      (sub _ _ _ _ hv) (sub _ _ _ _ hv')
  have hLL : ∀ m ∈ Finset.Icc 1 τ.w0, ∀ m' ∈ Finset.Icc 1 τ.w0, ∀ v,
      v ∈ subpath (c.X' m) (tm.x' m) (c.cv m) → v ∈ subpath (c.X' m') (tm.x' m') (c.cv m') → m = m' :=
    fun m hm m' hm' v hv hv' => idx_eq_of_mem hXd (fun j hj => (hX'm j hj).1) hX'inj hm hm'
      (sub _ _ _ _ hv) (sub _ _ _ _ hv')
  have hNN : ∀ k ∈ Finset.Icc 1 τ.w0, ∀ k' ∈ Finset.Icc 1 τ.w0, ∀ v,
      v ∈ subpath (c.Y k) (tm.y k) (tm.y' k) → v ∈ subpath (c.Y k') (tm.y k') (tm.y' k') → k = k' :=
    fun k hk k' hk' v hv hv' => idx_eq_of_mem hYd (fun j hj => (hYm j hj).1) hYinj hk hk'
      (sub _ _ _ _ hv) (sub _ _ _ _ hv')
  -- the linkage of `rem:dense-D` (c)
  have hXD : IsLinkage τ.D (τ.Xfam side) :=
    ⟨fun Q hQ => Paper.Lib.IsPath.mono hRD (hXp Q hQ), hXd⟩
  obtain ⟨hLst, hpre, -⟩ := hde V τ.Dbar τ.D p τ.w0 1 τ.ℓ (τ.Xfam side) hW hXD hD1 hD2
  have hAB : Disjoint (p.A 1) (p.B τ.ℓ) := by
    have h1 := (hW.2.2.2.2.1 1 le_rfl hℓ1).1
    have h2 := (hW.2.2.2.2.1 τ.ℓ hℓ1 le_rfl).2.1
    by_cases hl : τ.ℓ = 1
    · exfalso; have := τ.hℓ; omega
    · exact Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2
        (hW.2.2.2.1 1 τ.ℓ le_rfl hℓ1 hℓ1 le_rfl (Ne.symm hl)))
  have hFL : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ m ∈ Finset.Icc 1 τ.w0, ∀ v,
      v ∈ subpath (c.X j) (c.bv j) (tm.x j) → v ∈ subpath (c.X' m) (tm.x' m) (c.cv m) → False := by
    intro j hj m hm v hv hv'
    by_cases hXX : c.X j = c.X' m
    · set X := c.X j with hXdef
      have hnd := (hXp _ (hXm j hj).1).2
      have hbX : c.bv j ∈ X := (hXm j hj).2
      have hcX : c.cv m ∈ X := by rw [hXX]; exact (hX'm m hm).2
      have hbB := hbv.1 (Finset.mem_coe.mpr hj)
      have hcA := hcv.1 (Finset.mem_coe.mpr hm)
      -- `v` lies in the suffix from `b_j` and in the prefix to `c_m`
      have hvS : v ∈ densSuffixFrom X (c.bv j) := by
        refine mem_densSuffixFrom hnd (sub _ _ _ _ hv) ?_
        rcases (Paper.Lib.mem_subpath_iff_precedes hnd hbX (Or.inr (hprec j hj).1)).mp hv with
          h | h | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr (h ▸ (hprec j hj).1)
        · exact Or.inr h
      have hvP : v ∈ densPrefixTo X (c.cv m) := by
        have hnd' : (c.X' m).Nodup := hXX ▸ hnd
        have hx'X : tm.x' m ∈ c.X' m := (hT m hm).2.2.2.1
        have := mem_densPrefixTo hnd' (sub _ _ _ _ hv') (by
          rcases (Paper.Lib.mem_subpath_iff_precedes hnd' hx'X (Or.inr (hprec m hm).2.2)).mp hv' with
            h | h | ⟨-, h⟩
          · exact Or.inr (h ▸ (hprec m hm).2.2)
          · exact Or.inl h
          · exact Or.inr h)
        rw [← hXX] at this; exact this
      have hSm : densSuffixFrom X (c.bv j) ∈ (τ.Xfam side).biUnion
          (fun P => (P.toFinset ∩ p.A 1).image (densPrefixTo P)) ∪
          (τ.Xfam side).biUnion (fun P => (P.toFinset ∩ p.B τ.ℓ).image (densSuffixFrom P)) :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨X, (hXm j hj).1, Finset.mem_image.mpr
          ⟨c.bv j, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbX, hbB⟩, rfl⟩⟩)
      have hPm : densPrefixTo X (c.cv m) ∈ (τ.Xfam side).biUnion
          (fun P => (P.toFinset ∩ p.A 1).image (densPrefixTo P)) ∪
          (τ.Xfam side).biUnion (fun P => (P.toFinset ∩ p.B τ.ℓ).image (densSuffixFrom P)) :=
        Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, (hXm j hj).1, Finset.mem_image.mpr
          ⟨c.cv m, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hcX, hcA⟩, rfl⟩⟩)
      by_cases hSP : densSuffixFrom X (c.bv j) = densPrefixTo X (c.cv m)
      · -- the suffix from `b_j` would be a prefix meeting `D''` only at `c_m`
        have hbS : c.bv j ∈ densSuffixFrom X (c.bv j) := mem_densSuffixFrom hnd hbX (Or.inl rfl)
        rw [hSP] at hbS
        have hbpart : c.bv j ∈ (p.part 1 τ.ℓ).verts :=
          mem_part_of_mem_S p (Finset.mem_Icc.mpr ⟨hℓ1, le_rfl⟩)
            ((hW.2.2.2.2.1 τ.ℓ hℓ1 le_rfl).2.1 hbB)
        have := hpre X (hXm j hj).1 (c.cv m)
          (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hcX, hcA⟩) (c.bv j) hbS hbpart
        exact Finset.disjoint_left.mp hAB hcA (this ▸ hbB)
      · exact Finset.disjoint_left.mp (hLst.2 hSm hPm hSP) (List.mem_toFinset.mpr hvS)
          (List.mem_toFinset.mpr hvP)
    · exact Finset.disjoint_left.mp (hXd (hXm j hj).1 (hX'm m hm).1 hXX)
        (List.mem_toFinset.mpr (sub _ _ _ _ hv)) (List.mem_toFinset.mpr (sub _ _ _ _ hv'))
  -- the windows `U` and `U'` are disjoint
  obtain ⟨⟨htU, hkU⟩, ⟨htU', hkU'⟩⟩ := U_window' τ side
  have hUU : Disjoint (τ.partV (τ.U side)) (τ.partV (τ.U' side)) := by
    have hne : (τ.tU side, τ.kU side) ≠ (τ.tU' side, τ.kU' side) := by
      intro e
      have := congrArg Prod.fst e
      cases side <;> simp [Stage2Slab.tU, Stage2Slab.tU'] at this
    have hW' := hwd V τ.toStage2Setting _ _ _ _ htU hkU htU' hkU' hne
    obtain ⟨b1, b2⟩ := window_bounds' τ hlb _ _ htU hkU
    obtain ⟨b1', b2'⟩ := window_bounds' τ hlb _ _ htU' hkU'
    exact hpd V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal _ _ _ _ b1 b2 b1' b2' hW'
  have hMM' : ∀ P ∈ M, ∀ P' ∈ M', ∀ v, v ∈ P → v ∈ P' → False := by
    intro P hP P' hP' v hv hv'
    exact Finset.disjoint_left.mp hUU ((hM.1.1 P hP).1.2.1 v hv) ((hM'.1.1 P' hP').1.2.1 v hv')
  -- the three linkages
  have L1 : IsLinkage τ.D (τ.firstPieces c tm ∪ τ.lastPieces c tm) := by
    refine ⟨fun Q hQ => ?_, ?_⟩
    · rcases Finset.mem_union.mp hQ with h | h
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        exact Paper.Lib.IsPath.mono hRD (hF j hj).2.2
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
        exact Paper.Lib.IsPath.mono hRD (hL m hm).2.2
    · intro Q hQ Q' hQ' hne
      rw [Finset.disjoint_left]
      intro v hv hv'
      rw [List.mem_toFinset] at hv hv'
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hQ) with h | h <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hQ') with h' | h'
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp h'
        exact hne (by rw [hFF j hj j' hj' v hv hv'])
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h'
        exact hFL j hj m hm v hv hv'
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h'
        exact hFL j hj m hm v hv' hv
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp h'
        exact hne (by rw [hLL m hm m' hm' v hv hv'])
  have L2 : IsLinkage τ.D (τ.middlePieces c tm) := by
    refine ⟨fun Q hQ => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hQ
      exact Paper.Lib.IsPath.mono hRD (hN k hk).2.2
    · intro Q hQ Q' hQ' hne
      rw [Finset.disjoint_left]
      intro v hv hv'
      rw [List.mem_toFinset] at hv hv'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ)
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ')
      exact hne (by rw [hNN k hk k' hk' v hv hv'])
  have hUD : ∀ t k, t ≤ τ.cP + 1 → k < τ.b → (τ.D0On (τ.layout.window t k)).IsSubgraph τ.D := by
    intro t k ht hk
    obtain ⟨-, b2⟩ := window_bounds' τ hlb t k ht hk
    exact Paper.Lib.IsSubgraph.trans (part_mono τ.nf (Nat.zero_le _) b2) (part_isSubgraph hps τ.hnf)
  have L3 : IsLinkage τ.D (M ∪ M') := by
    refine ⟨fun Q hQ => ?_, ?_⟩
    · rcases Finset.mem_union.mp hQ with h | h
      · exact Paper.Lib.IsPath.mono (hUD _ _ htU hkU) (hM.1.1 Q h)
      · exact Paper.Lib.IsPath.mono (hUD _ _ htU' hkU') (hM'.1.1 Q h)
    · intro Q hQ Q' hQ' hne
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hQ) with h | h <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hQ') with h' | h'
      · exact hM.1.2 h h' hne
      · rw [Finset.disjoint_left]; intro v hv hv'
        exact hMM' Q h Q' h' v (List.mem_toFinset.mp hv) (List.mem_toFinset.mp hv')
      · rw [Finset.disjoint_left]; intro v hv hv'
        exact hMM' Q' h' Q h v (List.mem_toFinset.mp hv') (List.mem_toFinset.mp hv)
      · exact hM'.1.2 h h' hne
  refine ⟨L1, L2, L3, ?_⟩
  -- congestion
  -- a digraph containing the pieces and the paths of `𝓜` and `𝓜'`
  have gL : (linkUnion τ.R0 τ.D0).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.isSubgraph_union_left _ _
  have gU : (τ.D0On (τ.U side)).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_left _ _) (Paper.Lib.isSubgraph_union_right _ _)
  have gU' : (τ.D0On (τ.U' side)).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _) (Paper.Lib.isSubgraph_union_right _ _)
  have hstruct := walk_structure hcw τ c tm M M' _
    (fun j hj => ⟨(hF j hj).1, (hF j hj).2.1, Paper.Lib.IsWalk.mono gL (hF j hj).2.2.1⟩)
    (fun k hk => ⟨(hN k hk).1, (hN k hk).2.1, Paper.Lib.IsWalk.mono gL (hN k hk).2.2.1⟩)
    (fun m hm => ⟨(hL m hm).1, (hL m hm).2.1, Paper.Lib.IsWalk.mono gL (hL m hm).2.2.1⟩)
    (fun P hP => Paper.Lib.IsWalk.mono gU (hM.1.1 P hP).1)
    (fun P hP => Paper.Lib.IsWalk.mono gU' (hM'.1.1 P hP).1) e1 e2 e3 e4
  -- the first and the last vertex of a decomposed walk
  have hse : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ P1 ∈ M, ∀ k ∈ Finset.Icc 1 τ.w0, ∀ P2 ∈ M',
      ∀ m ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) → EndsAt P1 (tm.y k) → StartsAt P2 (tm.y' k) →
      EndsAt P2 (tm.x' m) →
      (concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m))).head? =
        some (c.bv j) ∧
      (concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m))).getLast? =
        some (c.cv m) ∧
      ∀ v, v ∈ concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
          (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m)) →
        (v ∈ subpath (c.X j) (c.bv j) (tm.x j) ∨ v ∈ subpath (c.X' m) (tm.x' m) (c.cv m)) ∨
          v ∈ subpath (c.Y k) (tm.y k) (tm.y' k) ∨ (v ∈ P1 ∨ v ∈ P2) := by
    intro j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2
    obtain ⟨a1, a2, a3, -, hst, hen⟩ := chain_facts hcw (Paper.Lib.IsWalk.mono gL (hF j hj).2.2.1)
      (Paper.Lib.IsWalk.mono gU (hM.1.1 P1 hP1).1) (Paper.Lib.IsWalk.mono gL (hN k hk).2.2.1)
      (Paper.Lib.IsWalk.mono gU' (hM'.1.1 P2 hP2).1) (Paper.Lib.IsWalk.mono gL (hL m hm).2.2.1)
      (hF j hj).1 (hF j hj).2.1 hs1 he1 (hN k hk).1 (hN k hk).2.1 hs2 he2 (hL m hm).1 (hL m hm).2.1
    refine ⟨hst, hen, fun v hv => ?_⟩
    rcases (Paper.Lib.mem_concat a3 (hL m hm).1).mp hv with hv | hv
    · rcases (Paper.Lib.mem_concat a2 hs2).mp hv with hv | hv
      · rcases (Paper.Lib.mem_concat a1 (hN k hk).1).mp hv with hv | hv
        · rcases (Paper.Lib.mem_concat (hF j hj).2.1 hs1).mp hv with hv | hv
          · exact Or.inl (Or.inl hv)
          · exact Or.inr (Or.inr (Or.inl hv))
        · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inr hv))
    · exact Or.inl (Or.inr hv)
  have xinj : ∀ j ∈ Finset.Icc 1 τ.w0, ∀ j' ∈ Finset.Icc 1 τ.w0, tm.x j = tm.x j' → j = j' :=
    fun j hj j' hj' e => idx_eq_of_mem hXd (fun j hj => (hXm j hj).1) hXinj hj hj' (hT j hj).1.1
      (e ▸ (hT j' hj').1.1)
  have x'inj : ∀ m ∈ Finset.Icc 1 τ.w0, ∀ m' ∈ Finset.Icc 1 τ.w0, tm.x' m = tm.x' m' → m = m' :=
    fun m hm m' hm' e => idx_eq_of_mem hXd (fun j hj => (hX'm j hj).1) hX'inj hm hm'
      (hT m hm).2.2.2.1 (e ▸ (hT m' hm').2.2.2.1)
  intro v
  set W := τ.returnWalks c tm M M' with hWdef
  -- the class of the piece of a walk that contains `v`
  let C1 : List V → Prop := fun Λ =>
    ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M, ∃ k ∈ Finset.Icc 1 τ.w0, ∃ P2 ∈ M',
    ∃ m ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) ∧ EndsAt P1 (tm.y k) ∧ StartsAt P2 (tm.y' k) ∧
    EndsAt P2 (tm.x' m) ∧ Λ = concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
      (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m)) ∧
    (v ∈ subpath (c.X j) (c.bv j) (tm.x j) ∨ v ∈ subpath (c.X' m) (tm.x' m) (c.cv m))
  let C2 : List V → Prop := fun Λ =>
    ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M, ∃ k ∈ Finset.Icc 1 τ.w0, ∃ P2 ∈ M',
    ∃ m ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) ∧ EndsAt P1 (tm.y k) ∧ StartsAt P2 (tm.y' k) ∧
    EndsAt P2 (tm.x' m) ∧ Λ = concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
      (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m)) ∧
    v ∈ subpath (c.Y k) (tm.y k) (tm.y' k)
  let C3 : List V → Prop := fun Λ =>
    ∃ j ∈ Finset.Icc 1 τ.w0, ∃ P1 ∈ M, ∃ k ∈ Finset.Icc 1 τ.w0, ∃ P2 ∈ M',
    ∃ m ∈ Finset.Icc 1 τ.w0, StartsAt P1 (tm.x j) ∧ EndsAt P1 (tm.y k) ∧ StartsAt P2 (tm.y' k) ∧
    EndsAt P2 (tm.x' m) ∧ Λ = concat (concat (concat (concat (subpath (c.X j) (c.bv j) (tm.x j)) P1)
      (subpath (c.Y k) (tm.y k) (tm.y' k))) P2) (subpath (c.X' m) (tm.x' m) (c.cv m)) ∧
    (v ∈ P1 ∨ v ∈ P2)
  have cov : ∀ Λ ∈ W, v ∈ Λ → C1 Λ ∨ C2 Λ ∨ C3 Λ := by
    intro Λ hΛW hvΛ
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl⟩ := hstruct _ hΛW
    rcases (hse j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2).2.2 v hvΛ with h | h | h
    · exact Or.inl ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl, h⟩
    · exact Or.inr (Or.inl ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl, h⟩)
    · exact Or.inr (Or.inr ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl, h⟩)
  have u1 : ∀ Λ ∈ W, ∀ Λ' ∈ W, C1 Λ → C1 Λ' → Λ = Λ' := by
    intro Λ hΛW Λ' hΛW' hΛ hΛ'
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl, hv⟩ := hΛ
    obtain ⟨j', hj', P1', hP1', k', hk', P2', hP2', m', hm', hs1', he1', hs2', he2', rfl, hv'⟩ := hΛ'
    obtain ⟨h1, l1, -⟩ := hse j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2
    obtain ⟨h1', l1', -⟩ := hse j' hj' P1' hP1' k' hk' P2' hP2' m' hm' hs1' he1' hs2' he2'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · have := hFF j hj j' hj' v hv hv'
      subst this
      exact hinjH hΛW hΛW' (h1.trans h1'.symm)
    · exact (hFL j hj m' hm' v hv hv').elim
    · exact (hFL j' hj' m hm v hv' hv).elim
    · have := hLL m hm m' hm' v hv hv'
      subst this
      exact hinjL hΛW hΛW' (l1.trans l1'.symm)
  have u2 : ∀ Λ ∈ W, ∀ Λ' ∈ W, C2 Λ → C2 Λ' → Λ = Λ' := by
    intro Λ hΛW Λ' hΛW' hΛ hΛ'
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl, hv⟩ := hΛ
    obtain ⟨j', hj', P1', hP1', k', hk', P2', hP2', m', hm', hs1', he1', hs2', he2', rfl, hv'⟩ := hΛ'
    obtain ⟨h1, -, -⟩ := hse j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2
    obtain ⟨h1', -, -⟩ := hse j' hj' P1' hP1' k' hk' P2' hP2' m' hm' hs1' he1' hs2' he2'
    have hkk := hNN k hk k' hk' v hv hv'
    subst hkk
    have hP := Paper.Lib.IsLinkage.eq_of_endsAt hlde hM.1 hP1 hP1' he1 he1'
    subst hP
    have hjj := xinj j hj j' hj' (Option.some.inj (hs1.symm.trans hs1'))
    subst hjj
    exact hinjH hΛW hΛW' (h1.trans h1'.symm)
  have u3 : ∀ Λ ∈ W, ∀ Λ' ∈ W, C3 Λ → C3 Λ' → Λ = Λ' := by
    intro Λ hΛW Λ' hΛW' hΛ hΛ'
    obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl, hv⟩ := hΛ
    obtain ⟨j', hj', P1', hP1', k', hk', P2', hP2', m', hm', hs1', he1', hs2', he2', rfl, hv'⟩ := hΛ'
    obtain ⟨h1, l1, -⟩ := hse j hj P1 hP1 k hk P2 hP2 m hm hs1 he1 hs2 he2
    obtain ⟨h1', l1', -⟩ := hse j' hj' P1' hP1' k' hk' P2' hP2' m' hm' hs1' he1' hs2' he2'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · have hP := Paper.Lib.IsLinkage.eq_of_mem hM.1 hP1 hP1' hv hv'
      subst hP
      have hjj := xinj j hj j' hj' (Option.some.inj (hs1.symm.trans hs1'))
      subst hjj
      exact hinjH hΛW hΛW' (h1.trans h1'.symm)
    · exact (hMM' P1 hP1 P2' hP2' v hv hv').elim
    · exact (hMM' P1' hP1' P2 hP2 v hv' hv).elim
    · have hP := Paper.Lib.IsLinkage.eq_of_mem hM'.1 hP2 hP2' hv hv'
      subst hP
      have hmm := x'inj m hm m' hm' (Option.some.inj (he2.symm.trans he2'))
      subst hmm
      exact hinjL hΛW hΛW' (l1.trans l1'.symm)
  -- the walks containing `v` are injected into the three classes
  let f : List V → ℕ := fun Λ => open Classical in if C1 Λ then 0 else if C2 Λ then 1 else 2
  have hf : ∀ Λ ∈ W.filter (fun Q => v ∈ Q), f Λ ∈ Finset.range 3 := by
    intro Λ _
    simp only [f, Finset.mem_range]
    split_ifs <;> omega
  have hinjf : Set.InjOn f (W.filter (fun Q => v ∈ Q) : Set (List V)) := by
    intro Λ hΛ Λ' hΛ' he
    obtain ⟨hΛW, hvΛ⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hΛ)
    obtain ⟨hΛW', hvΛ'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hΛ')
    have hcov := cov Λ hΛW hvΛ
    have hcov' := cov Λ' hΛW' hvΛ'
    simp only [f] at he
    by_cases a1 : C1 Λ <;> by_cases a1' : C1 Λ'
    · exact u1 Λ hΛW Λ' hΛW' a1 a1'
    · exfalso
      simp only [a1, a1', ↓reduceIte] at he
      split_ifs at he
    · exfalso
      simp only [a1, a1', ↓reduceIte] at he
      split_ifs at he
    · simp only [a1, a1', ↓reduceIte] at he
      by_cases a2 : C2 Λ <;> by_cases a2' : C2 Λ'
      · exact u2 Λ hΛW Λ' hΛW' a2 a2'
      · exfalso
        simp only [a2, a2', ↓reduceIte] at he
        omega
      · exfalso
        simp only [a2, a2', ↓reduceIte] at he
        omega
      · have a3 : C3 Λ := (hcov.resolve_left a1).resolve_left a2
        have a3' : C3 Λ' := (hcov'.resolve_left a1').resolve_left a2'
        exact u3 Λ hΛW Λ' hΛW' a3 a3'
  calc (W.filter (fun Q => v ∈ Q)).card ≤ (Finset.range 3).card :=
        Finset.card_le_card_of_injOn f hf hinjf
    _ = 3 := Finset.card_range 3

/-- Proof of `thm:closing` (line 7992). The paths of `𝓜` and `𝓜'` lie in `D₀`, since the windows lie in
`[0, ℓ']` (`sec_stage2_slab.layout_bounds`, tacit). The inclusion `D(𝓡₀ ∪ D₀) ⊆ D̄` is part of
`eq:stage2-rows`, so `sec_stage2_base.normalized_base_path` (which also states it) is not needed. Further
tacit uses: the pieces are paths with the named ends (`sec_prelim_digraphs.subpath_wd`; the paths of `𝓧`
and `𝓨` are paths since the rows and the retained forward paths form linkages,
`sec_stage2_linkages.rows_order`, `def_slab.Fret_linkage`), and the concatenations are walks with the
expected ends (`sec_prelim_digraphs.concat_wd`). -/
theorem thm_closing.step_in_barD (hrows : Paper.Statements.eq_stage2_rows)
    (hwk : Paper.Statements.thm_closing.step_walks)
    (hlb : Paper.Statements.sec_stage2_slab.layout_bounds)
    (hro : Paper.Statements.sec_stage2_linkages.rows_order)
    (hFr : Paper.Statements.def_slab.Fret_linkage)
    (hswd : Paper.Statements.sec_prelim_digraphs.subpath_wd)
    (hcw : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.thm_closing.step_in_barD := by
  intro V _ τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hprec, e1, e2, e3, e4, -⟩ := hwk V τ p side c tm M M' hS1 hRC hT hM hMc hM' hM'c
  obtain ⟨hF, hN, hL⟩ := pieces_facts hro hFr hswd τ p side c tm hRC hT hprec
  obtain ⟨-, -, hXm, -, hX'm, -, hYm, -⟩ := hRC
  obtain ⟨-, -, -, -, hRR0, hR0D⟩ := hrows V τ.toStage2Rows
  -- the paths of `𝓧` and of `𝓨` are walks of `D(𝓡 ∪ D₀)`
  have hfam : ∀ Q ∈ τ.goodRows ∪ τ.Fret, IsWalk (linkUnion τ.R τ.D0) Q := by
    intro Q hQ
    rcases Finset.mem_union.mp hQ with hg | hf
    · have hQR : Q ∈ τ.R := by
        have := hg; simp only [Stage2Slab.goodRows, Finset.mem_filter] at this; exact this.1
      exact Paper.Lib.IsWalk.mono (Paper.Lib.isSubgraph_union_left _ _)
        (Paper.Lib.isWalk_linkGraph hQR (τ.hR.1.1 Q hQR).1)
    · have hQF : Q ∈ τ.F := by
        have := hf; simp only [Stage2Slab.Fret, Finset.mem_filter] at this; exact this.1
      exact Paper.Lib.IsWalk.mono (Paper.Lib.isSubgraph_union_right _ _) (τ.hF.1.1 Q hQF).1
  have hXw : ∀ Q ∈ τ.Xfam side, IsWalk (linkUnion τ.R τ.D0) Q := by
    intro Q hQ; cases side
    · exact hfam Q (Finset.mem_union_right _ hQ)
    · exact hfam Q (Finset.mem_union_left _ hQ)
  have hYw : ∀ Q ∈ τ.Yfam side, IsWalk (linkUnion τ.R τ.D0) Q := by
    intro Q hQ; cases side
    · exact hfam Q (Finset.mem_union_left _ hQ)
    · exact hfam Q (Finset.mem_union_right _ hQ)
  have piece : ∀ (Q : List V) (u v : V), IsWalk (linkUnion τ.R τ.D0) Q → Q.Nodup → u ∈ Q →
      Precedes Q u v → IsWalk (linkUnion τ.R τ.D0) (subpath Q u v) :=
    fun Q u v hQ hnd hu h => (Paper.Lib.IsPath.subpath hswd ⟨hQ, hnd⟩ hu (Or.inr h)).1
  obtain ⟨hXp, hYp, -, -⟩ := XY_facts hro hFr τ side
  -- the paths of `𝓜` and `𝓜'` are walks of `D₀`
  obtain ⟨⟨htU, hkU⟩, ⟨htU', hkU'⟩⟩ := U_window' τ side
  have hUD : ∀ t k, t ≤ τ.cP + 1 → k < τ.b →
      (τ.D0On (τ.layout.window t k)).IsSubgraph (linkUnion τ.R τ.D0) := by
    intro t k ht hk
    obtain ⟨-, b2⟩ := window_bounds' τ hlb t k ht hk
    exact Paper.Lib.IsSubgraph.trans (part_mono τ.nf (Nat.zero_le _) b2)
      (Paper.Lib.isSubgraph_union_right _ _)
  -- a digraph containing the pieces and the paths of `𝓜` and `𝓜'`
  have gL : (linkUnion τ.R0 τ.D0).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.isSubgraph_union_left _ _
  have gU : (τ.D0On (τ.U side)).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_left _ _) (Paper.Lib.isSubgraph_union_right _ _)
  have gU' : (τ.D0On (τ.U' side)).IsSubgraph
      ((linkUnion τ.R0 τ.D0).union ((τ.D0On (τ.U side)).union (τ.D0On (τ.U' side)))) :=
    Paper.Lib.IsSubgraph.trans (Paper.Lib.isSubgraph_union_right _ _) (Paper.Lib.isSubgraph_union_right _ _)
  have hstruct := walk_structure hcw τ c tm M M' _
    (fun j hj => ⟨(hF j hj).1, (hF j hj).2.1, Paper.Lib.IsWalk.mono gL (hF j hj).2.2.1⟩)
    (fun k hk => ⟨(hN k hk).1, (hN k hk).2.1, Paper.Lib.IsWalk.mono gL (hN k hk).2.2.1⟩)
    (fun m hm => ⟨(hL m hm).1, (hL m hm).2.1, Paper.Lib.IsWalk.mono gL (hL m hm).2.2.1⟩)
    (fun P hP => Paper.Lib.IsWalk.mono gU (hM.1.1 P hP).1)
    (fun P hP => Paper.Lib.IsWalk.mono gU' (hM'.1.1 P hP).1) e1 e2 e3 e4
  intro Λ hΛ
  obtain ⟨j, hj, P1, hP1, k, hk, P2, hP2, m, hm, hs1, he1, hs2, he2, rfl⟩ := hstruct Λ hΛ
  have wF := piece _ _ _ (hXw _ (hXm j hj).1) (hXp _ (hXm j hj).1).2 (hXm j hj).2 (hprec j hj).1
  have wN := piece _ _ _ (hYw _ (hYm k hk).1) (hYp _ (hYm k hk).1).2 (hT k hk).2.1.1 (hprec k hk).2.1
  have wL := piece _ _ _ (hXw _ (hX'm m hm).1) (hXp _ (hX'm m hm).1).2 (hT m hm).2.2.2.1
    (hprec m hm).2.2
  have wP1 := Paper.Lib.IsWalk.mono (hUD _ _ htU hkU) (hM.1.1 P1 hP1).1
  have wP2 := Paper.Lib.IsWalk.mono (hUD _ _ htU' hkU') (hM'.1.1 P2 hP2).1
  obtain ⟨-, -, -, hw, -, -⟩ := chain_facts hcw wF wP1 wN wP2 wL (hF j hj).1 (hF j hj).2.1 hs1 he1
    (hN k hk).1 (hN k hk).2.1 hs2 he2 (hL m hm).1 (hL m hm).2.1
  exact ⟨hw, Paper.Lib.IsWalk.mono (Paper.Lib.IsSubgraph.trans hRR0 hR0D) hw⟩

end Paper.Proofs
