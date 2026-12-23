import Paper.Statements.Stage2a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Statements.PrelimTextbook
import Paper.Lib.Stage2a1

/-!
# Proofs of Section 12, first half (part 4)

The proof of `lem:spaced-routing` (lines 6869-6910): facts (a) and (b) and their steps, the induction
that builds `𝓧_q`, and the reversed base path.
-/

open Paper.Defs

/-- Proof of fact (a), line 6876: by strictness, `v` lies on an `A(S_e)`-`B(S_e)`-path `Q` in `S_e`, and
`{Q[v, en(Q)]}` is a `{v}`-`{en(Q)}`-linkage of order `1` in `S_e`. Tacit use: `Q[v, en(Q)]` is a path
from `v` to `en(Q)` (`sec_prelim_digraphs.subpath_wd`). -/
theorem Paper.Proofs.lem_spaced_routing.fact_a.step_path
    (hsub : Paper.Statements.sec_prelim_digraphs.subpath_wd) :
    Paper.Statements.lem_spaced_routing.fact_a.step_path := by
  intro V _ D p ŵ len hp hnf e v he hv
  obtain ⟨Q, hQ, hXY, hvQ⟩ := hnf.1 e (Nat.zero_le _) he v hv
  obtain ⟨y, hy⟩ := Paper.Lib.exists_endsAt (Paper.Lib.IsPath.ne_nil hQ)
  have hprec : v = y ∨ Precedes Q v y := by
    by_cases h : v = y
    · exact Or.inl h
    · exact Or.inr (Paper.Lib.EndsAt.precedes hy hvQ h)
  have hsp := Paper.Lib.IsPath.subpath hsub hQ hvQ hprec
  refine ⟨Q, y, hQ, hXY, hvQ, hy, Paper.Lib.isLinkage_singleton hsp, fun Q' hQ' => ?_⟩
  rw [Finset.mem_singleton] at hQ'
  subst hQ'
  exact ⟨⟨v, Finset.mem_singleton_self v, Paper.Lib.startsAt_subpath' hsub hQ.2 hvQ hprec⟩,
    ⟨y, Finset.mem_singleton_self y, Paper.Lib.endsAt_subpath' hsub hQ.2 hvQ hprec⟩⟩

/-- Proof of fact (a), line 6877: `S_e` contains an `A(S_e)`-`B(S_e)`-linkage of order `w'`, since `A(S_e)`
is well-linked to `B(S_e)` in `S_e`. -/
theorem Paper.Proofs.lem_spaced_routing.fact_a.step_full :
    Paper.Statements.lem_spaced_routing.fact_a.step_full := by
  intro V _ D p ŵ len hp _ e he
  have hS := hp.2.2.2.2.1 e (Nat.zero_le _) he
  obtain ⟨L, hL, hLc⟩ := hS.2.2.2.2.2 (p.A e) subset_rfl (p.B e) subset_rfl
    (by rw [hS.2.2.2.1, hS.2.2.2.2.1])
  exact ⟨L, hL, by rw [hLc, hS.2.2.2.1]⟩

/-- Proof of fact (a), lines 6878-6879: `prop:pym` in `S_e` with `X₁ = {v}`, `Y₁ = {en(Q)}`, `X₂ = A(S_e)`,
`Y₂ = B(S_e)`; since `Y₁ ⊆ Y₂`, the set `Y` of the proposition is `B(S_e)`. -/
theorem Paper.Proofs.lem_spaced_routing.fact_a.step_pym (hpym : Paper.Statements.prop_pym) :
    Paper.Statements.lem_spaced_routing.fact_a.step_pym := by
  intro V _ D p ŵ len hp _ e v y he hv hy L₁ hL₁ hL₁c L₂ hL₂ hL₂c
  have hS := hp.2.2.2.2.1 e (Nat.zero_le _) he
  obtain ⟨X, Y, hX1, hX2, hY1, hY2, hXY, R, hR, hRc⟩ := hpym V (p.S e) {v} {y} (p.A e) (p.B e)
    (by simpa using hv) (by simpa using hS.2.1 hy) hS.1 hS.2.1 (by simp)
    (by rw [hS.2.2.2.1, hS.2.2.2.2.1]) ⟨L₁, hL₁, by rw [hL₁c]; simp⟩
    ⟨L₂, hL₂, by rw [hL₂c, hS.2.2.2.1]⟩
  have hYeq : Y = p.B e := by
    refine le_antisymm (fun z hz => ?_) hY1
    rcases Finset.mem_union.1 (hY2 hz) with h | h
    · rw [Finset.mem_singleton] at h
      rw [h]
      exact hy
    · exact h
  subst hYeq
  refine ⟨X, R, hX1 (Finset.mem_singleton_self v), fun z hz => ?_, hR, hRc,
    by rw [hXY, hS.2.2.2.2.1]⟩
  rcases Finset.mem_union.1 (hX2 hz) with h | h
  · rw [Finset.mem_singleton] at h
    rw [h]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem h

/-- Proof of fact (a), lines 6880-6881: by `obs:full-linkage`, one path starts at `v` and the others start
in `A' ∖ {v} ⊆ A(S_e) ∖ {v}`; keep `t` of the others with the path that starts at `v`. Tacit use: the
kept linkage has as many paths as starts, `t+1` (`sec_prelim_digraphs.linkage_card`). -/
theorem Paper.Proofs.lem_spaced_routing.fact_a.step_select (hfull : Paper.Statements.obs_full_linkage)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.lem_spaced_routing.fact_a.step_select := by
  classical
  intro V _ D p ŵ len hp _ e v t he _ ht A' L hvA' hA' hL hLc hA'c
  have hS := hp.2.2.2.2.1 e (Nat.zero_le _) he
  obtain ⟨hst, -⟩ := hfull V (p.S e) A' (p.B e) ŵ L hA'c hS.2.2.2.2.1 hL (by rw [hLc, hA'c])
  have hT0 : A'.erase v ⊆ (p.A e).erase v := by
    intro x hx
    obtain ⟨hxv, hxA'⟩ := Finset.mem_erase.1 hx
    rcases Finset.mem_insert.1 (hA' hxA') with h | h
    · exact absurd h hxv
    · exact Finset.mem_erase.2 ⟨hxv, h⟩
  have hT0c : (A'.erase v).card = ŵ - 1 := by rw [Finset.card_erase_of_mem hvA', hA'c]
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (s := A'.erase v) (n := t) (by omega)
  have hsub : insert v T ⊆ A' := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hvA'
    · exact (Finset.mem_erase.1 (hT hx)).2
  set L' : Finset (List V) := L.filter (fun Q => ∃ x ∈ insert v T, StartsAt Q x) with hL'def
  have hL'st : starts L' = insert v T := by
    ext x
    rw [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨Q, hQ, hQx⟩
      obtain ⟨-, y, hy, hQy⟩ := Finset.mem_filter.1 hQ
      rwa [Paper.Lib.StartsAt.unique hQx hQy]
    · intro hx
      obtain ⟨Q, hQ, hQx⟩ := Paper.Lib.mem_starts.1 (hst ▸ hsub hx)
      exact ⟨Q, Finset.mem_filter.2 ⟨hQ, x, hx, hQx⟩, hQx⟩
  have hL'link : IsLinkage (p.S e) L' := Paper.Lib.IsLinkage.subset hL.1 (Finset.filter_subset _ _)
  have hvT : v ∉ T := fun h => (Finset.mem_erase.1 (hT h)).1 rfl
  refine ⟨T, L', hT.trans hT0, hTc, ⟨hL'link, fun Q hQ => ?_⟩, ?_, hL'st⟩
  · obtain ⟨hQL, x, hx, hQx⟩ := Finset.mem_filter.1 hQ
    exact ⟨⟨x, hx, hQx⟩, (hL.2 Q hQL).2⟩
  · rw [← Paper.Lib.IsLinkage.card_starts hcard hL'link, hL'st, Finset.card_insert_of_notMem hvT, hTc]

/-- Fact (a) (lines 6870-6871), assembled from its steps (lines 6876-6881). -/
theorem Paper.Proofs.lem_spaced_routing.fact_a
    (hpath : Paper.Statements.lem_spaced_routing.fact_a.step_path)
    (hfull : Paper.Statements.lem_spaced_routing.fact_a.step_full)
    (hpym : Paper.Statements.lem_spaced_routing.fact_a.step_pym)
    (hsel : Paper.Statements.lem_spaced_routing.fact_a.step_select) :
    Paper.Statements.lem_spaced_routing.fact_a := by
  intro V _ D p ŵ len hp hnf e v t he hv ht
  obtain ⟨Q, y, -, hXY, -, hy, hL₁⟩ := hpath V D p ŵ len hp hnf e v he hv
  obtain ⟨L₂, hL₂, hL₂c⟩ := hfull V D p ŵ len hp hnf e he
  have hyB : y ∈ p.B e := Paper.Lib.IsXYPath.endsAt_mem hXY hy
  obtain ⟨A', L, hvA', hA', hL, hLc, hA'c⟩ :=
    hpym V D p ŵ len hp hnf e v y he hv hyB _ hL₁ (by simp) L₂ hL₂ hL₂c
  exact hsel V D p ŵ len hp hnf e v t he hv ht A' L hvA' hA' hL hLc hA'c

/-- Proof of fact (b), lines 6884-6886: the arcs `𝓜₁ ⊆ 𝓟_i` leaving `en(𝓛₁)` and `𝓜₂ ⊆ 𝓟_{j-1}` entering
`st(𝓛₂)` (each vertex of `B(S_i)` starts exactly one arc of `𝓟_i`, each vertex of `A(S_j)` ends exactly
one arc of `𝓟_{j-1}`). Tacit use: `|𝓜₁| = |st(𝓜₁)| = |en(𝓛₁)| = |𝓛₁| = t` and likewise for `𝓜₂`
(`sec_prelim_digraphs.linkage_card`). -/
theorem Paper.Proofs.lem_spaced_routing.fact_b.step_M
    (hjoin : Paper.Statements.sec_stage2_base.joining_arcs)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.lem_spaced_routing.fact_b.step_M := by
  classical
  intro V _ D p ŵ len hp hnf i₀ i j j₀ t _ hij hjj hj₀ _ L₁ L₂ hL₁ hL₁c hL₁e hL₂ hL₂c hL₂s
  have hi : i < len := by omega
  have hj1 : j - 1 < len := by omega
  have hjj' : j - 1 + 1 = j := by omega
  have hJi := hjoin V D p ŵ len hp hnf i hi
  have hJj := hjoin V D p ŵ len hp hnf (j - 1) hj1
  rw [hjj'] at hJj
  have hPi := hp.2.2.2.2.2.2 i (Nat.zero_le _) hi
  have hPj := hp.2.2.2.2.2.2 (j - 1) (Nat.zero_le _) hj1
  rw [hjj'] at hPj
  set M₁ : Finset (List V) := (p.P i).filter (fun Q => ∃ x ∈ ends L₁, StartsAt Q x) with hM₁def
  set M₂ : Finset (List V) := (p.P (j - 1)).filter (fun Q => ∃ y ∈ starts L₂, EndsAt Q y)
    with hM₂def
  have hM₁s : starts M₁ = ends L₁ := by
    ext x
    rw [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨Q, hQ, hQx⟩
      obtain ⟨-, y, hy, hQy⟩ := Finset.mem_filter.1 hQ
      rwa [Paper.Lib.StartsAt.unique hQx hQy]
    · intro hx
      obtain ⟨u, hu, -⟩ := hJi.2.2.1 x (hL₁e hx)
      exact ⟨[x, u], Finset.mem_filter.2 ⟨hu, x, hx, rfl⟩, rfl⟩
  have hM₂e : ends M₂ = starts L₂ := by
    ext y
    rw [Paper.Lib.mem_ends]
    constructor
    · rintro ⟨Q, hQ, hQy⟩
      obtain ⟨-, z, hz, hQz⟩ := Finset.mem_filter.1 hQ
      rwa [Paper.Lib.EndsAt.unique hQy hQz]
    · intro hy
      obtain ⟨u, hu, -⟩ := hJj.2.2.2 y (hL₂s hy)
      have hend : EndsAt [u, y] y := by simp [EndsAt]
      exact ⟨[u, y], Finset.mem_filter.2 ⟨hu, y, hy, hend⟩, hend⟩
  have hM₁L : IsLinkage D M₁ := Paper.Lib.IsLinkage.subset hPi.1.1 (Finset.filter_subset _ _)
  have hM₂L : IsLinkage D M₂ := Paper.Lib.IsLinkage.subset hPj.1.1 (Finset.filter_subset _ _)
  refine ⟨M₁, M₂, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, hM₁s, ?_, ?_, hM₂e⟩
  · rw [← Paper.Lib.IsLinkage.card_starts hcard hM₁L, hM₁s, Paper.Lib.IsLinkage.card_ends hcard hL₁,
      hL₁c]
  · rw [← Paper.Lib.IsLinkage.card_ends hcard hM₂L, hM₂e, Paper.Lib.IsLinkage.card_starts hcard hL₂,
      hL₂c]
  · exact (Paper.Lib.ends_mono (Finset.filter_subset _ _)).trans
      (Paper.Lib.IsXYLinkage.ends_subset hPi.1)
  · exact (Paper.Lib.starts_mono (Finset.filter_subset _ _)).trans
      (Paper.Lib.IsXYLinkage.starts_subset hPj.1)

/-- Proof of fact (b), line 6887: by `lem:consecutive`, an `en(𝓜₁)`-`st(𝓜₂)`-linkage of order `t` in
`D₀[i+1,j-1]`, with `st` and `en` given by `obs:full-linkage`. -/
theorem Paper.Proofs.lem_spaced_routing.fact_b.step_N (hcons : Paper.Statements.lem_consecutive)
    (hfull : Paper.Statements.obs_full_linkage) :
    Paper.Statements.lem_spaced_routing.fact_b.step_N := by
  intro V _ D p ŵ len hp _ i j t hij hj X Y hX hY hXc hYc
  have hwl := hcons V D p ŵ 0 len hp (i + 1) (j - 1) (Nat.zero_le _) (by omega) (by omega)
  obtain ⟨N, hN, hNc⟩ := hwl X hX Y hY (by rw [hXc, hYc])
  obtain ⟨hs, he⟩ := hfull V _ X Y t N hXc hYc hN (by rw [hNc, hXc])
  exact ⟨N, hN, by rw [hNc, hXc], hs, he⟩

/-- Proof of fact (b), lines 6888-6889: `lem:s3-parts`(iii) applied to the intervals `[i₀,i]`, `[i+1,j-1]`,
`[j,j₀]` with `𝓛₁`, `𝓝`, `𝓛₂` and `𝓜₁`, `𝓜₂`: the concatenation is a `st(𝓛₁)`-`en(𝓛₂)`-linkage of order
`t` in `D₀[i₀,j₀]` (first assertion), and each of its paths meets `D₀[j,j₀]` exactly in its piece in `𝓛₂`
(second assertion, `Q ∩ D_{α₃,β₃} = L₃`). -/
theorem Paper.Proofs.lem_spaced_routing.fact_b.step_concat
    (hconcat : Paper.Statements.lem_s3_parts.iii_concat)
    (hinter : Paper.Statements.lem_s3_parts.iii_inter) :
    Paper.Statements.lem_spaced_routing.fact_b.step_concat := by
  intro V _ D p ŵ len hp _ i₀ i j j₀ t hi₀ hij hjj hj₀ _ L₁ M₁ N M₂ L₂ hL₁ hL₁c hM₁ hM₁s hN hNc
    hM₁N hM₂ hNM₂ hL₂ hL₂c hM₂L₂
  let α : ℕ → ℕ := fun μ => if μ = 1 then i₀ else if μ = 2 then i + 1 else j
  let β : ℕ → ℕ := fun μ => if μ = 1 then i else if μ = 2 then j - 1 else j₀
  let L : ℕ → Finset (List V) := fun μ => if μ = 1 then L₁ else if μ = 2 then N else L₂
  let M : ℕ → Finset (List V) := fun μ => if μ = 1 then M₁ else M₂
  have hset : IsPartsConcatSetup p 0 len 3 t α β L M := by
    refine ⟨by norm_num, Nat.zero_le _, by simp [β]; omega, fun μ h1 h2 => ?_, fun μ h1 h2 => ?_,
      fun μ h1 h2 => ?_, fun μ h1 h2 => ?_⟩
    · obtain rfl | rfl | rfl : μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
      all_goals (simp [α, β]; omega)
    · obtain rfl | rfl : μ = 1 ∨ μ = 2 := by omega
      · simp [α, β]
      · simp [α, β]; omega
    · obtain rfl | rfl | rfl : μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
      · simpa [α, β, L] using And.intro hL₁ hL₁c
      · simpa [α, β, L] using And.intro hN hNc
      · simpa [α, β, L] using And.intro hL₂ hL₂c
    · obtain rfl | rfl : μ = 1 ∨ μ = 2 := by omega
      · simpa [β, L, M] using And.intro hM₁ (And.intro hM₁s hM₁N)
      · simpa [β, L, M] using And.intro hM₂ (And.intro hNM₂.symm hM₂L₂)
  obtain ⟨R, hRmem, hR, hRc, -, -⟩ := hconcat V D p ŵ 0 len 3 t α β L M hp hset
  have hα1 : α 1 = i₀ := by simp [α]
  have hβ3 : β 3 = j₀ := by simp [β]
  have hL1 : L 1 = L₁ := by simp [L]
  have hL3 : L 3 = L₂ := by simp [L]
  rw [hα1, hβ3, hL1, hL3] at hR
  refine ⟨R, hR, hRc, fun Q hQ x hxQ hx => ?_⟩
  obtain ⟨piece, hpiece, rfl⟩ := (hRmem Q).1 hQ
  have h3 := (hinter V D p ŵ 0 len 3 t α β L M hp hset piece hpiece).2 3 (by norm_num) le_rfl
  have hxin : x ∈ ((listGraph (concatRange piece 1 (2 * 3 - 1))).inter (p.part (α 3) (β 3))).verts := by
    simp only [Digraph.inter, Finset.mem_inter]
    exact ⟨List.mem_toFinset.2 hxQ, by simpa [α, β] using hx⟩
  rw [h3] at hxin
  have hp5 : piece (2 * 3 - 1) ∈ L₂ := by
    have := hpiece.1 3 (by norm_num) le_rfl
    simpa [L] using this
  exact Paper.Lib.mem_linkVerts_of_mem hp5 (List.mem_toFinset.1 hxin)

/-- Fact (b) (lines 6872-6874), assembled from its steps (lines 6884-6889). Tacit use: `lem:consecutive`
is applied to `en(𝓜₁)` and `st(𝓜₂)`, which have `t` vertices since `|𝓜₁| = |𝓜₂| = t`
(`sec_prelim_digraphs.linkage_card`). -/
theorem Paper.Proofs.lem_spaced_routing.fact_b
    (hM : Paper.Statements.lem_spaced_routing.fact_b.step_M)
    (hN : Paper.Statements.lem_spaced_routing.fact_b.step_N)
    (hcat : Paper.Statements.lem_spaced_routing.fact_b.step_concat)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.lem_spaced_routing.fact_b := by
  intro V _ D p ŵ len hp hnf i₀ i j j₀ t hi₀ hij hjj hj₀ ht L₁ L₂ hL₁ hL₁c hL₁e hL₂ hL₂c hL₂s
  obtain ⟨M₁, M₂, hM₁, hM₂, hM₁c, hM₂c, hM₁s, hM₁e, hM₂s, hM₂e⟩ :=
    hM V D p ŵ len hp hnf i₀ i j j₀ t hi₀ hij hjj hj₀ ht L₁ L₂ hL₁ hL₁c hL₁e hL₂ hL₂c hL₂s
  have hM₁L : IsLinkage D M₁ :=
    Paper.Lib.IsLinkage.subset (hp.2.2.2.2.2.2 i (Nat.zero_le _) (by omega)).1.1 hM₁
  have hM₂L : IsLinkage D M₂ :=
    Paper.Lib.IsLinkage.subset (hp.2.2.2.2.2.2 (j - 1) (Nat.zero_le _) (by omega)).1.1 hM₂
  obtain ⟨N, hNl, hNc, hNs, hNe⟩ := hN V D p ŵ len hp hnf i j t hij (by omega) (ends M₁) (starts M₂)
    hM₁e hM₂s (by rw [Paper.Lib.IsLinkage.card_ends hcard hM₁L, hM₁c])
    (by rw [Paper.Lib.IsLinkage.card_starts hcard hM₂L, hM₂c])
  exact hcat V D p ŵ len hp hnf i₀ i j j₀ t hi₀ hij hjj hj₀ ht L₁ M₁ N M₂ L₂ hL₁ hL₁c hM₁ hM₁s hNl.1
    hNc hNs.symm hM₂ hNe hL₂ hL₂c hM₂e

/-- Proof of `lem:spaced-routing`, the inductive step (lines 6896-6900): fact (a) with `e = e_{k+1}`,
`v = x_{k+1}`, `t = k` gives the path `T^*` that starts at `x_{k+1}` and the linkage `𝓛₂` of its other `k`
paths; fact (b) with `i₀ = e₁`, `i = e_k`, `j = j₀ = e_{k+1}`, `t = k`, `𝓛₁ = 𝓧_k` gives a linkage that
meets `S_{e_{k+1}}` only in `V(𝓛₂)`; its paths avoid `T^*`, which lies in `S_{e_{k+1}}`, and adding `T^*`
gives `𝓧_{k+1}`. Tacit uses: `x_{k+1} ∈ S_{f(x_{k+1})}` (the definition of the index,
`sec_stage2_base.f_well_defined`, needed to apply fact (a) with `e = e_{k+1}`); the other `k` paths start
in `A(S_{e_{k+1}})` because distinct paths of a linkage have distinct starts
(`sec_prelim_digraphs.linkage_distinct_ends`); the linkage of fact (b) has the set of starts
`st(𝓧_k) = {x₁, …, x_k}` (`obs:full-linkage`, with `|en(𝓛₂)| = |𝓛₂| = k` by
`sec_prelim_digraphs.linkage_card`). -/
theorem Paper.Proofs.lem_spaced_routing.step_X_succ
    (hfa : Paper.Statements.lem_spaced_routing.fact_a)
    (hfb : Paper.Statements.lem_spaced_routing.fact_b)
    (hfwd : Paper.Statements.sec_stage2_base.f_well_defined)
    (hfull : Paper.Statements.obs_full_linkage)
    (hdist : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends)
    (hcard : Paper.Statements.sec_prelim_digraphs.linkage_card) :
    Paper.Statements.lem_spaced_routing.step_X_succ := by
  intro V _ D p ŵ len hp hnf X' xs hX'1 hX'w hxsD hmaxX' Lk hLk hLkc hLks hLke
  obtain ⟨⟨k', ⟨hk', hxk'⟩, -⟩, hidx⟩ := hfwd V D p ŵ len hp hnf xs hxsD
  have he : nfIndex p len xs ≤ len := by rw [hidx k' hk' hxk']; exact hk'
  have hxsS : xs ∈ (p.S (nfIndex p len xs)).verts := by rw [hidx k' hk' hxk']; exact hxk'
  have hX'ne : X'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨T, La, hT, hTc, hLa, hLac, hLas⟩ :=
    hfa V D p ŵ len hp hnf (nfIndex p len xs) xs X'.card he hxsS hX'w
  obtain ⟨Ts, hTs, hTsx⟩ := Paper.Lib.mem_starts.1 (hLas ▸ Finset.mem_insert_self xs T)
  have hL₂L : IsLinkage (p.part (nfIndex p len xs) (nfIndex p len xs)) (La.erase Ts) :=
    Paper.Lib.IsLinkage.mono (Paper.Lib.Stage2a1.cluster_isSubgraph_part le_rfl le_rfl)
      (Paper.Lib.IsLinkage.subset hLa.1 (Finset.erase_subset _ _))
  have hL₂c : (La.erase Ts).card = X'.card := by
    rw [Finset.card_erase_of_mem hTs, hLac]; rfl
  have hL₂s : starts (La.erase Ts) ⊆ p.A (nfIndex p len xs) := by
    intro z hz
    obtain ⟨Q, hQ, hQz⟩ := Paper.Lib.mem_starts.1 hz
    obtain ⟨hQne, hQLa⟩ := Finset.mem_erase.1 hQ
    have hzin : z ∈ insert xs T := hLas ▸ Paper.Lib.mem_starts_of_startsAt hQLa hQz
    rcases Finset.mem_insert.1 hzin with rfl | hzT
    · exact absurd (Paper.Lib.IsLinkage.eq_of_startsAt hdist hLa.1 hQLa hTs hQz hTsx) hQne
    · exact (Finset.mem_erase.1 (hT hzT)).2
  have hmin_le := Paper.Lib.Stage2a1.nfMinIdx_le_nfMaxIdx (p := p) (len := len) hX'ne
  obtain ⟨Lnew, hLnew, hLnewc, hmeet⟩ := hfb V D p ŵ len hp hnf (nfMinIdx p len X')
    (nfMaxIdx p len X') (nfIndex p len xs) (nfIndex p len xs) X'.card hmin_le hmaxX'
    le_rfl he hX'1 Lk (La.erase Ts) hLk hLkc hLke hL₂L hL₂c hL₂s
  have hTsS : IsPath (p.S (nfIndex p len xs)) Ts := hLa.1.1 Ts hTs
  have hTs_disj : ∀ Q ∈ Lnew, Disjoint Ts.toFinset Q.toFinset := by
    intro Q hQ
    rw [Finset.disjoint_left]
    intro x hxTs hxQ
    have hxpart : x ∈ (p.part (nfIndex p len xs) (nfIndex p len xs)).verts :=
      (Paper.Lib.Stage2a1.cluster_isSubgraph_part le_rfl le_rfl).1
        (Paper.Lib.IsPath.mem_verts hTsS (List.mem_toFinset.1 hxTs))
    obtain ⟨R, hR, hxR⟩ := Paper.Lib.mem_linkVerts.1 (hmeet Q hQ x (List.mem_toFinset.1 hxQ) hxpart)
    obtain ⟨hRne, hRLa⟩ := Finset.mem_erase.1 hR
    exact hRne (Paper.Lib.IsLinkage.eq_of_mem hLa.1 hRLa hTs hxR (List.mem_toFinset.1 hxTs))
  have hTsnot : Ts ∉ Lnew := by
    intro h
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsPath.ne_nil hTsS)
    exact Finset.disjoint_left.1 (hTs_disj Ts h) (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hx))
      (List.mem_toFinset.2 (Paper.Lib.StartsAt.mem hx))
  have hLk_st : (starts Lk).card = X'.card := by rw [hLks]
  obtain ⟨hLnew_st, -⟩ := hfull V _ (starts Lk) (ends (La.erase Ts)) X'.card Lnew hLk_st
    (by rw [Paper.Lib.IsLinkage.card_ends hcard hL₂L, hL₂c]) hLnew hLnewc
  refine ⟨insert Ts Lnew, ?_, ?_, ?_, ?_⟩
  · refine Paper.Lib.IsLinkage.insert hLnew.1 (Paper.Lib.IsPath.mono
      (Paper.Lib.Stage2a1.cluster_isSubgraph_part (by omega) le_rfl) hTsS) ?_
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨Q, hQ, hxQ⟩ := Paper.Lib.mem_linkVerts.1 hx'
    exact Finset.disjoint_left.1 (hTs_disj Q hQ) hx (List.mem_toFinset.2 hxQ)
  · rw [Finset.card_insert_of_notMem hTsnot, hLnewc]
  · ext z
    rw [Paper.Lib.mem_starts]
    constructor
    · rintro ⟨Q, hQ, hQz⟩
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · rw [Paper.Lib.StartsAt.unique hQz hTsx]; exact Finset.mem_insert_self _ _
      · have : z ∈ starts Lnew := Paper.Lib.mem_starts_of_startsAt hQ hQz
        rw [hLnew_st, hLks] at this
        exact Finset.mem_insert_of_mem this
    · intro hz
      rcases Finset.mem_insert.1 hz with hzx | hz
      · subst hzx; exact ⟨Ts, Finset.mem_insert_self _ _, hTsx⟩
      · have : z ∈ starts Lnew := by rw [hLnew_st, hLks]; exact hz
        obtain ⟨Q, hQ, hQz⟩ := Paper.Lib.mem_starts.1 this
        exact ⟨Q, Finset.mem_insert_of_mem hQ, hQz⟩
  · intro z hz
    obtain ⟨Q, hQ, hQz⟩ := Paper.Lib.mem_ends.1 hz
    rcases Finset.mem_insert.1 hQ with rfl | hQ
    · exact Paper.Lib.IsXYPath.endsAt_mem (hLa.2 Q hTs) hQz
    · have h1 : z ∈ ends (La.erase Ts) :=
        Paper.Lib.IsXYLinkage.ends_subset hLnew (Paper.Lib.mem_ends_of_endsAt hQ hQz)
      exact Paper.Lib.IsXYLinkage.ends_subset hLa
        (Paper.Lib.ends_mono (Finset.erase_subset _ _) h1)

/-- Proof of `lem:spaced-routing`, lines 6892-6900: the induction on `k` that builds `𝓧_k`. The base case
`𝓧₁` is fact (a) with `e = e₁`, `v = x₁`, `t = 0` (tacitly, `x₁ ∈ S_{f(x₁)}`, the definition of the index,
`sec_stage2_base.f_well_defined`); the inductive step is `lem_spaced_routing.step_X_succ`, applied to
`X' = {x₁, …, x_k}` and `x = x_{k+1}` (the vertex of largest index). -/
theorem Paper.Proofs.lem_spaced_routing.step_X_induction
    (hfa : Paper.Statements.lem_spaced_routing.fact_a)
    (hsucc : Paper.Statements.lem_spaced_routing.step_X_succ)
    (hfwd : Paper.Statements.sec_stage2_base.f_well_defined) :
    Paper.Statements.lem_spaced_routing.step_X_induction := by
  intro V _ D p ŵ len hp hnf
  have hf := hfwd V D p ŵ len hp hnf
  have hcl : ∀ x ∈ (p.part 0 len).verts,
      nfIndex p len x ≤ len ∧ x ∈ (p.S (nfIndex p len x)).verts := by
    intro x hx
    obtain ⟨⟨k, ⟨hk, hxk⟩, -⟩, hidx⟩ := hf x hx
    rw [hidx k hk hxk]
    exact ⟨hk, hxk⟩
  suffices H : ∀ k, ∀ X : Finset V, IsSpaced p len X → X.card = k + 1 → k + 1 ≤ ŵ →
      ∃ L, IsLinkage (p.part (nfMinIdx p len X) (nfMaxIdx p len X)) L ∧ L.card = X.card ∧
        starts L = X ∧ ends L ⊆ p.B (nfMaxIdx p len X) by
    intro X hX h1 h2
    obtain ⟨k, hk⟩ : ∃ k, X.card = k + 1 := ⟨X.card - 1, by omega⟩
    exact H k X hX hk (hk ▸ h2)
  intro k
  induction k with
  | zero =>
    intro X hX hXc hw
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hXc
    obtain ⟨hmin, hmax⟩ := Paper.Lib.Stage2a1.nfMinIdx_singleton p len x
    rw [hmin, hmax]
    obtain ⟨he, hxS⟩ := hcl x (hX.1 (Finset.mem_singleton_self x))
    obtain ⟨T, La, -, hTc, hLa, hLac, hLas⟩ := hfa V D p ŵ len hp hnf _ x 0 he hxS (by omega)
    obtain rfl : T = ∅ := Finset.card_eq_zero.1 hTc
    exact ⟨La, Paper.Lib.IsLinkage.mono (Paper.Lib.Stage2a1.cluster_isSubgraph_part le_rfl le_rfl)
      hLa.1, by rw [hLac]; simp, by simpa using hLas, Paper.Lib.IsXYLinkage.ends_subset hLa⟩
  | succ k ih =>
    intro X hX hXc hw
    have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨xs, hxs, hxsmax⟩ := Paper.Lib.Stage2a1.nfMaxIdx_mem (p := p) (len := len) hXne
    have hX'c : (X.erase xs).card = k + 1 := by rw [Finset.card_erase_of_mem hxs, hXc]; rfl
    have hX'sp : IsSpaced p len (X.erase xs) :=
      ⟨(Finset.erase_subset _ _).trans hX.1, fun a ha b hb hab =>
        hX.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab⟩
    have hX'ne : (X.erase xs).Nonempty := Finset.card_pos.1 (by omega)
    have hlt : ∀ y ∈ X.erase xs, nfIndex p len y + 2 ≤ nfIndex p len xs := by
      intro y hy
      obtain ⟨hyx, hyX⟩ := Finset.mem_erase.1 hy
      have h1 := Paper.Lib.Stage2a1.le_nfMaxIdx (p := p) (len := len) hyX
      have h2 := hX.2 y hyX xs hxs hyx
      rw [← hxsmax] at h1
      rw [abs_sub_comm, abs_of_nonneg (by omega)] at h2
      omega
    have hXeq : insert xs (X.erase xs) = X := Finset.insert_erase hxs
    obtain ⟨hmaxX, hminX⟩ := Paper.Lib.Stage2a1.nfIdx_insert (p := p) (len := len) (x := xs) hX'ne
      (fun y hy => by have := hlt y hy; omega)
    rw [hXeq] at hmaxX hminX
    obtain ⟨Lk, hLk, hLkc, hLks, hLke⟩ := ih (X.erase xs) hX'sp hX'c (by omega)
    obtain ⟨y0, hy0, hy0max⟩ := Paper.Lib.Stage2a1.nfMaxIdx_mem (p := p) (len := len) hX'ne
    have hmaxX' : nfMaxIdx p len (X.erase xs) + 2 ≤ nfIndex p len xs := by
      rw [← hy0max]; exact hlt y0 hy0
    obtain ⟨L, hL, hLc, hLs, hLe⟩ := hsucc V D p ŵ len hp hnf (X.erase xs) xs (by omega) (by omega)
      (hX.1 hxs) hmaxX' Lk hLk hLkc hLks hLke
    rw [hXeq] at hLs
    rw [hmaxX, hminX]
    exact ⟨L, hL, by rw [hLc, hX'c, hXc], hLs, hLe⟩

/-- Proof of `lem:spaced-routing`, lines 6902-6903: the reversed base path (`lem:reverse`) has the same
width, and since reversal preserves strictness (reversed paths are paths, `sec_prelim_digraphs.rev_path`)
and single joining arcs, it is again in normal form. -/
theorem Paper.Proofs.lem_spaced_routing.step_reverse.reverse_path
    (hrev : Paper.Statements.lem_reverse) (hrp : Paper.Statements.sec_prelim_digraphs.rev_path) :
    Paper.Statements.lem_spaced_routing.step_reverse.reverse_path := by
  intro V _ D p ŵ len hp hnf
  have heq : p.revPath len = p.reverse 0 len := by
    simp only [WLData.revPath, WLData.reverse, Nat.zero_add]
  refine ⟨by rw [heq]; exact (hrev V D p ŵ 0 len hp).1, fun i _ hi v hv => ?_, fun i _ hi Q hQ => ?_⟩
  · have hv' : v ∈ (p.S (len - i)).verts := hv
    obtain ⟨Q, hQ, hXY, hvQ⟩ := hnf.1 (len - i) (Nat.zero_le _) (Nat.sub_le _ _) v hv'
    obtain ⟨hQr, hst, hen, hfin, -⟩ := hrp V (p.S (len - i)) Q hQ
    obtain ⟨⟨a, ha, hsa⟩, ⟨b, hb, heb⟩⟩ := hXY
    refine ⟨walkRev Q, hQr, ⟨⟨b, hb, (hst b).2 heb⟩, ⟨a, ha, (hen a).2 hsa⟩⟩, ?_⟩
    rw [← List.mem_toFinset, hfin, List.mem_toFinset]
    exact hvQ
  · obtain ⟨Q0, hQ0, rfl⟩ := Finset.mem_image.1 hQ
    rw [List.length_reverse]
    exact hnf.2 (len - 1 - i) (Nat.zero_le _) (by omega) Q0 hQ0

/-- `lem:spaced-routing` (lines 6723-6726): the linkage `𝓧_q` (lines 6891-6900), the linkage `𝓨` obtained in
the reversed base path (lines 6902-6908), and fact (b) joining them (lines 6909-6910). -/
theorem Paper.Proofs.lem_spaced_routing
    (hX : Paper.Statements.lem_spaced_routing.step_X_induction)
    (hY : Paper.Statements.lem_spaced_routing.step_reverse)
    (hfin : Paper.Statements.lem_spaced_routing.step_final) :
    Paper.Statements.lem_spaced_routing := by
  intro V _ τ q X Y hq1 hq2 hXs hYs hXc hYc hXY
  obtain ⟨Xq, hXq, hXqc, hXqs, hXqe⟩ :=
    hX V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal X hXs (by omega) (by omega)
  obtain ⟨Yq, hYq, hYqc, hYqe, hYqs⟩ :=
    hY V τ.D τ.nf τ.w' τ.ℓ' τ.hnf τ.hnf_normal Y hYs (by omega) (by omega)
  exact hfin V τ q X Y hq1 hq2 hXs hYs hXc hYc hXY Xq Yq hXq (hXqc.trans hXc) hXqs hXqe hYq
    (hYqc.trans hYc) hYqe hYqs
