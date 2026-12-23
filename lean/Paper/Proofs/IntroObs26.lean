import Paper.Statements.Intro
import Paper.Statements.Time
import Paper.Lib.Linkages

/-!
# Proof of [HKMM26b, Observation 2.6], cited at line 330

Line 330: "If we keep only `h` horizontal paths of the web that they construct in a cylindrical grid
[HKMM26b, Observation 6.1], then these paths form a minimal linkage with respect to the vertical paths,
which is weakly `h`-minimal by [HKMM26b, Observation 2.6]."

* `sec_intro.webs_questions.obs26` ([HKMM26b, Observation 2.6]: an `H`-minimal linkage `𝓛` is weakly
  `|𝓛|`-minimal with respect to `H`), along the source's proof (`journal-final.tex` l.478-489).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib

namespace IntroObs26

variable {V : Type} [DecidableEq V]

/-- A vertex of a member of `𝓡` is a vertex of `D(𝓡)`. -/
theorem mem_linkGraph_verts_of_mem {R : Finset (List V)} {P : List V} {x : V} (hP : P ∈ R)
    (hx : x ∈ P) : x ∈ (linkGraph R).verts :=
  Finset.mem_biUnion.2 ⟨P, hP, List.mem_toFinset.2 hx⟩

/-- Pigeonhole: a linkage with more paths than a vertex set `S` has vertices has a path that avoids
`S` (distinct paths have distinct vertices in `S`). -/
theorem exists_avoid_of_card_lt {F : Digraph V} {S : Finset V} {Q : Finset (List V)}
    (hQ : IsLinkage F Q) (hc : S.card < Q.card) : ∃ Q₀ ∈ Q, ∀ x ∈ Q₀, x ∉ S := by
  by_contra h
  push Not at h
  have hle : Q.card ≤ S.card :=
    Finset.card_le_card_of_forall_subsingleton (fun (Q' : List V) (x : V) => x ∈ Q')
      (fun Q' hQ' => by obtain ⟨x, hx, hxS⟩ := h Q' hQ'; exact ⟨x, hxS, hx⟩)
      (fun x _ Q₁ hQ₁ Q₂ hQ₂ => by
        simp only [Set.mem_ofPred_eq] at hQ₁ hQ₂
        exact IsLinkage.eq_of_mem hQ hQ₁.1 hQ₂.1 hQ₁.2 hQ₂.2)
  omega

end IntroObs26

open IntroObs26 in
/-- [HKMM26b, Observation 2.6] (cited at line 330): if `H` is a subgraph of `D` and `𝓛` is an
`H`-minimal linkage of `D`, then `𝓛` is weakly `|𝓛|`-minimal with respect to `H`.

The proof follows the source's proof (`journal-final.tex` l.478-489). Let `P = L₁ · e · L₂ ∈ 𝓛` with
`e = (u, v) ∉ E(H)`, and let `F = (𝓛 ∪ H) - e`. If some `V(L₁)`-`V(L₂)`-separator of `F` has fewer than
`|𝓛|` vertices, it is the required separator. Otherwise:
* Menger's Theorem (`prop_menger`, `hM`, the source's Theorem 2.2) gives a `V(L₁)`-`V(L₂)`-linkage `𝓠` of
  order `|𝓛|` in `F`;
* since `𝓛` is `H`-minimal, `F` has no `st(𝓛)`-`en(𝓛)`-linkage of order `|𝓛|`, so Menger's Theorem again
  (`hM`) gives an `st(𝓛)`-`en(𝓛)`-separator `S` of `F` with `|S| < |𝓛|` (the source: "Let `S` be a minimum
  `Start(𝓛)`-`End(𝓛)`-separator ... Because `𝓛` is `H`-minimal, we have that `|S| < |𝓛|`"; the rest of
  the argument uses only `|S| < |𝓛|`, so any such separator serves, minimum or not);
* "Hence, `S` must hit every path in `𝓛 ∖ {L}` and must be disjoint from `L`": this is the step of the
  paper's proof of `lem:chain-of-cuts` (lines 4356-4358, `lem_chain_of_cuts.step_1c_one_per_row`, `h1c`,
  applied with `G := H`, `𝓡 := 𝓛`, `R_e := P`), which is the same argument for the same separator. Its
  first conclusion (one vertex of `S` on each other path) is not used here, as in the source, whose next
  sentences use only that `S` is disjoint from `L`;
* "there is some `Q ∈ 𝓠` which is not hit by `S`" (pigeonhole, `exists_avoid_of_card_lt`);
* "Hence, there is a `Start(L)`-`End(L)`-path in `(𝓛 ∪ H) - e - S`": the walk that follows `L₁` from the
  start of `P` to the start of `Q`, then `Q`, then `L₂` from the end of `Q` to the end of `P` avoids `S`
  and the arc `e` (which is not an arc of `L₁` or of `L₂`, since `P` has distinct vertices); a path with
  the same ends inside it is the tacit walk-to-path step, `obs_walk_path` (`hW`);
* this path contradicts the choice of `S` as a separator.

The source applies its Theorem 2.2, which assumes `|A| = |B|`, to `V(L₁)` and `V(L₂)` without checking
this hypothesis; the paper's `prop:menger` has no such hypothesis, so the proof goes through as written. -/
theorem sec_intro.webs_questions.obs26 (hM : Paper.Statements.prop_menger)
    (hW : Paper.Statements.obs_walk_path)
    (h1c : Paper.Statements.lem_chain_of_cuts.step_1c_one_per_row) :
    Paper.Statements.sec_intro.webs_questions.obs26 := by
  intro V _ D H 𝓛 hHD h𝓛 hmin P hP L₁ L₂ hPL u v hu hv huvH
  set F := ((linkGraph 𝓛).union H).deleteArc (u, v) with hF
  have hPpath : IsPath D P := h𝓛.1 P hP
  have hPnd : (L₁ ++ L₂).Nodup := hPL ▸ hPpath.2
  have hdisj : ∀ x ∈ L₁, x ∉ L₂ := fun x hx hx2 =>
    List.disjoint_of_nodup_append hPnd hx hx2
  have huL₁ : u ∈ L₁ := List.mem_of_getLast? hu
  have hvL₂ : v ∈ L₂ := List.mem_of_mem_head? hv
  have hPverts : ∀ x ∈ P, x ∈ F.verts := fun x hx =>
    Finset.mem_union_left _ (mem_linkGraph_verts_of_mem hP hx)
  have hL₁P : ∀ x ∈ L₁, x ∈ P := fun x hx => hPL ▸ List.mem_append_left _ hx
  have hL₂P : ∀ x ∈ L₂, x ∈ P := fun x hx => hPL ▸ List.mem_append_right _ hx
  have hA : L₁.toFinset ⊆ F.verts := fun x hx => hPverts x (hL₁P x (List.mem_toFinset.1 hx))
  have hB : L₂.toFinset ⊆ F.verts := fun x hx => hPverts x (hL₂P x (List.mem_toFinset.1 hx))
  by_cases hsep : ∀ Z : Finset V, Z ⊆ F.verts → IsSeparator F L₁.toFinset L₂.toFinset Z →
      𝓛.card ≤ Z.card
  swap
  · push Not at hsep
    obtain ⟨Z, hZF, hZ, hZc⟩ := hsep
    exact ⟨Z, hZF, by omega, hZ⟩
  exfalso
  -- Menger: a `V(L₁)`-`V(L₂)`-linkage of order `|𝓛|` in `F`
  obtain ⟨𝓠, h𝓠, h𝓠c⟩ := (hM V F L₁.toFinset L₂.toFinset 𝓛.card hA hB).2 hsep
  -- the arc `e = (u, v)` is an arc of `P` outside `H`
  have huvP : (u, v) ∈ listArcs P := by
    rw [hPL, mem_listArcs_append]; exact Or.inr (Or.inr ⟨hu, hv⟩)
  have hne : u ≠ v := fun h => hdisj u huL₁ (h ▸ hvL₂)
  have heP : (u, v) ∈ (listGraph P).arcs := mem_listGraph_arcs.2 ⟨huvP, hne⟩
  have he : (u, v) ∈ (linkGraph 𝓛).arcs := mem_linkGraph_arcs.2 ⟨P, hP, heP⟩
  -- minimality and Menger: an `st(𝓛)`-`en(𝓛)`-separator `S` of `F` with `|S| < |𝓛|`
  have hst : starts 𝓛 ⊆ F.verts := fun x hx => by
    obtain ⟨Q', hQ', hx'⟩ := mem_starts.1 hx
    exact Finset.mem_union_left _ (mem_linkGraph_verts_of_mem hQ' (StartsAt.mem hx'))
  have hen : ends 𝓛 ⊆ F.verts := fun x hx => by
    obtain ⟨Q', hQ', hx'⟩ := mem_ends.1 hx
    exact Finset.mem_union_left _ (mem_linkGraph_verts_of_mem hQ' (EndsAt.mem hx'))
  have hS : ¬ ∀ Z : Finset V, Z ⊆ F.verts → IsSeparator F (starts 𝓛) (ends 𝓛) Z →
      𝓛.card ≤ Z.card :=
    fun h => hmin (u, v) he huvH ((hM V F (starts 𝓛) (ends 𝓛) 𝓛.card hst hen).2 h)
  push Not at hS
  obtain ⟨S, -, hSsep, hSc⟩ := hS
  -- `S` is disjoint from `P` (step 1c of the proof of `lem:chain-of-cuts`)
  have hSP : S ⊆ linkVerts 𝓛 \ P.toFinset :=
    (h1c V D H 𝓛 (u, v) P S hHD h𝓛 hP heP huvH hSsep (by omega)).2
  have hPS : ∀ x ∈ P, x ∉ S := fun x hx hxS =>
    (Finset.mem_sdiff.1 (hSP hxS)).2 (List.mem_toFinset.2 hx)
  -- pigeonhole: a path `Q₀ ∈ 𝓠` that avoids `S`
  obtain ⟨Q₀, hQ₀, hQ₀S⟩ := exists_avoid_of_card_lt h𝓠.1 (by omega : S.card < 𝓠.card)
  obtain ⟨⟨a, haA, ha⟩, ⟨b, hbB, hb⟩⟩ := h𝓠.2 Q₀ hQ₀
  obtain ⟨s, t, hL₁⟩ := List.append_of_mem (List.mem_toFinset.1 haA)
  obtain ⟨s', t', hL₂⟩ := List.append_of_mem (List.mem_toFinset.1 hbB)
  -- `L₁` and `L₂` are walks of `F`
  have hPF : ∀ e ∈ listArcs P, e ∈ ((linkGraph 𝓛).union H).arcs := fun e heL =>
    Finset.mem_union_left _ (mem_linkGraph_arcs.2 ⟨P, hP, mem_listGraph_arcs.2
      ⟨heL, IsWalk.fst_ne_snd hPpath.1 heL⟩⟩)
  have hL₁F : IsWalk F L₁ := by
    refine isWalk_iff_listArcs.2 ⟨List.ne_nil_of_mem huL₁, fun x hx => hPverts x (hL₁P x hx),
      fun e heL => Finset.mem_erase.2 ⟨fun h => ?_, hPF e ?_⟩⟩
    · subst h; exact hdisj v (snd_mem_of_mem_listArcs heL) hvL₂
    · rw [hPL]; exact mem_listArcs_append.2 (Or.inl heL)
  have hL₂F : IsWalk F L₂ := by
    refine isWalk_iff_listArcs.2 ⟨List.ne_nil_of_mem hvL₂, fun x hx => hPverts x (hL₂P x hx),
      fun e heL => Finset.mem_erase.2 ⟨fun h => ?_, hPF e ?_⟩⟩
    · subst h; exact hdisj u huL₁ (fst_mem_of_mem_listArcs heL)
    · rw [hPL]; exact mem_listArcs_append.2 (Or.inr (Or.inl heL))
  have hQ₀F : IsWalk F Q₀ := (h𝓠.1.1 Q₀ hQ₀).1
  -- the walk `W = L₁[st(P), a] · Q₀ · L₂[b, en(P)]`
  have hc₁ := IsWalk.isChain hL₁F
  rw [hL₁, List.isChain_append] at hc₁
  have hc₂ := IsWalk.isChain hL₂F
  rw [hL₂, List.isChain_append, List.isChain_cons] at hc₂
  have hQ₀ne : Q₀ ≠ [] := List.ne_nil_of_mem (StartsAt.mem ha)
  have hWc : (s ++ Q₀ ++ t').IsChain (fun x y => (x, y) ∈ F.arcs) := by
    refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hc₁.1, IsWalk.isChain hQ₀F, ?_⟩, hc₂.2.1.2, ?_⟩
    · intro x hx y hy
      exact hc₁.2.2 x hx y (by rw [ha] at hy; simpa using hy)
    · intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ hQ₀ne, hb] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hc₂.2.1.1 y hy
  have hWF : IsWalk (F.deleteVerts S) (s ++ Q₀ ++ t') := by
    refine isWalk_deleteVerts_iff.2 ⟨⟨by simp [hQ₀ne], fun x hx => ?_, hWc⟩, fun x hx => ?_⟩
    · simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact IsWalk.mem_verts hL₁F (by rw [hL₁]; simp [hx])
      · exact IsWalk.mem_verts hQ₀F hx
      · exact IsWalk.mem_verts hL₂F (by rw [hL₂]; simp [hx])
    · simp only [List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hPS x (hL₁P x (by rw [hL₁]; simp [hx]))
      · exact hQ₀S x hx
      · exact hPS x (hL₂P x (by rw [hL₂]; simp [hx]))
  -- its ends are the ends of `P`
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, StartsAt P p₀ := ⟨_, startsAt_head (IsPath.ne_nil hPpath)⟩
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, EndsAt P p₁ := ⟨_, endsAt_getLast (IsPath.ne_nil hPpath)⟩
  have hWs : StartsAt (s ++ Q₀ ++ t') p₀ := by
    rw [StartsAt, hPL, hL₁] at hp₀
    rw [StartsAt, ← hp₀]
    cases s with
    | nil => simp only [List.nil_append, List.head?_append, List.head?_cons]; rw [ha]; rfl
    | cons x s => simp
  have hWe : EndsAt (s ++ Q₀ ++ t') p₁ := by
    rw [EndsAt, hPL, hL₂] at hp₁
    rw [EndsAt, ← hp₁]
    rcases List.eq_nil_or_concat t' with rfl | ⟨l, z, rfl⟩
    · rw [List.append_nil, List.getLast?_append_of_ne_nil _ hQ₀ne, hb, ← List.append_assoc,
        List.getLast?_concat]
    · rw [List.concat_eq_append, ← List.append_assoc, ← List.cons_append, ← List.append_assoc,
        ← List.append_assoc, List.getLast?_concat, List.getLast?_concat]
  obtain ⟨R, hR, hRs, hRe, -, -⟩ := hW V (F.deleteVerts S) (s ++ Q₀ ++ t') p₀ p₁ hWF hWs hWe
  exact hSsep R hR ⟨⟨p₀, mem_starts_of_startsAt hP hp₀, hRs⟩, ⟨p₁, mem_ends_of_endsAt hP hp₁, hRe⟩⟩

end Paper.Proofs
