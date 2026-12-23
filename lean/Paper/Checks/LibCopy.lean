import Paper.Lib.Linkages

/-!
# Unconditional copies of the helper lemmas that take a claim as an argument

In `Paper.Lib`, a helper whose content is a claim of the paper takes that claim (a `Paper.Statements`
def) as its first argument, so that the proofs that use it record the claim among their hypotheses.
The checks (non-vacuity witnesses, evaluations, refutations) are not subject to the proof rule: this
file gives them the same lemmas without that argument, under the same names in the namespace
`Paper.Checks.LibCopy`, proved directly from the definitions. Nothing in `Paper.Proofs` or
`Paper.Main` may import this file.
-/

namespace Paper.Checks.LibCopy

open Paper.Defs

variable {V : Type}

/-! ### Trivial paths, reversal, concatenation, subgraphs (Section 3.1) -/

section Walks

variable {D D' : Digraph V} {W W₁ W₂ Q Q₁ Q₂ : List V} {a b u v x y : V} {e : V × V}

theorem isPath_singleton (hv : v ∈ D.verts) : IsPath D [v] :=
  ⟨Paper.Lib.isWalk_singleton hv, List.nodup_singleton _⟩

@[simp] theorem isPath_singleton_iff : IsPath D [v] ↔ v ∈ D.verts :=
  ⟨fun h => Paper.Lib.IsPath.mem_verts h (List.mem_singleton_self v), isPath_singleton⟩

theorem IsWalk.concat (h₁ : IsWalk D W₁) (h₂ : IsWalk D W₂) (hx₁ : EndsAt W₁ x)
    (hx₂ : StartsAt W₂ x) : IsWalk D (concat W₁ W₂) := by
  rw [Paper.Lib.isWalk_iff_listArcs]
  refine ⟨by simp [Paper.Lib.IsWalk.ne_nil h₁], fun v hv => ?_, fun e he => ?_⟩
  · rcases (Paper.Lib.mem_concat hx₁ hx₂).1 hv with hv | hv
    · exact Paper.Lib.IsWalk.mem_verts h₁ hv
    · exact Paper.Lib.IsWalk.mem_verts h₂ hv
  · rcases (Paper.Lib.mem_listArcs_concat hx₁ hx₂).1 he with he | he
    · exact Paper.Lib.IsWalk.mem_arcs h₁ he
    · exact Paper.Lib.IsWalk.mem_arcs h₂ he

theorem StartsAt.concat (h : StartsAt Q₁ x) (Q₂ : List V) : StartsAt (concat Q₁ Q₂) x :=
  Paper.Lib.StartsAt.append h _

theorem EndsAt.concat (h₁ : EndsAt Q₁ x) (h₂ : StartsAt Q₂ x) (h₃ : EndsAt Q₂ y) :
    EndsAt (concat Q₁ Q₂) y := by
  rw [Paper.Lib.StartsAt.eq_cons h₂] at h₃
  rw [Paper.Lib.concat_eq]
  by_cases hT : Q₂.tail = []
  · rw [hT] at h₃ ⊢; rw [List.append_nil]; rw [Paper.Lib.endsAt_singleton] at h₃; exact h₃ ▸ h₁
  · exact Paper.Lib.EndsAt.append ((Paper.Lib.endsAt_cons_of_ne_nil hT).1 h₃) _

theorem IsPath.concat (h₁ : IsPath D Q₁) (h₂ : IsPath D Q₂) (hx₁ : EndsAt Q₁ x)
    (hx₂ : StartsAt Q₂ x) (hd : ∀ v ∈ Q₁, v ∈ Q₂ → v = x) : IsPath D (concat Q₁ Q₂) := by
  refine ⟨IsWalk.concat h₁.1 h₂.1 hx₁ hx₂, ?_⟩
  have h2 := h₂.2
  rw [Paper.Lib.StartsAt.eq_cons hx₂, List.nodup_cons] at h2
  rw [Paper.Lib.concat_eq]
  refine List.nodup_append.2 ⟨h₁.2, h2.2, fun a ha b hb hab => ?_⟩
  subst hab
  have := hd a ha (List.mem_of_mem_tail hb)
  subst this
  exact h2.1 hb

variable [DecidableEq V]

theorem IsSubgraph.rev {F D : Digraph V} (h : F.IsSubgraph D) : F.rev.IsSubgraph D.rev :=
  ⟨h.1, Finset.image_subset_image h.2⟩

@[simp] theorem rev_isSubgraph_rev_iff {F D : Digraph V} :
    F.rev.IsSubgraph D.rev ↔ F.IsSubgraph D :=
  ⟨fun h => by simpa using IsSubgraph.rev h, IsSubgraph.rev⟩

theorem rev_isSubgraph_iff {F D : Digraph V} : F.rev.IsSubgraph D ↔ F.IsSubgraph D.rev := by
  rw [← rev_isSubgraph_rev_iff, Paper.Lib.Digraph.rev_rev]

theorem IsWalk.reverse (h : IsWalk D W) : IsWalk D.rev W.reverse := by
  refine ⟨by simp [Paper.Lib.IsWalk.ne_nil h],
    fun v hv => (Paper.Lib.IsWalk.mem_verts h (List.mem_reverse.1 hv) : v ∈ D.verts), ?_⟩
  rw [List.isChain_reverse]
  exact (Paper.Lib.IsWalk.isChain h).imp fun a b hab => by simpa using hab

@[simp] theorem isWalk_reverse_rev : IsWalk D.rev W.reverse ↔ IsWalk D W :=
  ⟨fun h => by simpa using IsWalk.reverse h, IsWalk.reverse⟩

theorem isWalk_rev_iff : IsWalk D.rev W ↔ IsWalk D W.reverse := by
  conv_lhs => rw [← List.reverse_reverse W]
  exact isWalk_reverse_rev

theorem IsPath.reverse (h : IsPath D Q) : IsPath D.rev Q.reverse :=
  ⟨IsWalk.reverse h.1, List.nodup_reverse.2 h.2⟩

@[simp] theorem isPath_reverse_rev : IsPath D.rev Q.reverse ↔ IsPath D Q :=
  ⟨fun h => by simpa using IsPath.reverse h, IsPath.reverse⟩

theorem isPath_rev_iff : IsPath D.rev Q ↔ IsPath D Q.reverse := by
  conv_lhs => rw [← List.reverse_reverse Q]
  exact isPath_reverse_rev

theorem IsWalk.listGraph_isSubgraph (h : IsWalk D W) : (listGraph W).IsSubgraph D :=
  Paper.Lib.listGraph_isSubgraph_iff.2
    ⟨fun _ hv => Paper.Lib.IsWalk.mem_verts h hv, fun _ he _ => Paper.Lib.IsWalk.mem_arcs h he⟩

theorem IsPath.listGraph_isSubgraph (h : IsPath D Q) : (listGraph Q).IsSubgraph D :=
  IsWalk.listGraph_isSubgraph h.1

theorem IsCycle.cycleGraph_isSubgraph {C : List V} (h : IsCycle D C) :
    (cycleGraph C).IsSubgraph D := by
  refine ⟨by rw [Paper.Lib.cycleGraph_verts]; exact Paper.Lib.IsWalk.toFinset_subset h.2.1.1,
    fun e he => ?_⟩
  rcases (Paper.Lib.IsCycle.mem_cycleGraph_arcs h).1 he with he | ⟨h1, h2⟩
  · exact Paper.Lib.IsWalk.mem_arcs h.2.1.1 he
  · obtain ⟨-, -, a, b, ha, hb, hab⟩ := h
    rw [ha] at h1; rw [hb] at h2
    cases h1; cases h2; exact hab

omit [DecidableEq V] in
theorem isPath_of_infix {Y : List V} (hQ : IsPath D Q) (hY : Y <:+: Q) (hne : Y ≠ []) : IsPath D Y :=
  ⟨Paper.Lib.IsWalk.infix hQ.1 hY hne, hY.nodup hQ.2⟩

omit [DecidableEq V] in
theorem isPath_take (hQ : IsPath D Q) {n : ℕ} (hn : n ≠ 0) : IsPath D (Q.take n) :=
  ⟨Paper.Lib.IsWalk.take hQ.1 hn, hQ.2.sublist (List.take_sublist n Q)⟩

omit [DecidableEq V] in
theorem isPath_drop (hQ : IsPath D Q) {n : ℕ} (hn : n < Q.length) : IsPath D (Q.drop n) :=
  ⟨Paper.Lib.IsWalk.drop hQ.1 hn, hQ.2.sublist (List.drop_sublist n Q)⟩

end Walks

/-! ### Walks to paths and reachability (Section 3.1) -/

section Reach

variable {D D' : Digraph V} {W : List V} {u v w x : V}

theorem exists_path_of_walk (hW : IsWalk D W) (hu : StartsAt W u) (hv : EndsAt W v) :
    ∃ Q, IsPath D Q ∧ StartsAt Q u ∧ EndsAt Q v ∧ Q.Sublist W ∧ listArcs Q ⊆ listArcs W := by
  classical
  induction W generalizing u with
  | nil => exact absurd hu (Paper.Lib.not_startsAt_nil u)
  | cons a W ih =>
    rw [Paper.Lib.startsAt_cons] at hu
    subst hu
    by_cases hW' : W = []
    · subst hW'
      rw [Paper.Lib.endsAt_singleton] at hv
      subst hv
      exact ⟨[a], isPath_singleton (Paper.Lib.IsWalk.mem_verts hW (List.mem_singleton_self a)),
        by simp, by simp, List.Sublist.refl _, by simp⟩
    · obtain ⟨b, hb⟩ := Paper.Lib.exists_startsAt hW'
      have hWw : IsWalk D W := Paper.Lib.IsWalk.of_cons hW hW'
      obtain ⟨Q', hQ'P, hQ's, hQ'e, hQ'sub, hQ'arcs⟩ :=
        ih hWw hb ((Paper.Lib.endsAt_cons_of_ne_nil hW').1 hv)
      have hsuf : listArcs W ⊆ listArcs (a :: W) :=
        Paper.Lib.listArcs_subset_of_infix (List.suffix_cons a W).isInfix
      by_cases ha : a ∈ Q'
      · refine ⟨Q'.drop (Q'.idxOf a),
          isPath_drop hQ'P (List.idxOf_lt_length_of_mem ha), ?_, ?_, ?_, ?_⟩
        · rw [Paper.Lib.startsAt_drop]; exact List.getElem?_idxOf ha
        · exact (Paper.Lib.endsAt_drop (List.idxOf_lt_length_of_mem ha)).2 hQ'e
        · exact ((List.drop_sublist _ _).trans hQ'sub).trans (List.sublist_cons_self a W)
        · exact fun e he => hsuf (hQ'arcs
            (Paper.Lib.listArcs_subset_of_infix (List.drop_suffix _ _).isInfix he))
      · have hab : (a, b) ∈ D.arcs := by
          rw [Paper.Lib.StartsAt.eq_cons hb] at hW
          exact (Paper.Lib.isWalk_cons_cons.1 hW).1
        refine ⟨a :: Q', Paper.Lib.IsPath.cons hQ'P hQ's hab ha, by simp,
          (Paper.Lib.endsAt_cons_of_ne_nil (Paper.Lib.StartsAt.ne_nil hQ's)).2 hQ'e,
          hQ'sub.cons_cons a, ?_⟩
        intro e he
        rw [Paper.Lib.StartsAt.eq_cons hQ's, Paper.Lib.listArcs_cons_cons] at he
        rcases List.mem_cons.1 he with rfl | he
        · rw [Paper.Lib.StartsAt.eq_cons hb, Paper.Lib.listArcs_cons_cons]
          exact List.mem_cons_self
        · rw [← Paper.Lib.StartsAt.eq_cons hQ's] at he; exact hsuf (hQ'arcs he)

theorem exists_path_of_walk' [DecidableEq V] (hW : IsWalk D W) (hu : StartsAt W u)
    (hv : EndsAt W v) :
    ∃ Q, IsPath D Q ∧ StartsAt Q u ∧ EndsAt Q v ∧ (∀ x ∈ Q, x ∈ W) ∧
      (listGraph Q).IsSubgraph (listGraph W) := by
  obtain ⟨Q, hQ, hQu, hQv, hsub, harcs⟩ := exists_path_of_walk hW hu hv
  refine ⟨Q, hQ, hQu, hQv, fun x hx => hsub.subset hx, fun x hx => ?_, fun e he => ?_⟩
  · exact Paper.Lib.mem_listGraph_verts.2 (hsub.subset (Paper.Lib.mem_listGraph_verts.1 hx))
  · rw [Paper.Lib.mem_listGraph_arcs] at he ⊢
    exact ⟨harcs he.1, he.2⟩

theorem IsWalk.reachable (h : IsWalk D W) (hu : StartsAt W u) (hv : EndsAt W v) :
    Reachable D u v := by
  obtain ⟨Q, hQ, hQu, hQv, -⟩ := exists_path_of_walk h hu hv
  exact ⟨Q, hQ, hQu, hQv⟩

theorem reachable_iff_exists_walk :
    Reachable D u v ↔ ∃ W, IsWalk D W ∧ StartsAt W u ∧ EndsAt W v :=
  ⟨fun ⟨Q, hQ, hu, hv⟩ => ⟨Q, hQ.1, hu, hv⟩, fun ⟨_, hW, hu, hv⟩ => IsWalk.reachable hW hu hv⟩

theorem Reachable.refl (hv : v ∈ D.verts) : Reachable D v v :=
  ⟨[v], isPath_singleton hv, by simp, by simp⟩

@[simp] theorem reachable_self_iff : Reachable D v v ↔ v ∈ D.verts :=
  ⟨Paper.Lib.Reachable.mem_verts_left, Reachable.refl⟩

theorem Reachable.trans (h₁ : Reachable D u v) (h₂ : Reachable D v w) : Reachable D u w := by
  obtain ⟨Q₁, hQ₁, hu, hv⟩ := h₁
  obtain ⟨Q₂, hQ₂, hv', hw⟩ := h₂
  exact IsWalk.reachable (IsWalk.concat hQ₁.1 hQ₂.1 hv hv') (StartsAt.concat hu Q₂)
    (EndsAt.concat hv hv' hw)

theorem Reachable.arc_trans (h₁ : (u, v) ∈ D.arcs) (h₂ : Reachable D v w) : Reachable D u w :=
  Reachable.trans (Paper.Lib.Reachable.of_arc h₁) h₂

theorem Reachable.trans_arc (h₁ : Reachable D u v) (h₂ : (v, w) ∈ D.arcs) : Reachable D u w :=
  Reachable.trans h₁ (Paper.Lib.Reachable.of_arc h₂)

theorem Reachable.rev [DecidableEq V] (h : Reachable D u v) : Reachable D.rev v u := by
  obtain ⟨Q, hQ, hu, hv⟩ := h
  exact ⟨Q.reverse, IsPath.reverse hQ, Paper.Lib.startsAt_reverse.2 hv,
    Paper.Lib.endsAt_reverse.2 hu⟩

theorem reachable_rev_iff [DecidableEq V] : Reachable D.rev v u ↔ Reachable D u v :=
  ⟨fun h => by simpa using Reachable.rev h, Reachable.rev⟩

theorem IsWalk.reachable_of_mem (h : IsWalk D W) (hu : StartsAt W u) (hx : x ∈ W) :
    Reachable D u x := by
  classical
  have hlt := List.idxOf_lt_length_of_mem hx
  refine IsWalk.reachable (Paper.Lib.IsWalk.take h (n := W.idxOf x + 1) (by omega))
    ((Paper.Lib.startsAt_take (by omega)).2 hu) ?_
  rw [Paper.Lib.endsAt_take (by omega) (by omega)]
  simpa using List.getElem?_idxOf hx

theorem IsWalk.reachable_to_of_mem (h : IsWalk D W) (hv : EndsAt W v) (hx : x ∈ W) :
    Reachable D x v := by
  classical
  have hlt := List.idxOf_lt_length_of_mem hx
  exact IsWalk.reachable (Paper.Lib.IsWalk.drop h hlt)
    (Paper.Lib.startsAt_drop.2 (List.getElem?_idxOf hx)) ((Paper.Lib.endsAt_drop hlt).2 hv)

end Reach

/-! ### Subpaths (Section 3.1) -/

section Subpath

variable [DecidableEq V] {D : Digraph V} {Q : List V} {u v x : V}

theorem startsAt_subpath (hu : u ∈ Q) (h : Q.idxOf u ≤ Q.idxOf v) : StartsAt (subpath Q u v) u := by
  rw [Paper.Lib.startsAt_iff_head?, List.head?_eq_getElem?]
  exact Paper.Lib.getElem?_zero_subpath hu h

theorem endsAt_subpath (hv : v ∈ Q) (h : Q.idxOf u ≤ Q.idxOf v) : EndsAt (subpath Q u v) v := by
  rw [Paper.Lib.endsAt_iff_getLast?, List.getLast?_eq_getElem?, Paper.Lib.length_subpath hv h,
    Paper.Lib.getElem?_subpath, ite_eq_left (by omega),
    show Q.idxOf u + (Q.idxOf v + 1 - Q.idxOf u - 1) = Q.idxOf v by omega]
  exact List.getElem?_idxOf hv

theorem startsAt_subpath' (hQ : Q.Nodup) (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) :
    StartsAt (subpath Q u v) u :=
  startsAt_subpath hu (Paper.Lib.idxOf_le_of_eq_or_precedes hQ h)

theorem endsAt_subpath' (hQ : Q.Nodup) (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) :
    EndsAt (subpath Q u v) v := by
  have hv : v ∈ Q := by rcases h with rfl | h; exacts [hu, Paper.Lib.Precedes.mem_right h]
  exact endsAt_subpath hv (Paper.Lib.idxOf_le_of_eq_or_precedes hQ h)

theorem IsWalk.subpath (hW : IsWalk D Q) (hu : u ∈ Q) (h : Q.idxOf u ≤ Q.idxOf v) :
    IsWalk D (subpath Q u v) :=
  Paper.Lib.IsWalk.infix hW (Paper.Lib.subpath_infix Q u v) (Paper.Lib.subpath_ne_nil hu h)

theorem IsPath.subpath (hQ : IsPath D Q) (hu : u ∈ Q) (h : u = v ∨ Precedes Q u v) :
    IsPath D (subpath Q u v) :=
  isPath_of_infix hQ (Paper.Lib.subpath_infix Q u v)
    (Paper.Lib.subpath_ne_nil hu (Paper.Lib.idxOf_le_of_eq_or_precedes (Paper.Lib.IsPath.nodup hQ) h))

end Subpath

/-! ### Cycles and strong connectivity under reversal -/

section Cycles

variable [DecidableEq V] {D : Digraph V} {C : List V}

theorem IsCycle.reverse (h : IsCycle D C) : IsCycle D.rev C.reverse := by
  obtain ⟨h1, h2, a, b, ha, hb, hab⟩ := h
  exact ⟨by simpa using h1, IsPath.reverse h2, b, a, by simpa using hb, by simpa using ha,
    by simpa using hab⟩

@[simp] theorem isCycle_reverse_rev : IsCycle D.rev C.reverse ↔ IsCycle D C :=
  ⟨fun h => by simpa using IsCycle.reverse h, IsCycle.reverse⟩

@[simp] theorem isAcyclic_rev_iff : IsAcyclic D.rev ↔ IsAcyclic D := by
  constructor
  · intro h C hC; exact h _ (IsCycle.reverse hC)
  · intro h C hC
    have := IsCycle.reverse hC
    rw [Paper.Lib.Digraph.rev_rev] at this
    exact h _ this

theorem IsStronglyConnected.rev (h : IsStronglyConnected D) : IsStronglyConnected D.rev :=
  ⟨h.1, fun u hu v hv => Reachable.rev (h.2 v hv u hu)⟩

@[simp] theorem isStronglyConnected_rev_iff : IsStronglyConnected D.rev ↔ IsStronglyConnected D :=
  ⟨fun h => by simpa using IsStronglyConnected.rev h, IsStronglyConnected.rev⟩

end Cycles

/-! ### Linkages, well-linked sets and linked sets (Sections 3.1 and 3.3) -/

section Linkages

variable [DecidableEq V] {D D' : Digraph V} {R R' : Finset (List V)} {Q Q' : List V}
  {X Y X' Y' : Finset V} {x y : V}

theorem linkGraph_isSubgraph (h : ∀ Q ∈ R, IsWalk D Q) : (linkGraph R).IsSubgraph D :=
  Paper.Lib.biUnion_isSubgraph fun Q hQ => IsWalk.listGraph_isSubgraph (h Q hQ)

theorem IsLinkage.linkGraph_isSubgraph (h : IsLinkage D R) : (linkGraph R).IsSubgraph D :=
  Paper.Checks.LibCopy.linkGraph_isSubgraph fun _ hQ => (Paper.Lib.IsLinkage.isPath h hQ).1

theorem IsLinkage.eq_of_startsAt (h : IsLinkage D R) (hQ : Q ∈ R) (hQ' : Q' ∈ R)
    (hx : StartsAt Q x) (hx' : StartsAt Q' x) : Q = Q' :=
  Paper.Lib.IsLinkage.eq_of_mem h hQ hQ' (Paper.Lib.StartsAt.mem hx) (Paper.Lib.StartsAt.mem hx')

theorem IsLinkage.eq_of_endsAt (h : IsLinkage D R) (hQ : Q ∈ R) (hQ' : Q' ∈ R)
    (hx : EndsAt Q x) (hx' : EndsAt Q' x) : Q = Q' :=
  Paper.Lib.IsLinkage.eq_of_mem h hQ hQ' (Paper.Lib.EndsAt.mem hx) (Paper.Lib.EndsAt.mem hx')

theorem IsLinkage.rev (h : IsLinkage D R) : IsLinkage D.rev (linkRev R) := by
  refine ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩
  · rw [isPath_rev_iff]; exact h.1 _ (Paper.Lib.mem_linkRev.1 hQ)
  · have hne' : Q.reverse ≠ Q'.reverse := fun h' => hne (List.reverse_injective h')
    have := h.2 (Paper.Lib.mem_linkRev.1 hQ) (Paper.Lib.mem_linkRev.1 hQ') hne'
    simpa using this

@[simp] theorem isLinkage_linkRev_iff : IsLinkage D.rev (linkRev R) ↔ IsLinkage D R :=
  ⟨fun h => by simpa using IsLinkage.rev h, IsLinkage.rev⟩

theorem IsLinkage.card_starts (h : IsLinkage D R) : (starts R).card = R.card := by
  rw [starts, Finset.card_biUnion]
  · rw [Finset.card_eq_sum_ones R]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨x, hx⟩ := Paper.Lib.exists_startsAt (Paper.Lib.IsLinkage.ne_nil h hQ)
    rw [show Q.head? = some x from hx]; rfl
  · intro Q hQ Q' hQ' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [Option.mem_toFinset] at hx hx'
    exact IsLinkage.eq_of_startsAt h hQ hQ' hx hx'

theorem IsLinkage.card_ends (h : IsLinkage D R) : (ends R).card = R.card := by
  rw [← Paper.Lib.starts_linkRev, IsLinkage.card_starts (IsLinkage.rev h), Paper.Lib.card_linkRev]

theorem IsLinkage.card_le (h : IsLinkage D R) : R.card ≤ D.verts.card := by
  rw [← IsLinkage.card_starts h]
  exact Finset.card_le_card
    (Paper.Lib.starts_subset_linkVerts.trans (Paper.Lib.IsLinkage.linkVerts_subset h))

theorem IsXYLinkage.rev (h : IsXYLinkage D X Y R) : IsXYLinkage D.rev Y X (linkRev R) :=
  ⟨IsLinkage.rev h.1, fun Q hQ => by
    have := Paper.Lib.IsXYPath.reverse (h.2 _ (Paper.Lib.mem_linkRev.1 hQ)); simpa using this⟩

@[simp] theorem isXYLinkage_linkRev_iff : IsXYLinkage D.rev Y X (linkRev R) ↔ IsXYLinkage D X Y R :=
  ⟨fun h => by simpa using IsXYLinkage.rev h, IsXYLinkage.rev⟩

theorem IsXYLinkage.card_le_left (h : IsXYLinkage D X Y R) : R.card ≤ X.card := by
  rw [← IsLinkage.card_starts h.1]; exact Finset.card_le_card (Paper.Lib.IsXYLinkage.starts_subset h)

theorem IsXYLinkage.card_le_right (h : IsXYLinkage D X Y R) : R.card ≤ Y.card := by
  rw [← IsLinkage.card_ends h.1]; exact Finset.card_le_card (Paper.Lib.IsXYLinkage.ends_subset h)

theorem IsXYLinkage.starts_eq (h : IsXYLinkage D X Y R) (hc : R.card = X.card) : starts R = X :=
  Finset.eq_of_subset_of_card_le (Paper.Lib.IsXYLinkage.starts_subset h)
    (by rw [IsLinkage.card_starts h.1, hc])

theorem IsXYLinkage.ends_eq (h : IsXYLinkage D X Y R) (hc : R.card = Y.card) : ends R = Y :=
  Finset.eq_of_subset_of_card_le (Paper.Lib.IsXYLinkage.ends_subset h)
    (by rw [IsLinkage.card_ends h.1, hc])

theorem IsXYLinkage.existsUnique_startsAt (h : IsXYLinkage D X Y R) (hc : R.card = X.card)
    (hx : x ∈ X) : ∃! Q, Q ∈ R ∧ StartsAt Q x := by
  rw [← IsXYLinkage.starts_eq h hc, Paper.Lib.mem_starts] at hx
  obtain ⟨Q, hQ, hQx⟩ := hx
  exact ⟨Q, ⟨hQ, hQx⟩, fun Q' hQ' => IsLinkage.eq_of_startsAt h.1 hQ'.1 hQ hQ'.2 hQx⟩

theorem IsXYLinkage.existsUnique_endsAt (h : IsXYLinkage D X Y R) (hc : R.card = Y.card)
    (hy : y ∈ Y) : ∃! Q, Q ∈ R ∧ EndsAt Q y := by
  rw [← IsXYLinkage.ends_eq h hc, Paper.Lib.mem_ends] at hy
  obtain ⟨Q, hQ, hQy⟩ := hy
  exact ⟨Q, ⟨hQ, hQy⟩, fun Q' hQ' => IsLinkage.eq_of_endsAt h.1 hQ'.1 hQ hQ'.2 hQy⟩

theorem IsXYLinkage.exists_sub_starts (h : IsXYLinkage D X Y R) (hc : R.card = X.card)
    (hX' : X' ⊆ X) : ∃ R' ⊆ R, IsXYLinkage D X' Y R' ∧ R'.card = X'.card := by
  classical
  refine ⟨R.filter (fun Q => ∃ x ∈ X', StartsAt Q x), Finset.filter_subset _ _, ?_, ?_⟩
  · refine ⟨Paper.Lib.IsLinkage.subset h.1 (Finset.filter_subset _ _), fun Q hQ => ?_⟩
    rw [Finset.mem_filter] at hQ
    exact ⟨hQ.2, (h.2 Q hQ.1).2⟩
  · have hst : starts (R.filter (fun Q => ∃ x ∈ X', StartsAt Q x)) = X' := by
      ext x; rw [Paper.Lib.mem_starts]
      constructor
      · rintro ⟨Q, hQ, hx⟩
        obtain ⟨x', hx', hQx'⟩ := (Finset.mem_filter.1 hQ).2
        rwa [Paper.Lib.StartsAt.unique hx hQx']
      · intro hx
        obtain ⟨Q, ⟨hQ, hQx⟩, -⟩ := IsXYLinkage.existsUnique_startsAt h hc (hX' hx)
        exact ⟨Q, Finset.mem_filter.2 ⟨hQ, x, hx, hQx⟩, hQx⟩
    rw [← IsLinkage.card_starts (Paper.Lib.IsLinkage.subset h.1 (Finset.filter_subset _ _)), hst]

theorem IsXYLinkage.exists_sub_ends (h : IsXYLinkage D X Y R) (hc : R.card = Y.card)
    (hY' : Y' ⊆ Y) : ∃ R' ⊆ R, IsXYLinkage D X Y' R' ∧ R'.card = Y'.card := by
  obtain ⟨R', hR', h', hc'⟩ :=
    IsXYLinkage.exists_sub_starts (IsXYLinkage.rev h) (by rw [Paper.Lib.card_linkRev, hc]) hY'
  refine ⟨linkRev R', fun Q hQ => ?_, ?_, by rw [Paper.Lib.card_linkRev, hc']⟩
  · have := hR' (Paper.Lib.mem_linkRev.1 hQ)
    rw [Paper.Lib.mem_linkRev, List.reverse_reverse] at this; exact this
  · have := IsXYLinkage.rev h'; rwa [Paper.Lib.Digraph.rev_rev] at this

theorem isXYLinkage_trivial (hX : X ⊆ D.verts) :
    IsXYLinkage D X X (X.image (fun x => [x])) := by
  refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, fun Q hQ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ; exact isPath_singleton (hX hx)
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    have : x ≠ x' := fun h' => hne (by rw [h'])
    simpa using this
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    exact Paper.Lib.isXYPath_singleton_iff.2 ⟨hx, hx⟩

theorem WellLinkedTo.mono (hD : D.IsSubgraph D') (h : WellLinkedTo D X Y) : WellLinkedTo D' X Y :=
  fun X₀ hX₀ Y₀ hY₀ hc => let ⟨R, hR, hRc⟩ := h X₀ hX₀ Y₀ hY₀ hc;
    ⟨R, Paper.Lib.IsXYLinkage.mono hD hR, hRc⟩

theorem WellLinkedTo.subset (hX : X' ⊆ X) (hY : Y' ⊆ Y) (h : WellLinkedTo D X Y) :
    WellLinkedTo D X' Y' :=
  fun X₀ hX₀ Y₀ hY₀ hc => h X₀ (hX₀.trans hX) Y₀ (hY₀.trans hY) hc

theorem WellLinkedTo.rev (h : WellLinkedTo D X Y) : WellLinkedTo D.rev Y X := by
  intro Y₀ hY₀ X₀ hX₀ hc
  obtain ⟨R, hR, hRc⟩ := h X₀ hX₀ Y₀ hY₀ hc.symm
  exact ⟨linkRev R, IsXYLinkage.rev hR, by rw [Paper.Lib.card_linkRev, hRc, hc]⟩

@[simp] theorem wellLinkedTo_rev_iff : WellLinkedTo D.rev Y X ↔ WellLinkedTo D X Y :=
  ⟨fun h => by simpa using WellLinkedTo.rev h, WellLinkedTo.rev⟩

theorem IsLinkedSet.mono (hD : D.IsSubgraph D') (h : IsLinkedSet D X) : IsLinkedSet D' X :=
  fun X₁ h₁ X₂ h₂ hd hc => let ⟨R, hR, hRc⟩ := h X₁ h₁ X₂ h₂ hd hc;
    ⟨R, Paper.Lib.IsXYLinkage.mono hD hR, hRc⟩

theorem IsLinkedSet.subset (hX : X' ⊆ X) (h : IsLinkedSet D X) : IsLinkedSet D X' :=
  fun X₁ h₁ X₂ h₂ hd hc => h X₁ (h₁.trans hX) X₂ (h₂.trans hX) hd hc

theorem IsLinkedSet.rev (h : IsLinkedSet D X) : IsLinkedSet D.rev X := by
  intro X₁ h₁ X₂ h₂ hd hc
  obtain ⟨R, hR, hRc⟩ := h X₂ h₂ X₁ h₁ hd.symm hc.symm
  exact ⟨linkRev R, IsXYLinkage.rev hR, by rw [Paper.Lib.card_linkRev, hRc, hc]⟩

@[simp] theorem isLinkedSet_rev_iff : IsLinkedSet D.rev X ↔ IsLinkedSet D X :=
  ⟨fun h => by simpa using IsLinkedSet.rev h, IsLinkedSet.rev⟩

end Linkages

end Paper.Checks.LibCopy
