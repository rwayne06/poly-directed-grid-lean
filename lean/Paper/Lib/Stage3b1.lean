import Paper.Defs.Stage3b
import Paper.Lib.Linkages
import Paper.Lib.Stage3a1
import Mathlib.Order.Interval.Finset.Fin

/-!
# Helpers for the proofs of `sec:s3-pairing` to `sec:s3-growth` (Section 13, second part)

General facts about finite sets, symmetric differences, listings of finite sets of natural numbers
increasing for a key, and equivalences. None of them states a claim of the paper. `set_pieces` (the pieces
of a reference) uses the first and last vertices of concatenations and takes the claim
`sec_prelim_digraphs.concat_wd` as its argument `hC`.
-/

namespace Paper.Lib.Stage3b1

open Paper.Defs

/-- `|A △ B| + 2|A ∩ B| = |A| + |B|`. -/
theorem card_symmDiff_add {α : Type} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [symmDiff_def, Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  · exact disjoint_sdiff_sdiff

/-- The rank of an element in a listing of `X` that is increasing for a key: the index of `x` is the
number of elements of `X` with a smaller key. -/
theorem listing_symm_val {X : Finset ℕ} {r : ℕ} (key : ℕ → ℕ) (e : Fin r ≃ ↥X)
    (he : StrictMono (fun c => key (e c))) (x : ↥X) :
    ((e.symm x : Fin r) : ℕ) = (X.filter (fun y => key y < key x)).card := by
  have hinj : Function.Injective (fun c : Fin r => ((e c : ↥X) : ℕ)) :=
    fun c c' h => e.injective (Subtype.ext h)
  have : X.filter (fun y => key y < key x) =
      (Finset.Iio (e.symm x)).map ⟨fun c => ((e c : ↥X) : ℕ), hinj⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hy, hk⟩
      refine ⟨e.symm ⟨y, hy⟩, ?_, by simp⟩
      have := he.lt_iff_lt (a := e.symm ⟨y, hy⟩) (b := e.symm x)
      simp only [Equiv.apply_symm_apply] at this
      exact this.1 hk
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(e c).2, ?_⟩
      have := he.lt_iff_lt (a := c) (b := e.symm x)
      simp only [Equiv.apply_symm_apply] at this
      exact this.2 hc
  rw [this, Finset.card_map, Fin.card_Iio]

/-- The value of a pattern, in terms of ranks: for listings increasing for a key, the pattern of `f`
maps the index `c` to the rank of `f (ex c)` in `Y`. -/
theorem pat_val {X Y : Finset ℕ} {r : ℕ} (key : ℕ → ℕ) (ex : Fin r ≃ ↥X) (ey : Fin r ≃ ↥Y)
    (hey : StrictMono (fun c => key (ey c))) (f : ↥X ≃ ↥Y) (c : Fin r) :
    ((pat ex ey f c : Fin r) : ℕ) = (Y.filter (fun y => key y < key (f (ex c)))).card := by
  simp only [pat, Equiv.trans_apply]
  exact listing_symm_val key ey hey _

/-- The index of `ex c` in a listing increasing for a key is the rank of `ex c`. -/
theorem listing_rank {X : Finset ℕ} {r : ℕ} (key : ℕ → ℕ) (e : Fin r ≃ ↥X)
    (he : StrictMono (fun c => key (e c))) (c : Fin r) :
    (X.filter (fun y => key y < key (e c))).card = c := by
  have := listing_symm_val key e he (e c)
  simp only [Equiv.symm_apply_apply] at this
  exact this.symm

/-! ### Parts -/

section Parts

variable {V : Type} [DecidableEq V]

/-- A cluster `S_k` with `i ≤ k ≤ j` is a subgraph of the part `D_{i,j}`. -/
theorem S_isSubgraph_part {p : WLData V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k ≤ j) :
    (p.S k).IsSubgraph (p.part i j) := by
  refine Paper.Lib.IsSubgraph.trans ?_ (Paper.Lib.isSubgraph_union_left _ _)
  exact Paper.Lib.isSubgraph_biUnion (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- A path of a joining linkage `𝓟_k` with `i ≤ k < j` is a subgraph of the part `D_{i,j}`. -/
theorem P_isSubgraph_part {p : WLData V} {i j k : ℕ} (h1 : i ≤ k) (h2 : k < j) {Q : List V}
    (hQ : Q ∈ p.P k) : (listGraph Q).IsSubgraph (p.part i j) := by
  refine Paper.Lib.IsSubgraph.trans ?_ (Paper.Lib.isSubgraph_union_right _ _)
  exact Paper.Lib.listGraph_isSubgraph_linkGraph
    (Finset.mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨h1, h2⟩, hQ⟩)

/-- Parts are monotone in their interval. -/
theorem part_mono {p : WLData V} {i j i' j' : ℕ} (h1 : i' ≤ i) (h2 : j ≤ j') :
    (p.part i j).IsSubgraph (p.part i' j') := by
  refine Paper.Lib.union_isSubgraph ?_ ?_
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.biUnion_mono _ ?_)
      (Paper.Lib.isSubgraph_union_left _ _)
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    omega
  · refine Paper.Lib.IsSubgraph.trans (Paper.Lib.linkGraph_mono ?_)
      (Paper.Lib.isSubgraph_union_right _ _)
    intro Q hQ
    obtain ⟨k, hk, hQ⟩ := Finset.mem_biUnion.1 hQ
    rw [Finset.mem_Ico] at hk
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hQ⟩

end Parts

/-! ### Fibers and words -/

section Fibers

variable {V : Type} [DecidableEq V] [Inhabited V] (s : S3Refs V)

theorem mem_fiber {g h : ℕ} {X Y : Finset ℕ} {φ : ↥X ≃ ↥Y} :
    φ ∈ s.fiber g h X Y ↔ s.IsRealized g h φ := by
  simp [S3Refs.fiber]

theorem card_fiber_le_maxFiber {g h p : ℕ} {X Y : Finset ℕ} (hX : IsPSet s.N p X)
    (hY : IsPSet s.N p Y) : (s.fiber g h X Y).card ≤ s.maxFiber g h p := by
  unfold S3Refs.maxFiber
  have hmem : (X, Y) ∈ ((Finset.Icc 1 s.N).powersetCard p) ×ˢ ((Finset.Icc 1 s.N).powersetCard p) := by
    simp only [Finset.mem_product, Finset.mem_powersetCard]
    exact ⟨hX, hY⟩
  exact Finset.le_sup (f := fun XY : Finset ℕ × Finset ℕ => (s.fiber g h XY.1 XY.2).card) hmem

/-- The domain and the image of a word are `p`-sets. -/
theorem IsWord.psets {p g h : ℕ} {X Y : Finset ℕ} {f : ↥X ≃ ↥Y} {l : ℕ}
    (hw : s.IsWord p g h X Y f l) : IsPSet s.N p X ∧ IsPSet s.N p Y := by
  induction hw with
  | nil hX => exact ⟨hX, hX⟩
  | snoc f l e _ hZ _ ih => exact ⟨ih.1, hZ⟩

end Fibers

/-! ### Composite sets -/

section CompSet

theorem compSet_injective {X Y Z : Finset ℕ} (β : ↥Y ≃ ↥Z) :
    Function.Injective (fun φ : ↥X ≃ ↥Y => φ.trans β) := fun φ ψ h => by
  ext x
  have := congrArg (fun χ : ↥X ≃ ↥Z => β.symm (χ x)) h
  simpa using this

theorem card_compSet {X Y Z : Finset ℕ} (β : ↥Y ≃ ↥Z) (B : Finset (↥X ≃ ↥Y)) :
    (compSet β B).card = B.card :=
  Finset.card_image_of_injective _ (compSet_injective β)

theorem compSet_refl {X Y : Finset ℕ} (B : Finset (↥X ≃ ↥Y)) : compSet (Equiv.refl ↥Y) B = B := by
  simp [compSet]

theorem compSet_trans {X Y Z W : Finset ℕ} (β : ↥Y ≃ ↥Z) (γ : ↥Z ≃ ↥W) (B : Finset (↥X ≃ ↥Y)) :
    compSet (β.trans γ) B = compSet γ (compSet β B) := by
  simp only [compSet, Finset.image_image]
  rfl

theorem compSet_symm_compSet {X Y Z : Finset ℕ} (β : ↥Y ≃ ↥Z) (B : Finset (↥X ≃ ↥Y)) :
    compSet β.symm (compSet β B) = B := by
  rw [← compSet_trans]
  simp [compSet_refl]

theorem compSet_symmDiff {X Y Z : Finset ℕ} (β : ↥Y ≃ ↥Z) (A B : Finset (↥X ≃ ↥Y)) :
    compSet β (symmDiff A B) = symmDiff (compSet β A) (compSet β B) := by
  simp only [compSet]
  exact Finset.image_symmDiff _ _ (compSet_injective β)

theorem card_compSet_symmDiff {X Y Z : Finset ℕ} (β : ↥Y ≃ ↥Z) (A B : Finset (↥X ≃ ↥Y)) :
    (symmDiff (compSet β A) (compSet β B)).card = (symmDiff A B).card := by
  rw [← compSet_symmDiff, card_compSet]

theorem card_symmDiff_triangle {α : Type} [DecidableEq α] (A B C : Finset α) :
    (symmDiff A C).card ≤ (symmDiff A B).card + (symmDiff B C).card := by
  calc (symmDiff A C).card ≤ (symmDiff A B ∪ symmDiff B C).card :=
        Finset.card_le_card (symmDiff_triangle A B C)
    _ ≤ _ := Finset.card_union_le _ _

end CompSet

/-! ### Ranks for a key -/

section Ranks

/-- The rank of `y` in `S` for the order given by `key`: the number of elements of `S` with a smaller
key. -/
def rk (S : Finset ℕ) (key : ℕ → ℕ) (y : ℕ) : ℕ := (S.filter (fun z => key z < key y)).card

theorem rk_lt_rk_of_lt {S : Finset ℕ} {key : ℕ → ℕ} {y y' : ℕ} (hy : y ∈ S)
    (h : key y < key y') : rk S key y < rk S key y' := by
  unfold rk
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩
  · have := hsub (Finset.mem_filter.2 ⟨hy, h⟩)
    simp at this

theorem rk_lt_iff {S : Finset ℕ} {key : ℕ → ℕ} (hk : Set.InjOn key S) {y y' : ℕ} (hy : y ∈ S)
    (hy' : y' ∈ S) : rk S key y < rk S key y' ↔ key y < key y' := by
  refine ⟨fun h => ?_, rk_lt_rk_of_lt hy⟩
  rcases lt_trichotomy (key y) (key y') with h1 | h1 | h1
  · exact h1
  · rw [hk hy hy' h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (rk_lt_rk_of_lt hy' h1) (not_lt.2 h.le)

theorem rk_le_iff {S : Finset ℕ} {key : ℕ → ℕ} (hk : Set.InjOn key S) {y y' : ℕ} (hy : y ∈ S)
    (hy' : y' ∈ S) : rk S key y ≤ rk S key y' ↔ key y ≤ key y' := by
  rw [← not_lt, ← not_lt, rk_lt_iff hk hy' hy]

theorem rk_injOn {S : Finset ℕ} {key : ℕ → ℕ} (hk : Set.InjOn key S) {y y' : ℕ} (hy : y ∈ S)
    (hy' : y' ∈ S) (h : rk S key y = rk S key y') : y = y' := by
  rcases lt_trichotomy (key y) (key y') with h1 | h1 | h1
  · exact absurd h (rk_lt_rk_of_lt hy h1).ne
  · exact hk hy hy' h1
  · exact absurd h (rk_lt_rk_of_lt hy' h1).ne'

theorem rk_lt_card {S : Finset ℕ} {key : ℕ → ℕ} {y : ℕ} (hy : y ∈ S) : rk S key y < S.card := by
  unfold rk
  apply Finset.card_lt_card
  exact Finset.filter_ssubset.2 ⟨y, hy, lt_irrefl _⟩

theorem rk_surj {S : Finset ℕ} {key : ℕ → ℕ} (hk : Set.InjOn key S) {c : ℕ} (hc : c < S.card) :
    ∃ y ∈ S, rk S key y = c := by
  obtain ⟨y, hy, h⟩ := Finset.surj_on_of_inj_on_of_card_le (s := S) (t := Finset.range S.card)
    (fun y _ => rk S key y) (fun y hy => Finset.mem_range.2 (rk_lt_card hy))
    (fun y y' hy hy' h => rk_injOn hk hy hy' h) (by simp) c (Finset.mem_range.2 hc)
  exact ⟨y, hy, h.symm⟩

/-- A finite set of natural numbers on which `key` is injective has a listing increasing for `key`. -/
theorem exists_listing {X : Finset ℕ} {key : ℕ → ℕ} (hk : Set.InjOn key X) {r : ℕ}
    (hr : X.card = r) : ∃ e : Fin r ≃ ↥X, IsListingBy key e := by
  subst hr
  let F : ↥X → Fin X.card := fun x => ⟨rk X key x, rk_lt_card x.2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => Subtype.ext (rk_injOn hk x.2 y.2 (congrArg Fin.val h)), fun c => ?_⟩
    obtain ⟨y, hy, h⟩ := rk_surj hk c.2
    exact ⟨⟨y, hy⟩, Fin.ext h⟩
  refine ⟨(Equiv.ofBijective F hF).symm, fun c c' hcc => ?_⟩
  have h1 : F ((Equiv.ofBijective F hF).symm c) = c := (Equiv.ofBijective F hF).apply_symm_apply c
  have h2 : F ((Equiv.ofBijective F hF).symm c') = c' :=
    (Equiv.ofBijective F hF).apply_symm_apply c'
  have : rk X key ((Equiv.ofBijective F hF).symm c) < rk X key ((Equiv.ofBijective F hF).symm c') := by
    have e1 := congrArg Fin.val h1
    have e2 := congrArg Fin.val h2
    simp only [F] at e1 e2
    rw [e1, e2]; exact hcc
  exact (rk_lt_iff hk (Subtype.prop _) (Subtype.prop _)).1 this

/-- For a listing increasing for `key`, the rank of `e c` is `c`. -/
theorem rk_listing {X : Finset ℕ} {r : ℕ} {key : ℕ → ℕ} (e : Fin r ≃ ↥X) (he : IsListingBy key e)
    (c : Fin r) : rk X key (e c) = c :=
  listing_rank key e he c

/-- A bijection that is increasing for `key` preserves ranks. -/
theorem rk_of_incr {X Y : Finset ℕ} {key : ℕ → ℕ} (hX : Set.InjOn key X) (f : ↥X ≃ ↥Y)
    (hf : IsIncrBy key f) (x : ↥X) : rk Y key (f x) = rk X key x := by
  unfold rk
  symm
  apply Finset.card_bij (fun z hz => ((f ⟨z, (Finset.mem_filter.1 hz).1⟩ : ↥Y) : ℕ))
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨(f _).2, hf _ _ hz.2⟩
  · intro z hz z' hz' h
    have := f.injective (Subtype.ext h)
    simpa using this
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨(f.symm ⟨y, hy.1⟩ : ℕ), Finset.mem_filter.2 ⟨(f.symm ⟨y, hy.1⟩).2, ?_⟩, by simp⟩
    rcases lt_trichotomy (key (f.symm ⟨y, hy.1⟩)) (key x) with h1 | h1 | h1
    · exact h1
    · exfalso
      have : f.symm ⟨y, hy.1⟩ = x := Subtype.ext (hX (f.symm _).2 x.2 h1)
      rw [← this] at hy
      simp at hy
    · exfalso
      have := hf _ _ h1
      simp only [Equiv.apply_symm_apply] at this
      exact lt_asymm this hy.2

end Ranks

/-! ### Positions in a list -/

section ListPos

variable {V : Type} [DecidableEq V]

open scoped Classical in
/-- For a list without repetition and a bijection `f` from `S` onto its entries, the number of
`y ∈ S` such that `f y` precedes `f x` is the index of `f x`. -/
theorem card_filter_precedes {l : List V} (hl : l.Nodup) {S : Finset ℕ} {f : ℕ → V}
    (hf : Set.BijOn f S l.toFinset) {x : ℕ} (hx : x ∈ S) :
    (S.filter (fun y => Precedes l (f y) (f x))).card = l.idxOf (f x) := by
  have hfx : f x ∈ l := List.mem_toFinset.1 (hf.mapsTo hx)
  have himg : (S.filter (fun y => Precedes l (f y) (f x))).image f = (l.take (l.idxOf (f x))).toFinset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨y, ⟨hy, hp⟩, rfl⟩
      rw [Paper.Lib.precedes_iff_idxOf hl] at hp
      exact (List.mem_take_iff_idxOf_lt hp.1).2 hp.2.2
    · intro hv
      have hvl : v ∈ l := List.mem_of_mem_take hv
      obtain ⟨y, hy, rfl⟩ := hf.surjOn (List.mem_toFinset.2 hvl)
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      rw [Paper.Lib.precedes_iff_idxOf hl]
      exact ⟨hvl, hfx, (List.mem_take_iff_idxOf_lt hvl).1 hv⟩
  rw [← Finset.card_image_of_injOn (f := f), himg, List.toFinset_card_of_nodup (hl.sublist
    (List.take_sublist _ _)), List.length_take]
  · exact min_eq_left (List.idxOf_lt_length_iff.2 hfx).le
  · intro y hy y' hy' h
    exact hf.injOn (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy').1 h

end ListPos

/-! ### Projections of the setting of `def:s3-oneshift-refs` -/

section Setting

variable {V : Type} [DecidableEq V] {s : S3Refs V}

theorem set_N_pos (hs : s.IsSetting) : 1 ≤ s.N := hs.1

theorem set_wlpath (hs : s.IsSetting) : IsWLPath s.D s.P s.N 1 s.m := hs.2.1

theorem set_cluster (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) :
    IsOrderOf (s.ordA i) (s.P.A i) ∧ IsOrderOf (s.ordB i) (s.P.B i) ∧
    HasOneShiftRouting (s.P.S i) (s.ordA i) (s.ordB i) ∧
    IsLinkage (s.P.S i) (s.L i) ∧ (s.L i).card = s.N ∧
    ∀ e ∈ ((s.ordA i).zip (s.ordB i)).toFinset, ∃ Q ∈ s.L i, StartsAt Q e.1 ∧ EndsAt Q e.2 :=
  hs.2.2.1 i hi

theorem set_bij (hs : s.IsSetting) :
    Set.BijOn s.ref (Finset.Icc 1 s.N : Set ℕ) (references s.P s.L 1 s.m : Set (List V)) :=
  hs.2.2.2

theorem set_m_pos (hs : s.IsSetting) : 1 ≤ s.m := (set_wlpath hs).2.1

theorem set_cardA (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) :
    (s.P.A i).card = s.N :=
  ((set_wlpath hs).2.2.2.2.1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).2.2.2.1

theorem set_cardB (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) :
    (s.P.B i).card = s.N :=
  ((set_wlpath hs).2.2.2.2.1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).2.2.2.2.1

theorem set_lengthA (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) :
    (s.ordA i).length = s.N := by
  have h := (set_cluster hs hi).1
  rw [← List.toFinset_card_of_nodup h.1, h.2, set_cardA hs hi]

theorem set_lengthB (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) :
    (s.ordB i).length = s.N := by
  have h := (set_cluster hs hi).2.1
  rw [← List.toFinset_card_of_nodup h.1, h.2, set_cardB hs hi]

end Setting

/-! ### Counting through a bijection -/

/-- If `f` maps `S` bijectively onto `T`, the elements of `S` whose image satisfies `P` are as many
as the elements of `T` that satisfy `P`. -/
theorem card_filter_bijOn {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β} {f : α → β}
    (hf : Set.BijOn f S T) (P : β → Prop) [DecidablePred P] :
    (S.filter (fun x => P (f x))).card = (T.filter P).card := by
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hf.mapsTo hx.1, hx.2⟩
  · intro x hx y hy h
    exact hf.injOn (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨x, hx, rfl⟩ := hf.surjOn hy.1
    exact ⟨x, Finset.mem_filter.2 ⟨hx, hy.2⟩, rfl⟩

/-- The number of `k ∈ [1, N]` with `a < k < b` is `b - a - 1` when `b ≤ N + 1`. -/
theorem card_filter_Icc_between (N a b : ℕ) (hb : b ≤ N + 1) :
    ((Finset.Icc 1 N).filter (fun k => a < k ∧ k < b)).card = b - a - 1 := by
  have : (Finset.Icc 1 N).filter (fun k => a < k ∧ k < b) = Finset.Ioo a b := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [this, Nat.card_Ioo]

/-! ### Moving one element of a finite set -/

section Move

/-- The bijection from `S` onto `insert t (S.erase x₀)` that sends `x₀` to `t` and fixes the other
elements (for `x₀ ∈ S` and `t ∉ S.erase x₀`). -/
def moveEquiv (S : Finset ℕ) {x₀ : ℕ} (hx₀ : x₀ ∈ S) (t : ℕ) (ht : t ∉ S.erase x₀) :
    ↥S ≃ ↥(insert t (S.erase x₀)) where
  toFun x := ⟨if (x : ℕ) = x₀ then t else x, by
    by_cases h : (x : ℕ) = x₀
    · simp [h]
    · simp only [h, ite_false]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, x.2⟩)⟩
  invFun y := ⟨if (y : ℕ) = t then x₀ else y, by
    by_cases h : (y : ℕ) = t
    · simp [h, hx₀]
    · simp only [h, ite_false]
      have := y.2
      rw [Finset.mem_insert] at this
      exact (Finset.mem_erase.1 (this.resolve_left h)).2⟩
  left_inv x := by
    apply Subtype.ext
    by_cases h : (x : ℕ) = x₀
    · simp [h]
    · have : (x : ℕ) ≠ t := fun e => ht (e ▸ Finset.mem_erase.2 ⟨h, x.2⟩)
      simp [h, this]
  right_inv y := by
    apply Subtype.ext
    by_cases h : (y : ℕ) = t
    · simp [h]
    · have hy := y.2
      rw [Finset.mem_insert] at hy
      have : (y : ℕ) ≠ x₀ := (Finset.mem_erase.1 (hy.resolve_left h)).1
      simp [h, this]

theorem moveEquiv_apply (S : Finset ℕ) {x₀ : ℕ} (hx₀ : x₀ ∈ S) (t : ℕ) (ht : t ∉ S.erase x₀)
    (x : ↥S) : ((moveEquiv S hx₀ t ht x : ↥(insert t (S.erase x₀))) : ℕ) =
      if (x : ℕ) = x₀ then t else x := rfl

/-- The bijection from `insert u S` onto `insert v S` that sends `u` to `v` and fixes the elements of
`S` (for `u, v ∉ S`). -/
def swapInsert (u v : ℕ) (S : Finset ℕ) (hu : u ∉ S) (hv : v ∉ S) :
    ↥(insert u S) ≃ ↥(insert v S) where
  toFun x := ⟨if (x : ℕ) = u then v else x, by
    by_cases h : (x : ℕ) = u
    · simp [h]
    · simp only [h, ite_false]
      have := x.2
      rw [Finset.mem_insert] at this
      exact Finset.mem_insert_of_mem (this.resolve_left h)⟩
  invFun y := ⟨if (y : ℕ) = v then u else y, by
    by_cases h : (y : ℕ) = v
    · simp [h]
    · simp only [h, ite_false]
      have := y.2
      rw [Finset.mem_insert] at this
      exact Finset.mem_insert_of_mem (this.resolve_left h)⟩
  left_inv x := by
    apply Subtype.ext
    by_cases h : (x : ℕ) = u
    · simp [h]
    · have hx := x.2
      rw [Finset.mem_insert] at hx
      have : (x : ℕ) ≠ v := fun e => hv (e ▸ hx.resolve_left h)
      simp [h, this]
  right_inv y := by
    apply Subtype.ext
    by_cases h : (y : ℕ) = v
    · simp [h]
    · have hy := y.2
      rw [Finset.mem_insert] at hy
      have : (y : ℕ) ≠ u := fun e => hu (e ▸ hy.resolve_left h)
      simp [h, this]

theorem swapInsert_apply (u v : ℕ) (S : Finset ℕ) (hu : u ∉ S) (hv : v ∉ S) (x : ↥(insert u S)) :
    ((swapInsert u v S hu hv x : ↥(insert v S)) : ℕ) = if (x : ℕ) = u then v else x := rfl

end Move

/-! ### Paths of orders given by keys -/

section OrderPath

theorem mem_orderPathEdges {N : ℕ} {key : ℕ → ℕ} {e : Sym2 ℕ} :
    e ∈ orderPathEdges N key ↔ ∃ x y, x ∈ Finset.Icc 1 N ∧ y ∈ Finset.Icc 1 N ∧
      key y = key x + 1 ∧ e = s(x, y) := by
  unfold orderPathEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hk⟩, rfl⟩; exact ⟨x, y, hx, hy, hk, rfl⟩
  · rintro ⟨x, y, hx, hy, hk, rfl⟩; exact ⟨x, y, ⟨⟨hx, hy⟩, hk⟩, rfl⟩

theorem mk_mem_orderPathEdges {N : ℕ} {key : ℕ → ℕ} {x y : ℕ} :
    s(x, y) ∈ orderPathEdges N key ↔ x ∈ Finset.Icc 1 N ∧ y ∈ Finset.Icc 1 N ∧
      (key y = key x + 1 ∨ key x = key y + 1) := by
  rw [mem_orderPathEdges]
  constructor
  · rintro ⟨a, b, ha, hb, hk, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, Or.inl hk⟩
    · exact ⟨hb, ha, Or.inr hk⟩
  · rintro ⟨hx, hy, hk | hk⟩
    · exact ⟨x, y, hx, hy, hk, rfl⟩
    · exact ⟨y, x, hy, hx, hk, Sym2.eq_swap⟩

theorem mem_segEdges {N : ℕ} {key : ℕ → ℕ} {c w : ℕ} {e : Sym2 ℕ} :
    e ∈ segEdges N key c w ↔ ∃ x y, x ∈ Finset.Icc 1 N ∧ y ∈ Finset.Icc 1 N ∧
      key y = key x + 1 ∧ c ≤ key x ∧ key y + 2 ≤ c + 2 * w ∧ e = s(x, y) := by
  unfold segEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨hx, hy⟩, hk, h1, h2⟩, rfl⟩; exact ⟨x, y, hx, hy, hk, h1, h2, rfl⟩
  · rintro ⟨x, y, hx, hy, hk, h1, h2, rfl⟩; exact ⟨x, y, ⟨⟨hx, hy⟩, hk, h1, h2⟩, rfl⟩

theorem segEdges_subset (N : ℕ) (key : ℕ → ℕ) (c w : ℕ) :
    segEdges N key c w ⊆ orderPathEdges N key := by
  intro e he
  obtain ⟨x, y, hx, hy, hk, -, -, rfl⟩ := mem_segEdges.1 he
  exact mem_orderPathEdges.2 ⟨x, y, hx, hy, hk, rfl⟩

/-- The path of a linear order of `[N]` (given by a bijective key) has `N - 1` edges. -/
theorem card_orderPathEdges {N : ℕ} {key : ℕ → ℕ}
    (hk : Set.BijOn key (Finset.Icc 1 N : Set ℕ) (Finset.Icc 1 N : Set ℕ)) :
    (orderPathEdges N key).card = N - 1 := by
  unfold orderPathEdges
  rw [Finset.card_image_of_injOn]
  · have hN : N - 1 = (Finset.Icc 1 (N - 1)).card := by rw [Nat.card_Icc]; omega
    rw [hN]
    apply Finset.card_bij (fun e _ => key e.1)
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he ⊢
      have h1 := hk.mapsTo (show e.1 ∈ (Finset.Icc 1 N : Set ℕ) by simp [he.1.1])
      have h2 := hk.mapsTo (show e.2 ∈ (Finset.Icc 1 N : Set ℕ) by simp [he.1.2])
      simp only [Finset.coe_Icc, Set.mem_Icc] at h1 h2
      omega
    · intro e he e' he' h
      simp only [Finset.mem_filter, Finset.mem_product] at he he'
      have h1 : e.1 = e'.1 := hk.injOn he.1.1 he'.1.1 h
      have h2 : e.2 = e'.2 := hk.injOn he.1.2 he'.1.2 (by rw [he.2, he'.2, h])
      exact Prod.ext h1 h2
    · intro c hc
      simp only [Finset.mem_Icc] at hc
      obtain ⟨x, hx, hxc⟩ := hk.surjOn (show c ∈ (Finset.Icc 1 N : Set ℕ) by
        simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
      obtain ⟨y, hy, hyc⟩ := hk.surjOn (show c + 1 ∈ (Finset.Icc 1 N : Set ℕ) by
        simp only [Finset.coe_Icc, Set.mem_Icc]; omega)
      refine ⟨(x, y), ?_, hxc⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, by rw [hxc, hyc]⟩
  · intro e he e' he' h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at he he'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := he.2; have := he'.2
      rw [h1, h2] at he
      omega

end OrderPath

/-- A finite set of natural numbers with at least `p` elements contains the values of a strictly
increasing function on `[1, p]`. -/
theorem exists_strictMonoOn_of_card {G : Finset ℕ} {p : ℕ} (hG : p ≤ G.card) :
    ∃ js : ℕ → ℕ, StrictMonoOn js (Set.Icc 1 p) ∧ ∀ e ∈ Finset.Icc 1 p, js e ∈ G := by
  obtain ⟨G', hG', hc⟩ := Finset.exists_subset_card_eq hG
  let F := G'.orderEmbOfFin hc
  refine ⟨fun e => if he : e - 1 < p then F ⟨e - 1, he⟩ else 0, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_Icc] at ha hb
    have ha' : a - 1 < p := by omega
    have hb' : b - 1 < p := by omega
    simp only [ha', hb', dite_true]
    apply F.strictMono
    show a - 1 < b - 1
    omega
  · intro e he
    simp only [Finset.mem_Icc] at he
    have he' : e - 1 < p := by omega
    simp only [he', dite_true]
    exact hG' (Finset.orderEmbOfFin_mem G' hc _)

/-! ### Bijections given by functions, tokens of `lem:s3-window` -/

/-- The bijection between finite sets of natural numbers given by a function that maps the first
bijectively onto the second. -/
noncomputable def equivOfBijOn (A B : Finset ℕ) (f : ℕ → ℕ) (h : Set.BijOn f (A : Set ℕ) (B : Set ℕ)) :
    ↥A ≃ ↥B :=
  Equiv.ofBijective (fun x => ⟨f x, h.mapsTo x.2⟩)
    ⟨fun x y hxy => Subtype.ext (h.injOn x.2 y.2 (congrArg Subtype.val hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := h.surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

theorem equivOfBijOn_apply (A B : Finset ℕ) (f : ℕ → ℕ) (h : Set.BijOn f (A : Set ℕ) (B : Set ℕ))
    (x : ↥A) : ((equivOfBijOn A B f h x : ↥B) : ℕ) = f x := rfl

theorem mem_winTok {lam ι o : ℕ → ℕ} {r k x : ℕ} :
    x ∈ winTok lam ι o r k ↔ (∃ e ∈ Finset.Icc 1 r, e + k ≤ r ∧ x = lam (ι e)) ∨
      (∃ e ∈ Finset.Icc 1 r, r < e + k ∧ x = lam (o e)) := by
  unfold winTok
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (⟨e, ⟨he, hk⟩, rfl⟩ | ⟨e, ⟨he, hk⟩, rfl⟩)
    · exact Or.inl ⟨e, he, hk, rfl⟩
    · exact Or.inr ⟨e, he, hk, rfl⟩
  · rintro (⟨e, he, hk, rfl⟩ | ⟨e, he, hk, rfl⟩)
    · exact Or.inl ⟨e, ⟨he, hk⟩, rfl⟩
    · exact Or.inr ⟨e, ⟨he, hk⟩, rfl⟩

/-- `IsRealized` depends only on the values of the bijection. -/
theorem isRealized_congr {V : Type} [DecidableEq V] [Inhabited V] (s : S3Refs V) {g h : ℕ}
    {X Y X' Y' : Finset ℕ} (hX : X = X') (hY : Y = Y') (φ : ↥X ≃ ↥Y) (φ' : ↥X' ≃ ↥Y')
    (hval : ∀ x : ↥X, ((φ' ⟨x, hX ▸ x.2⟩ : ↥Y') : ℕ) = φ x) (h' : s.IsRealized g h φ') :
    s.IsRealized g h φ := by
  subst hX hY
  have : φ' = φ := Equiv.ext fun x => Subtype.ext (hval x)
  rwa [this] at h'

/-! ### The linkages `𝓛_i` of the setting -/

section SettingLinkages

variable {V : Type} [DecidableEq V] {s : S3Refs V}

/-- In the setting, `𝓛_i` has a path from `a^i_c` to `b^i_c` for every index `c < N`. -/
theorem set_pair (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) {c : ℕ} (hc : c < s.N) :
    ∃ Q ∈ s.L i, StartsAt Q ((s.ordA i)[c]'(by rw [set_lengthA hs hi]; exact hc)) ∧
      EndsAt Q ((s.ordB i)[c]'(by rw [set_lengthB hs hi]; exact hc)) := by
  have hz := (set_cluster hs hi).2.2.2.2.2
  have hmem : ((s.ordA i)[c]'(by rw [set_lengthA hs hi]; exact hc),
      (s.ordB i)[c]'(by rw [set_lengthB hs hi]; exact hc)) ∈ ((s.ordA i).zip (s.ordB i)).toFinset := by
    rw [List.mem_toFinset, List.mem_iff_getElem]
    refine ⟨c, by simp [set_lengthA hs hi, set_lengthB hs hi, hc], by simp⟩
  exact hz _ hmem

/-- In the setting, every path of `𝓛_i` is the path of an identity pair `(a^i_c, b^i_c)`. -/
theorem set_L_eq_pair (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) {Q : List V}
    (hQ : Q ∈ s.L i) : ∃ c, ∃ hc : c < s.N,
      StartsAt Q ((s.ordA i)[c]'(by rw [set_lengthA hs hi]; exact hc)) ∧
      EndsAt Q ((s.ordB i)[c]'(by rw [set_lengthB hs hi]; exact hc)) := by
  classical
  have hlink := (set_cluster hs hi).2.2.2.1
  have hcard := (set_cluster hs hi).2.2.2.2.1
  have hnd := (set_cluster hs hi).1.1
  let f : (c : ℕ) → c ∈ Finset.range s.N → List V := fun c hc =>
    Classical.choose (set_pair hs hi (Finset.mem_range.1 hc))
  have hf : ∀ c (hc : c ∈ Finset.range s.N), f c hc ∈ s.L i ∧
      StartsAt (f c hc) ((s.ordA i)[c]'(by rw [set_lengthA hs hi]; exact Finset.mem_range.1 hc)) ∧
      EndsAt (f c hc) ((s.ordB i)[c]'(by rw [set_lengthB hs hi]; exact Finset.mem_range.1 hc)) :=
    fun c hc => Classical.choose_spec (set_pair hs hi (Finset.mem_range.1 hc))
  obtain ⟨c, hc, hQc⟩ := Finset.surj_on_of_inj_on_of_card_le f (fun c hc => (hf c hc).1)
    (fun c c' hc hc' h => by
      have h1 := (hf c hc).2.1
      have h2 := (hf c' hc').2.1
      rw [h] at h1
      have := Option.some.inj (h1.symm.trans h2)
      exact (List.Nodup.getElem_inj_iff hnd).1 this)
    (by rw [hcard, Finset.card_range]) Q hQ
  refine ⟨c, Finset.mem_range.1 hc, ?_, ?_⟩
  · rw [hQc]; exact (hf c hc).2.1
  · rw [hQc]; exact (hf c hc).2.2

/-- In the setting, `𝓛_i` is an `A(S_i)`-`B(S_i)`-linkage (of order `N`). -/
theorem set_L_xy (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) :
    IsXYLinkage (s.P.S i) (s.P.A i) (s.P.B i) (s.L i) := by
  refine ⟨(set_cluster hs hi).2.2.2.1, fun Q hQ => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := set_L_eq_pair hs hi hQ
  have hA := (set_cluster hs hi).1.2
  have hB := (set_cluster hs hi).2.1.2
  refine ⟨⟨_, ?_, h1⟩, ⟨_, ?_, h2⟩⟩
  · rw [← hA, List.mem_toFinset]; exact List.getElem_mem _
  · rw [← hB, List.mem_toFinset]; exact List.getElem_mem _

/-- Every vertex of `A(S_i)` is the start of a path of `𝓛_i`. -/
theorem set_starts (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) {v : V}
    (hv : v ∈ s.P.A i) : ∃ Q ∈ s.L i, StartsAt Q v := by
  have hA := (set_cluster hs hi).1.2
  rw [← hA, List.mem_toFinset, List.mem_iff_getElem] at hv
  obtain ⟨c, hc, rfl⟩ := hv
  rw [set_lengthA hs hi] at hc
  obtain ⟨Q, hQ, h1, -⟩ := set_pair hs hi hc
  exact ⟨Q, hQ, h1⟩

/-- Every vertex of `B(S_i)` is the end of a path of `𝓛_i`. -/
theorem set_ends (hs : s.IsSetting) {i : ℕ} (hi : i ∈ Finset.Icc 1 s.m) {v : V}
    (hv : v ∈ s.P.B i) : ∃ Q ∈ s.L i, EndsAt Q v := by
  have hB := (set_cluster hs hi).2.1.2
  rw [← hB, List.mem_toFinset, List.mem_iff_getElem] at hv
  obtain ⟨c, hc, rfl⟩ := hv
  rw [set_lengthB hs hi] at hc
  obtain ⟨Q, hQ, -, h2⟩ := set_pair hs hi hc
  exact ⟨Q, hQ, h2⟩

/-- The setting of `def:s3-oneshift-refs` is a setting of `def:s3-temporal`. -/
theorem set_temporal (hs : s.IsSetting) : TemporalSetting s.D s.P s.N s.m s.L :=
  ⟨set_m_pos hs, set_wlpath hs, fun _ hi => ⟨set_L_xy hs hi, (set_cluster hs hi).2.2.2.2.1⟩⟩

end SettingLinkages

theorem headD_of_startsAt {V : Type} {Q : List V} {v d : V} (h : StartsAt Q v) : Q.headD d = v := by
  cases Q with
  | nil => simp [StartsAt] at h
  | cons a Q => simpa [StartsAt] using h

theorem getLastD_of_endsAt {V : Type} {Q : List V} {v d : V} (h : EndsAt Q v) :
    Q.getLastD d = v := by
  rw [List.getLastD_eq_getLast?]; rw [show Q.getLast? = some v from h]; rfl

theorem startsAt_headD {V : Type} {Q : List V} (d : V) (h : Q ≠ []) : StartsAt Q (Q.headD d) := by
  cases Q with
  | nil => exact absurd rfl h
  | cons a Q => rfl

theorem endsAt_getLastD {V : Type} {Q : List V} (d : V) (h : Q ≠ []) : EndsAt Q (Q.getLastD d) := by
  unfold EndsAt
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  rfl

/-- The subpath of a list without repetitions between the ends of one of its contiguous parts is that
part. -/
theorem subpath_of_infix {V : Type} [DecidableEq V] {R Y : List V} {a b : V} (hR : R.Nodup)
    (hY : Y <:+: R) (ha : StartsAt Y a) (hb : EndsAt Y b) : subpath R a b = Y := by
  obtain ⟨A, B, rfl⟩ := hY
  have hne : Y ≠ [] := Paper.Lib.StartsAt.ne_nil ha
  have hnd := hR
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨-, hYnd, hAY⟩, -, -⟩ := hnd
  have haY : a ∈ Y := Paper.Lib.StartsAt.mem ha
  have hbY : b ∈ Y := Paper.Lib.EndsAt.mem hb
  have haA : a ∉ A := fun h => hAY a h a haY rfl
  have hbA : b ∉ A := fun h => hAY b h b hbY rfl
  have hia : (A ++ Y ++ B).idxOf a = A.length := by
    rw [List.append_assoc, List.idxOf_append_of_notMem haA, List.idxOf_append_of_mem haY]
    obtain ⟨c, Y', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp [StartsAt] at ha
    simp [ha]
  have hib : (A ++ Y ++ B).idxOf b = A.length + (Y.length - 1) := by
    rw [List.append_assoc, List.idxOf_append_of_notMem hbA, List.idxOf_append_of_mem hbY]
    have h1 := Paper.Lib.EndsAt.getLast_eq hb
    rw [List.getLast_eq_getElem] at h1
    rw [← h1, List.Nodup.idxOf_getElem hYnd]
  unfold subpath
  rw [hia, hib, List.append_assoc, List.drop_left' rfl]
  have : A.length + (Y.length - 1) + 1 - A.length = Y.length := by
    have : 0 < Y.length := List.length_pos_of_ne_nil hne
    omega
  rw [this, List.take_left' rfl]

/-- In the setting, `st(𝓛_μ) = A(S_μ)` and `en(𝓛_μ) = B(S_μ)`. -/
theorem set_Lse {V : Type} [DecidableEq V] {s : S3Refs V} (hs : s.IsSetting) :
    ∀ μ, 1 ≤ μ → μ ≤ s.m → starts (s.L μ) = s.P.A μ ∧ ends (s.L μ) = s.P.B μ := by
  intro μ h1 h2
  have hμ : μ ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨h1, h2⟩
  have hxy := set_L_xy hs hμ
  refine ⟨Finset.Subset.antisymm (Paper.Lib.IsXYLinkage.starts_subset hxy) (fun v hv => ?_),
    Finset.Subset.antisymm (Paper.Lib.IsXYLinkage.ends_subset hxy) (fun v hv => ?_)⟩
  · obtain ⟨Q, hQ, hQv⟩ := set_starts hs hμ hv
    exact Paper.Lib.mem_starts_of_startsAt hQ hQv
  · obtain ⟨Q, hQ, hQv⟩ := set_ends hs hμ hv
    exact Paper.Lib.mem_ends_of_endsAt hQ hQv

/-- The pieces of a reference of the setting (from the definition of the references by
concatenation): given the ends of the joining linkages and that the segments of the references in the
clusters are paths of the linkages `𝓛_μ`, the reference `R^x` is the alternating concatenation of its
pieces, the pieces are contiguous parts of `R^x`, and the segment of `R^x` in `S_μ` is its piece
`2μ - 1`. Uses the claim `sec_prelim_digraphs.concat_wd` (the first and last vertices of the partial
concatenations; Lib `Paper.Lib.Stage3a1.temporal_refs_pieces`, `refPiece_facts`). -/
theorem set_pieces (hC : Paper.Statements.sec_prelim_digraphs.concat_wd) {V : Type} [DecidableEq V]
    [Inhabited V] {s : S3Refs V} (hs : s.IsSetting)
    (hPse : ∀ g, 1 ≤ g → g < s.m → starts (s.P.P g) = s.P.B g ∧ ends (s.P.P g) = s.P.A (g + 1))
    (hsegL : ∀ R ∈ references s.P s.L 1 s.m, ∀ μ ∈ Finset.Icc 1 s.m, refSegment R (s.P.S μ) ∈ s.L μ)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 s.N) :
    ∃ piece : ℕ → List V, IsAltPieces s.L s.P.P s.m piece ∧
      s.ref x = concatRange piece 1 (2 * s.m - 1) ∧
      (∀ k, 1 ≤ k → k ≤ 2 * s.m - 1 → piece k <:+: s.ref x) ∧
      (∀ k, piece k ≠ []) ∧
      ∀ μ, 1 ≤ μ → μ ≤ s.m → s.seg x μ = piece (2 * μ - 1) := by
  have hLse : ∀ μ, 1 ≤ μ → μ ≤ s.m → starts (s.L μ) = s.P.A μ ∧ ends (s.L μ) = s.P.B μ := by
    intro μ h1 h2
    have hμ : μ ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨h1, h2⟩
    have hxy := set_L_xy hs hμ
    refine ⟨Finset.Subset.antisymm (Paper.Lib.IsXYLinkage.starts_subset hxy) (fun v hv => ?_),
      Finset.Subset.antisymm (Paper.Lib.IsXYLinkage.ends_subset hxy) (fun v hv => ?_)⟩
    · obtain ⟨Q, hQ, hQv⟩ := set_starts hs hμ hv
      exact Paper.Lib.mem_starts_of_startsAt hQ hQv
    · obtain ⟨Q, hQ, hQv⟩ := set_ends hs hμ hv
      exact Paper.Lib.mem_ends_of_endsAt hQ hQv
  have hR : s.ref x ∈ references s.P s.L 1 s.m := (set_bij hs).mapsTo hx
  obtain ⟨Q, hQ, hQne, halt, hReq⟩ :=
    Paper.Lib.Stage3a1.temporal_refs_pieces hC (set_temporal hs) hLse hPse hR
  have hm := set_m_pos hs
  have hfacts := Paper.Lib.Stage3a1.refPiece_facts hC (p := s.P) (L := s.L) hQne hm
  refine ⟨Paper.Lib.Stage3a1.refPiece s.P s.L Q, halt, hReq, fun k h1 h2 => hReq ▸ hfacts.1 k h1 h2,
    Paper.Lib.Stage3a1.refPiece_ne_nil hQne, fun μ h1 h2 => ?_⟩
  have hμ : μ ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨h1, h2⟩
  have hlink := (set_cluster hs hμ).2.2.2.1
  have hp := halt.1 μ h1 h2
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (Paper.Lib.Stage3a1.refPiece_ne_nil hQne (2 * μ - 1))
  have hvR : v ∈ s.ref x := (hReq ▸ hfacts.1 (2 * μ - 1) (by omega) (by omega)).subset hv
  have hvS : v ∈ (s.P.S μ).verts := (hlink.1 _ hp).1.2.1 v hv
  exact Paper.Lib.IsLinkage.eq_of_mem hlink (hsegL _ hR μ hμ) hp
    (Paper.Lib.Stage3a1.mem_refSegment.2 ⟨hvR, hvS⟩) hv

/-! ### An explicit setting in which the inverse of a realized bijection is not realized -/

section InverseExample

/-- `IsLinkage` with a bounded (decidable) formulation of pairwise disjointness. -/
theorem isLinkage_iff' {V : Type} [DecidableEq V] {D : Digraph V} {R : Finset (List V)} :
    IsLinkage D R ↔ (∀ Q ∈ R, IsPath D Q) ∧
      ∀ Q ∈ R, ∀ Q' ∈ R, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset :=
  Iff.rfl

/-- The digraph of the example (lines 8925, remark): `a_c = c` and `b_c = 10 + c` for `c ∈ [3]`, the
arcs `a_c b_d` for `c ≤ d`, and a vertex `z = 20` with the arcs `a_2 z`, `a_3 z`, `z b_1`, `z b_2`. -/
def invD : Digraph ℕ :=
  ⟨{1, 2, 3, 11, 12, 13, 20},
   {(1, 11), (1, 12), (1, 13), (2, 12), (2, 13), (3, 13), (2, 20), (3, 20), (20, 11), (20, 12)},
   by decide, by decide⟩

/-- The example: one cluster `S_1 = invD` with `A(S_1) = {1,2,3}`, `B(S_1) = {11,12,13}`, the natural
orders, `𝓛_1` the arcs `a_c b_c`, and the labelling `R^x = a_x b_x`. -/
def invS : S3Refs ℕ where
  D := invD
  P := ⟨fun _ => invD, fun _ => {1, 2, 3}, fun _ => {11, 12, 13}, fun _ => ∅⟩
  N := 3
  m := 1
  ordA := fun _ => [1, 2, 3]
  ordB := fun _ => [11, 12, 13]
  L := fun _ => {[1, 11], [2, 12], [3, 13]}
  ref := fun x => [x, x + 10]

/-- The partner of `x ∈ X` in the linkages used for well-linkedness. -/
def invPartner (X Y : Finset ℕ) (x : ℕ) : ℕ :=
  ([13, 12, 11].filter (fun y => y ∈ Y)).getD (([1, 2, 3].filter (fun x' => x' ∈ X)).idxOf x) 0

/-- The linkages used for well-linkedness: `x` is joined to its partner by an arc, or through `z`. -/
def invLink (X Y : Finset ℕ) : Finset (List ℕ) :=
  X.image (fun x => if x + 10 ≤ invPartner X Y x then [x, invPartner X Y x]
    else [x, 20, invPartner X Y x])

theorem invLink_ok : ∀ X ∈ ({1, 2, 3} : Finset ℕ).powerset, ∀ Y ∈ ({11, 12, 13} : Finset ℕ).powerset,
    X.card = Y.card → (invLink X Y).card = X.card ∧
    (∀ Q ∈ invLink X Y, (Q ≠ [] ∧ (∀ v ∈ Q, v ∈ invD.verts) ∧
      Q.IsChain (fun u v => (u, v) ∈ invD.arcs)) ∧ Q.Nodup ∧
      (∃ x ∈ X, Q.head? = some x) ∧ ∃ y ∈ Y, Q.getLast? = some y) ∧
    ∀ Q ∈ invLink X Y, ∀ Q' ∈ invLink X Y, Q ≠ Q' → Disjoint Q.toFinset Q'.toFinset := by
  decide

theorem invD_wellLinked : WellLinkedTo invD {1, 2, 3} {11, 12, 13} := by
  intro X hX Y hY hXY
  obtain ⟨h1, h2, h3⟩ := invLink_ok X (Finset.mem_powerset.2 hX) Y (Finset.mem_powerset.2 hY) hXY
  exact ⟨invLink X Y, ⟨⟨fun Q hQ => ⟨(h2 Q hQ).1, (h2 Q hQ).2.1⟩, h3⟩,
    fun Q hQ => (h2 Q hQ).2.2⟩, h1⟩

theorem invD_oneShift : HasOneShiftRouting invD [1, 2, 3] [11, 12, 13] := by
  refine ⟨by unfold IsOrderedPair; decide, rfl, fun M hM _ hid _ => ?_⟩
  have harc : ∀ x ∈ [1, 2, 3], ∀ y ∈ [11, 12, 13],
      [1, 2, 3].idxOf x ≤ [11, 12, 13].idxOf y → IsPath invD [x, y] := by
    unfold IsPath IsWalk; decide
  refine ⟨fun e => [e.1, e.2], fun e he => ⟨?_, rfl, rfl⟩, fun e he e' he' hne => ?_⟩
  · obtain ⟨h1, h2⟩ := hM.1 e he
    apply harc _ h1 _ h2
    rcases hid e he with h | h
    · exact le_of_eq h
    · exact le_of_lt h
  · obtain ⟨h1, h2⟩ := hM.1 e he
    obtain ⟨h1', h2'⟩ := hM.1 e' he'
    have n1 : e.1 ≠ e'.1 := fun h => hne (hM.2.1 e he e' he' h)
    have n2 : e.2 ≠ e'.2 := fun h => hne (hM.2.2 e he e' he' h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h1' h2'
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton,
      insert_empty_eq] at hv hv'
    omega

theorem invS_isSetting : invS.IsSetting := by
  have hm : invS.m = 1 := rfl
  refine ⟨by decide, ⟨by decide, le_rfl, fun i _ _ => Paper.Lib.isSubgraph_refl _,
    fun i j h1 h2 h3 h4 h5 => absurd (by rw [hm] at h2 h4; omega : i = j) h5,
    fun i _ _ => ⟨show ({1, 2, 3} : Finset ℕ) ⊆ invD.verts by decide,
      show ({11, 12, 13} : Finset ℕ) ⊆ invD.verts by decide,
      show Disjoint ({1, 2, 3} : Finset ℕ) {11, 12, 13} by decide,
      show ({1, 2, 3} : Finset ℕ).card = 3 by decide,
      show ({11, 12, 13} : Finset ℕ).card = 3 by decide, invD_wellLinked⟩,
    fun i j h1 h2 => absurd h2 (by rw [hm]; omega), fun i h1 h2 => absurd h2 (by rw [hm]; omega)⟩,
    fun i _ => ⟨show IsOrderOf [1, 2, 3] {1, 2, 3} by unfold IsOrderOf; decide,
      show IsOrderOf [11, 12, 13] {11, 12, 13} by unfold IsOrderOf; decide, invD_oneShift, ?_,
      show ({[1, 11], [2, 12], [3, 13]} : Finset (List ℕ)).card = 3 by decide,
      show ∀ e ∈ ([1, 2, 3].zip [11, 12, 13]).toFinset,
        ∃ Q ∈ ({[1, 11], [2, 12], [3, 13]} : Finset (List ℕ)), StartsAt Q e.1 ∧ EndsAt Q e.2 by
        unfold StartsAt EndsAt; decide⟩, ?_⟩
  · show IsLinkage invD {[1, 11], [2, 12], [3, 13]}
    rw [isLinkage_iff']
    unfold IsPath IsWalk
    decide
  · have href : references invS.P invS.L 1 invS.m = {[1, 11], [2, 12], [3, 13]} := by
      show ((({[1, 11], [2, 12], [3, 13]} : Finset (List ℕ))).image
        (fun Q => refUpTo invS.P invS.L 1 Q (1 - 1))) = _
      simp only [Nat.sub_self, refUpTo, Finset.image_id']
    rw [href]
    refine ⟨fun x hx => ?_, fun x hx y hy h => ?_, fun Q hQ => ?_⟩
    · simp only [Finset.coe_Icc, Set.mem_Icc] at hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      show [x, x + 10] = [1, 11] ∨ [x, x + 10] = [2, 12] ∨ [x, x + 10] = [3, 13]
      have : x = 1 ∨ x = 2 ∨ x = 3 := by
        have : x ≤ 3 := hx.2
        omega
      rcases this with rfl | rfl | rfl <;> simp
    · have := congrArg List.head? h
      simpa [invS] using this
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hQ
      rcases hQ with rfl | rfl | rfl
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨3, by decide, rfl⟩

theorem invS_a (x : ℕ) (hx : x ∈ Finset.Icc 1 3) : invS.a 1 x = x := by
  simp only [Finset.mem_Icc] at hx
  show ([x, x + 10].filter (fun v => decide (v ∈ invD.verts))).headD default = x
  have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem invS_b (x : ℕ) (hx : x ∈ Finset.Icc 1 3) : invS.b 1 x = x + 10 := by
  simp only [Finset.mem_Icc] at hx
  show ([x, x + 10].filter (fun v => decide (v ∈ invD.verts))).getLastD default = x + 10
  have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl <;> decide

/-- Every walk of a subgraph of `invD` from `2` to `11`, or from `3` to `12`, passes through `z = 20`. -/
theorem invD_through_z {G : Digraph ℕ} (hG : G.arcs ⊆ invD.arcs) {Q : List ℕ} (hQ : IsWalk G Q)
    {u v : ℕ} (hu : StartsAt Q u) (hv : EndsAt Q v) (huv : (u = 2 ∧ v = 11) ∨ (u = 3 ∧ v = 12)) :
    20 ∈ Q := by
  obtain ⟨-, -, hch⟩ := hQ
  match Q, hu, hv, hch with
  | [a], hu, hv, _ =>
    simp [StartsAt, EndsAt] at hu hv
    omega
  | a :: w :: R, hu, hv, hch =>
    simp only [StartsAt, List.head?_cons, Option.some.injEq] at hu
    subst hu
    have h1 : (a, w) ∈ invD.arcs := hG (List.isChain_cons_cons.1 hch).1
    simp only [invD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
    by_cases hw : w = 20
    · subst hw; simp
    · exfalso
      cases R with
      | nil =>
        simp only [EndsAt, List.getLast?_cons_cons, List.getLast?_singleton,
          Option.some.injEq] at hv
        omega
      | cons w' R =>
        have h2 : (w, w') ∈ invD.arcs := hG (List.isChain_cons_cons.1
          (List.isChain_cons_cons.1 hch).2).1
        simp only [invD, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2
        omega

end InverseExample

end Paper.Lib.Stage3b1
