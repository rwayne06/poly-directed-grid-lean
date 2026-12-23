import Paper.Statements.Stage3b
import Paper.Statements.Stage3a
import Paper.Statements.PrelimWL
import Paper.Statements.PrelimDigraphs
import Paper.Lib.Stage3b1
import Paper.Lib.Stage3a1
import Mathlib.Tactic.Linarith

/-!
# Proofs of the claims of `sec:s3-pairing` (Section 13) about the reference paths and the fibers
(`def:s3-oneshift-refs`, the text after it, `lem:s3-join-pairings`)

Each theorem `Paper.Proofs.X` proves `Paper.Statements.X` from the claims that the paper's proof of `X`
uses (its hypotheses).
-/

namespace Paper.Proofs

open Paper.Defs Paper.Lib.Stage3b1

theorem def_s3_oneshift_refs.identity_exists
    (hid : Paper.Statements.def_s3_ordered.identity_required) :
    Paper.Statements.def_s3_oneshift_refs.identity_exists := by
  intro V _ F a b hosr
  obtain ⟨P, hP, hPdis⟩ := hid V F a b hosr
  have hnd : a.Nodup := hosr.1.1
  have hlen : a.length = b.length := hosr.2.1
  set M := (a.zip b).toFinset with hM
  have hPinj : Set.InjOn P M := by
    intro e he e' he' h
    by_contra hne
    have hd := hPdis e he e' he' hne
    rw [h] at hd
    have hne' : P e' ≠ [] := (hP e' he').1.1.1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne'
    exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 hx) (List.mem_toFinset.2 hx)
  refine ⟨M.image P, ⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, ?_, fun e he => ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hQ
    exact (hP e he).1
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 hQ'
    exact hPdis e he e' he' (fun h => hne (h ▸ rfl))
  · rw [Finset.card_image_of_injOn hPinj, hM, List.toFinset_card_of_nodup, List.length_zip, hlen,
      min_self]
    apply List.Nodup.of_map Prod.fst
    rw [List.map_fst_zip (le_of_eq hlen)]
    exact hnd
  · exact ⟨P e, Finset.mem_image_of_mem _ he, (hP e he).2.1, (hP e he).2.2⟩

theorem sec_s3_pairing.refs_disjoint (hrl : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.sec_s3_pairing.refs_disjoint := by
  intro V _ _ s hs
  obtain ⟨hlink, -⟩ := hrl V s.D s.P s.N s.m s.L (set_temporal hs)
  have hb := set_bij hs
  refine ⟨fun x hx => hlink.1.1 _ (Finset.mem_coe.1 (hb.mapsTo hx)), fun x hx y hy hxy => ?_⟩
  exact hlink.1.2 (hb.mapsTo hx) (hb.mapsTo hy) (fun h => hxy (hb.injOn hx hy h))

theorem sec_s3_pairing.refs_bijective (hseg : Paper.Statements.def_s3_temporal.segment)
    (hrl : Paper.Statements.def_s3_temporal.refs_linkage) :
    Paper.Statements.sec_s3_pairing.refs_bijective := by
  intro V _ _ s hs i hi
  have hT := set_temporal hs
  obtain ⟨hlink, -⟩ := hrl V s.D s.P s.N s.m s.L hT
  have hsg := hseg V s.D s.P s.N s.m s.L hT i hi
  have hb := set_bij hs
  have himg : (Finset.Icc 1 s.N).image s.ref = references s.P s.L 1 s.m := by
    apply Finset.coe_injective
    rw [Finset.coe_image]; exact hb.image_eq
  have hL : (Finset.Icc 1 s.N).image (fun x => s.seg x i) = s.L i := by
    rw [← hsg.2, ← himg, Finset.image_image]; rfl
  have hxy := set_L_xy hs hi
  have hsegL : ∀ x ∈ Finset.Icc 1 s.N, s.seg x i ∈ s.L i := fun x hx =>
    hL ▸ Finset.mem_image_of_mem _ hx
  -- distinct labels have distinct segments
  have hinj : ∀ x ∈ Finset.Icc 1 s.N, ∀ y ∈ Finset.Icc 1 s.N, ∀ v, v ∈ s.seg x i → v ∈ s.seg y i →
      x = y := by
    intro x hx y hy v hvx hvy
    have h1 : v ∈ s.ref x := (Paper.Lib.Stage3a1.mem_refSegment.1 hvx).1
    have h2 : v ∈ s.ref y := (Paper.Lib.Stage3a1.mem_refSegment.1 hvy).1
    exact hb.injOn hx hy (Paper.Lib.IsLinkage.eq_of_mem hlink.1 (hb.mapsTo hx) (hb.mapsTo hy) h1 h2)
  refine ⟨hL, ⟨fun x hx => ?_, fun x hx y hy hxy' => ?_, fun v hv => ?_⟩,
    ⟨fun x hx => ?_, fun x hx y hy hxy' => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨⟨v, hv, hst⟩, -⟩ := hxy.2 _ (hsegL x hx)
    show (s.seg x i).headD default ∈ s.P.A i
    rw [headD_of_startsAt hst]; exact hv
  · obtain ⟨⟨v, hv, hst⟩, -⟩ := hxy.2 _ (hsegL x hx)
    obtain ⟨⟨v', hv', hst'⟩, -⟩ := hxy.2 _ (hsegL y hy)
    have e1 : s.a i x = v := headD_of_startsAt hst
    have e2 : s.a i y = v' := headD_of_startsAt hst'
    have : v = v' := e1.symm.trans (hxy'.trans e2)
    subst this
    exact hinj x hx y hy v (Paper.Lib.StartsAt.mem hst) (Paper.Lib.StartsAt.mem hst')
  · obtain ⟨Q, hQ, hQv⟩ := set_starts hs hi hv
    rw [← hL] at hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨x, hx, headD_of_startsAt hQv⟩
  · obtain ⟨-, ⟨v, hv, hen⟩⟩ := hxy.2 _ (hsegL x hx)
    show (s.seg x i).getLastD default ∈ s.P.B i
    rw [getLastD_of_endsAt hen]; exact hv
  · obtain ⟨-, ⟨v, hv, hen⟩⟩ := hxy.2 _ (hsegL x hx)
    obtain ⟨-, ⟨v', hv', hen'⟩⟩ := hxy.2 _ (hsegL y hy)
    have e1 : s.b i x = v := getLastD_of_endsAt hen
    have e2 : s.b i y = v' := getLastD_of_endsAt hen'
    have : v = v' := e1.symm.trans (hxy'.trans e2)
    subst this
    exact hinj x hx y hy v (Paper.Lib.EndsAt.mem hen) (Paper.Lib.EndsAt.mem hen')
  · obtain ⟨Q, hQ, hQv⟩ := set_ends hs hi hv
    rw [← hL] at hQ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨x, hx, getLastD_of_endsAt hQv⟩

/-- Line 8850 (`pos_i(λ)`): the formula for the position. Hypotheses: `sec_s3_pairing.refs_bijective`;
tacit use: `sec_prelim_digraphs.linkage_distinct_ends` (the path of `𝓛_i` of the identity pair at the
position of `a_i(λ)` and the segment `R^λ_i` start at the same vertex, so they are the same path). -/
theorem sec_s3_pairing.pos_formula (hrb : Paper.Statements.sec_s3_pairing.refs_bijective)
    (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.sec_s3_pairing.pos_formula := by
  intro V _ _ s hs i hi x hx
  obtain ⟨hL, hA, -⟩ := hrb V s hs i hi
  obtain ⟨hnd, hfin⟩ := (set_cluster hs hi).1
  have hA' : Set.BijOn (s.a i) (Finset.Icc 1 s.N : Set ℕ) ((s.ordA i).toFinset : Set V) := by
    rw [hfin]; exact hA
  have hpos : s.pos i x = (s.ordA i).idxOf (s.a i x) + 1 := by
    unfold S3Refs.pos S3Refs.lt
    rw [card_filter_precedes hnd hA' hx]
  have hmem : s.a i x ∈ s.ordA i := List.mem_toFinset.1 (hA'.mapsTo hx)
  have hlt := List.idxOf_lt_length_iff.2 hmem
  rw [hpos, Nat.add_sub_cancel]
  refine ⟨by rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt], ?_⟩
  -- the segment of `R^x` in `S_i` is the path of `𝓛_i` of the identity pair at this index
  have hc : (s.ordA i).idxOf (s.a i x) < s.N := by rwa [set_lengthA hs hi] at hlt
  obtain ⟨Q, hQ, hQs, hQe⟩ := set_pair hs hi hc
  have hsegL : s.seg x i ∈ s.L i := hL ▸ Finset.mem_image_of_mem _ hx
  have hne : s.seg x i ≠ [] := Paper.Lib.IsLinkage.ne_nil (set_cluster hs hi).2.2.2.1 hsegL
  have hst : StartsAt (s.seg x i) (s.a i x) := startsAt_headD default hne
  have : Q = s.seg x i := Paper.Lib.IsLinkage.eq_of_startsAt hld (set_cluster hs hi).2.2.2.1 hQ hsegL
    (by rw [List.getElem_idxOf hlt] at hQs; exact hQs) hst
  rw [this] at hQe
  rw [List.getElem?_eq_getElem (by rw [set_lengthB hs hi]; exact hc)]
  show some _ = some ((s.seg x i).getLastD default)
  rw [getLastD_of_endsAt hQe]

/-- Line 8893: "by `lem:consecutive`, the part `D_{g,h}` contains a linkage of order `r` from
`a_g(X)` to `b_h(Y)`, and this linkage realizes a bijection `X → Y`." Hypotheses: `lem_consecutive` (cited);
`sec_s3_pairing.refs_bijective` (`a_g`, `b_h` are injective, so `|a_g(X)| = |b_h(Y)| = r`); tacit uses:
`obs_full_linkage` (a linkage of order `r` between sets of size `r` has `st(𝓡) = a_g(X)`,
`en(𝓡) = b_h(Y)`, so it pairs `X` with `Y` bijectively) and `sec_prelim_digraphs.linkage_distinct_ends`
(distinct paths of `𝓡` have distinct starts and ends, for the injectivity of this pairing). -/
theorem item_s3_join_size.step_linkage (hcons : Paper.Statements.lem_consecutive)
    (hrb : Paper.Statements.sec_s3_pairing.refs_bijective)
    (hfull : Paper.Statements.obs_full_linkage)
    (hld : Paper.Statements.sec_prelim_digraphs.linkage_distinct_ends) :
    Paper.Statements.item_s3_join_size.step_linkage := by
  intro V _ _ s hs X Y hX hY hXY g h hgh
  classical
  have hg : g ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1, hgh.2.1.trans hgh.2.2⟩
  have hh : h ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hgh.1.trans hgh.2.1, hgh.2.2⟩
  have hag := (hrb V s hs g hg).2.1
  have hbh := (hrb V s hs h hh).2.2
  have hwl := hcons V s.D s.P s.N 1 s.m (set_wlpath hs) g h hgh.1 hgh.2.1 hgh.2.2
  have hXc : (X.image (s.a g)).card = X.card :=
    Finset.card_image_of_injOn (hag.injOn.mono (by exact_mod_cast hX))
  have hYc : (Y.image (s.b h)).card = Y.card :=
    Finset.card_image_of_injOn (hbh.injOn.mono (by exact_mod_cast hY))
  obtain ⟨R, hR, hRc⟩ := hwl (X.image (s.a g))
    (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact hag.mapsTo (hX hx))
    (Y.image (s.b h))
    (fun v hv => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      exact hbh.mapsTo (hY hy))
    (by rw [hXc, hYc, hXY])
  obtain ⟨hst, hen⟩ := hfull V _ _ _ _ R rfl (by rw [hYc, ← hXY, hXc]) hR hRc
  have hex : ∀ x ∈ X, ∃ y ∈ Y, ∃ Q ∈ R, StartsAt Q (s.a g x) ∧ EndsAt Q (s.b h y) := by
    intro x hx
    have : s.a g x ∈ starts R := by rw [hst]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨Q, hQ, hQs⟩ := Paper.Lib.mem_starts.1 this
    obtain ⟨-, ⟨v, hv, hQe⟩⟩ := hR.2 Q hQ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨y, hy, Q, hQ, hQs, hQe⟩
  choose! f hfY Q hQR hQs hQe using hex
  have hinjX : ∀ x ∈ X, ∀ x' ∈ X, s.a g x = s.a g x' → x = x' := fun x hx x' hx' h =>
    hag.injOn (hX hx) (hX hx') h
  have hinjY : ∀ y ∈ Y, ∀ y' ∈ Y, s.b h y = s.b h y' → y = y' := fun y hy y' hy' h =>
    hbh.injOn (hY hy) (hY hy') h
  have hbij : Set.BijOn f (X : Set ℕ) (Y : Set ℕ) := by
    refine ⟨fun x hx => hfY x hx, fun x hx x' hx' hxx => ?_, fun y hy => ?_⟩
    · have h1 := hQe x hx
      rw [hxx] at h1
      have := Paper.Lib.IsLinkage.eq_of_endsAt hld hR.1 (hQR x hx) (hQR x' hx') h1 (hQe x' hx')
      have h2 := hQs x hx
      rw [this] at h2
      exact hinjX x hx x' hx' (Option.some.inj (h2.symm.trans (hQs x' hx')))
    · have : s.b h y ∈ ends R := by rw [hen]; exact Finset.mem_image_of_mem _ hy
      obtain ⟨Q', hQ', hQ'e⟩ := Paper.Lib.mem_ends.1 this
      obtain ⟨⟨v, hv, hQ's⟩, -⟩ := hR.2 Q' hQ'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      refine ⟨x, hx, ?_⟩
      have := Paper.Lib.IsLinkage.eq_of_startsAt hld hR.1 (hQR x hx) hQ' (hQs x hx) hQ's
      have h1 := hQe x hx
      rw [this] at h1
      exact hinjY _ (hfY x hx) y hy (Option.some.inj (h1.symm.trans hQ'e))
  refine ⟨R, ?_, by rw [hRc, hXc], equivOfBijOn X Y f hbij, fun x => Q x,
    fun x => ⟨hQR x x.2, hQs x x.2, ?_⟩, fun x x' hne h' => hne (Subtype.ext ?_)⟩
  · simpa [S3Refs.aSet, S3Refs.bSet] using hR
  · rw [equivOfBijOn_apply]; exact hQe x x.2
  · have h1 := hQs x x.2
    have h' : Q x = Q x' := h'
    rw [h'] at h1
    exact hinjX x x.2 x' x'.2 (Option.some.inj (h1.symm.trans (hQs x' x'.2)))

/-- `lem:s3-join-pairings`(v) (lines 8892-8894): the realized bijection of `step_linkage` gives
`|Φ_{g,h}(X,Y)| ≥ 1`, "and since there are only `r!` bijections between two sets of size `r`, we have
`1 ≤ |Φ_{g,h}(X,Y)| ≤ r!`". -/
theorem item_s3_join_size (hlink : Paper.Statements.item_s3_join_size.step_linkage) :
    Paper.Statements.item_s3_join_size := by
  intro V _ _ s hs X Y hX hY hXY g h hgh
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR, -, φ, Q, hQ, hQne⟩ := hlink V s hs X Y hX hY hXY g h hgh
    apply Finset.card_pos.2
    exact ⟨φ, (mem_fiber s).2 ⟨Q, fun x => ⟨hR.1.1 _ (hQ x).1, (hQ x).2.1, (hQ x).2.2⟩,
      fun x x' hne => hR.1.2 (hQ x).1 (hQ x').1 (hQne x x' hne)⟩⟩
  · -- at most `r!` bijections
    have e : ↥X ≃ ↥Y := Fintype.equivOfCardEq (by simp [hXY])
    calc (s.fiber g h X Y).card ≤ Fintype.card (↥X ≃ ↥Y) := Finset.card_le_univ _
      _ = X.card.factorial := by rw [Fintype.card_equiv e, Fintype.card_coe]

/-- Line 8854: "For `i < m`, the reference `R^λ` passes from `S_i` to `S_{i+1}` along a path of `𝓟_i` from
`b_i(λ)` to `a_{i+1}(λ)`." The paper gives no justification; the reference is the concatenation of its
pieces (`def:s3-temporal`). Hypotheses: `def_s3_temporal.segment` (the segment of `R^λ` in `S_i` is its
piece in `𝓛_i`), and the tacit uses `obs_full_linkage` (the ends of the joining linkages are the
interfaces) and `sec_prelim_digraphs.concat_wd` (consecutive pieces of the reference match and are
contiguous parts of it; Lib `set_pieces`). -/
theorem sec_s3_pairing.refs_pass (hseg : Paper.Statements.def_s3_temporal.segment)
    (hfull : Paper.Statements.obs_full_linkage)
    (hcwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.sec_s3_pairing.refs_pass := by
  intro V _ _ s hs x hx i hi1 him
  have hW := set_wlpath hs
  have hPse : ∀ g, 1 ≤ g → g < s.m → starts (s.P.P g) = s.P.B g ∧ ends (s.P.P g) = s.P.A (g + 1) := by
    intro g h1 h2
    have hc := hW.2.2.2.2.1 g h1 (by omega)
    have hc' := hW.2.2.2.2.1 (g + 1) (by omega) (by omega)
    have hp := hW.2.2.2.2.2.2 g h1 h2
    exact hfull _ _ _ _ s.N _ hc.2.2.2.2.1 hc'.2.2.2.1 hp.1 hp.2.1
  have hsegL : ∀ R ∈ references s.P s.L 1 s.m, ∀ μ ∈ Finset.Icc 1 s.m,
      refSegment R (s.P.S μ) ∈ s.L μ := fun R hR μ hμ =>
    ((hseg V s.D s.P s.N s.m s.L (set_temporal hs) μ hμ).1 R hR).1
  obtain ⟨piece, halt, -, hinf, hne, hsegp⟩ := set_pieces hcwd hs hPse hsegL hx
  obtain ⟨y, hy1, hy2⟩ := halt.2.2 (2 * i - 1) (by omega) (by omega)
  obtain ⟨z, hz1, hz2⟩ := halt.2.2 (2 * i) (by omega) (by omega)
  rw [show 2 * i - 1 + 1 = 2 * i by omega] at hy2
  refine ⟨piece (2 * i), halt.2.1 i hi1 him, ?_, ?_, hinf (2 * i) (by omega) (by omega)⟩
  · have : s.b i x = y := by
      show (s.seg x i).getLastD default = y
      rw [hsegp i hi1 him.le]; exact getLastD_of_endsAt hy1
    rw [this]; exact hy2
  · have : s.a (i + 1) x = z := by
      show (s.seg x (i + 1)).headD default = z
      rw [hsegp (i + 1) (by omega) (by omega), show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
      exact headD_of_startsAt hz2
    rw [this]; exact hz1

/-- Line 8856: "Moreover, for `g ≤ h`, the subpath `R^λ[a_g(λ), b_h(λ)]` lies in the part `D_{g,h}`, by
`lem:s3-parts`(iii)." Hypotheses: `lem_s3_parts.iii_subpath` (the claim cited), `def_s3_temporal.segment`
(the segments of `R^λ` are its pieces in the linkages `𝓛_μ`) and `sec_s3_pairing.refs_disjoint` (the
references are paths); tacit uses: `obs_full_linkage` (the ends of the joining linkages are the
interfaces) and `sec_prelim_digraphs.concat_wd` (the reference is the concatenation of its pieces, with
matching ends, and the pieces are contiguous parts of it; Lib `set_pieces`). -/
theorem sec_s3_pairing.refs_in_part (hsub : Paper.Statements.lem_s3_parts.iii_subpath)
    (hseg : Paper.Statements.def_s3_temporal.segment) (hfull : Paper.Statements.obs_full_linkage)
    (hdis : Paper.Statements.sec_s3_pairing.refs_disjoint)
    (hcwd : Paper.Statements.sec_prelim_digraphs.concat_wd) :
    Paper.Statements.sec_s3_pairing.refs_in_part := by
  intro V _ _ s hs x hx g h hg hgh hhm
  have hW := set_wlpath hs
  have hPse : ∀ g, 1 ≤ g → g < s.m → starts (s.P.P g) = s.P.B g ∧ ends (s.P.P g) = s.P.A (g + 1) := by
    intro g h1 h2
    have hc := hW.2.2.2.2.1 g h1 (by omega)
    have hc' := hW.2.2.2.2.1 (g + 1) (by omega) (by omega)
    have hp := hW.2.2.2.2.2.2 g h1 h2
    exact hfull _ _ _ _ s.N _ hc.2.2.2.2.1 hc'.2.2.2.1 hp.1 hp.2.1
  have hsegL : ∀ R ∈ references s.P s.L 1 s.m, ∀ μ ∈ Finset.Icc 1 s.m,
      refSegment R (s.P.S μ) ∈ s.L μ := fun R hR μ hμ =>
    ((hseg V s.D s.P s.N s.m s.L (set_temporal hs) μ hμ).1 R hR).1
  obtain ⟨piece, halt, hReq, hinf, hne, hsegp⟩ := set_pieces hcwd hs hPse hsegL hx
  have hRnd : (s.ref x).Nodup := ((hdis V s hs).1 x hx).2
  have hR := (set_bij hs).mapsTo hx
  have hgI : g ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hg, hgh.trans hhm⟩
  have hhI : h ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hg.trans hgh, hhm⟩
  -- the segments and their ends
  have hsegne : ∀ μ, 1 ≤ μ → μ ≤ s.m → s.seg x μ ≠ [] := fun μ h1 h2 => by
    rw [hsegp μ h1 h2]; exact hne _
  have hsta : StartsAt (s.seg x g) (s.a g x) := startsAt_headD default (hsegne g hg (hgh.trans hhm))
  have henb : EndsAt (s.seg x h) (s.b h x) := endsAt_getLastD default (hsegne h (hg.trans hgh) hhm)
  have hsegS : ∀ μ ∈ Finset.Icc 1 s.m, ∀ v ∈ s.seg x μ, v ∈ (s.P.S μ).verts := fun μ hμ v hv =>
    (Paper.Lib.Stage3a1.mem_refSegment.1 hv).2
  have hsegR : ∀ μ, ∀ v ∈ s.seg x μ, v ∈ s.ref x := fun μ v hv =>
    (Paper.Lib.Stage3a1.mem_refSegment.1 hv).1
  rcases Nat.lt_or_eq_of_le hgh with hlt | rfl
  · -- `g < h`: `lem:s3-parts`(iii)
    have hsetup : IsPartsConcatSetup s.P 1 s.m s.m s.N (fun μ => μ) (fun μ => μ) s.L s.P.P := by
      refine ⟨set_m_pos hs, le_rfl, le_rfl, fun μ _ _ => le_rfl, fun μ _ _ => rfl, fun μ h1 h2 => ?_,
        fun μ h1 h2 => ?_⟩
      · have hμ : μ ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨h1, h2⟩
        exact ⟨Paper.Lib.IsLinkage.mono (S_isSubgraph_part le_rfl le_rfl)
          (set_cluster hs hμ).2.2.2.1, (set_cluster hs hμ).2.2.2.2.1⟩
      · refine ⟨subset_rfl, ?_, ?_⟩
        · rw [(hPse μ h1 h2).1, (set_Lse hs μ h1 h2.le).2]
        · rw [(hPse μ h1 h2).2, (set_Lse hs (μ + 1) (by omega) (by omega)).1]
    have hu : s.a g x ∈ concatRange piece 1 (2 * s.m - 1) := hReq ▸ hsegR g _ (Paper.Lib.StartsAt.mem hsta)
    have hu' : s.a g x ∈ (s.P.part g g).verts :=
      (S_isSubgraph_part le_rfl le_rfl).1 (hsegS g hgI _ (Paper.Lib.StartsAt.mem hsta))
    have hv : s.b h x ∈ concatRange piece 1 (2 * s.m - 1) := hReq ▸ hsegR h _ (Paper.Lib.EndsAt.mem henb)
    have hv' : s.b h x ∈ (s.P.part h h).verts :=
      (S_isSubgraph_part le_rfl le_rfl).1 (hsegS h hhI _ (Paper.Lib.EndsAt.mem henb))
    obtain ⟨hpre, hsubg⟩ := hsub V s.D s.P s.N 1 s.m s.m s.N (fun μ => μ) (fun μ => μ) s.L s.P.P hW
      hsetup piece halt g h hg hlt hhm _ hu hu' _ hv hv'
    rw [← hReq] at hpre hsubg
    refine ⟨hpre, Paper.Lib.Stage3a1.isPath_of_listGraph_isSubgraph ?_ ?_ hsubg⟩
    · exact Paper.Lib.subpath_ne_nil (Paper.Lib.Precedes.mem_left hpre)
        (Paper.Lib.Precedes.idxOf_lt hRnd hpre).le
    · exact (Paper.Lib.subpath_sublist _ _ _).nodup hRnd
  · -- `g = h`: the segment in `S_g`
    have hsg := hsegL _ hR g hgI
    have hxy := set_L_xy hs hgI
    have hinfY : s.seg x g <:+: s.ref x := by
      rw [hsegp g hg hhm]; exact hinf _ (by omega) (by omega)
    have haA : s.a g x ∈ s.P.A g := (hxy.2 _ hsg).1.elim fun v ⟨hv, hst⟩ => by
      rw [Option.some.inj (hsta.symm.trans hst)]; exact hv
    have hbB : s.b g x ∈ s.P.B g := (hxy.2 _ hsg).2.elim fun v ⟨hv, hen⟩ => by
      rw [Option.some.inj (henb.symm.trans hen)]; exact hv
    have hAB := (hW.2.2.2.2.1 g hg hhm).2.2.1
    have hab : s.a g x ≠ s.b g x := fun e => Finset.disjoint_left.1 hAB haA (e ▸ hbB)
    refine ⟨Paper.Lib.Precedes.of_infix hinfY
      (Paper.Lib.StartsAt.precedes hsta (Paper.Lib.EndsAt.mem henb) hab), ?_⟩
    rw [subpath_of_infix hRnd hinfY hsta henb]
    exact Paper.Lib.IsPath.mono (S_isSubgraph_part le_rfl le_rfl)
      ((set_cluster hs hgI).2.2.2.1.1 _ hsg)

/-- `lem:s3-join-pairings`(i) (line 8889): "the identity map of `X` is realized by the subpaths
`R^x[a_g(x), b_h(x)]` of the references". Hypotheses: `sec_s3_pairing.refs_disjoint`,
`sec_s3_pairing.refs_in_part`; tacit use: `sec_prelim_digraphs.subpath_wd` (the subpath `R^x[a,b]` goes
from `a` to `b`). -/
theorem item_s3_join_id (hdis : Paper.Statements.sec_s3_pairing.refs_disjoint)
    (hin : Paper.Statements.sec_s3_pairing.refs_in_part)
    (hsw : Paper.Statements.sec_prelim_digraphs.subpath_wd) : Paper.Statements.item_s3_join_id := by
  intro V _ _ s hs X hX g h hgh
  rw [mem_fiber]
  have hd := hdis V s hs
  refine ⟨fun x => subpath (s.ref x) (s.a g x) (s.b h x), fun x => ?_, fun x x' hne => ?_⟩
  · obtain ⟨hpre, hpath⟩ := hin V s hs x (hX x.2) g h hgh.1 hgh.2.1 hgh.2.2
    have hRnd := (hd.1 x (hX x.2)).2
    exact ⟨hpath, Paper.Lib.startsAt_subpath' hsw hRnd (Paper.Lib.Precedes.mem_left hpre) (Or.inr hpre),
      Paper.Lib.endsAt_subpath' hsw hRnd (Paper.Lib.Precedes.mem_left hpre) (Or.inr hpre)⟩
  · have hne' : (x : ℕ) ≠ x' := fun h' => hne (Subtype.ext h')
    have := hd.2 x (hX x.2) x' (hX x'.2) hne'
    refine Finset.disjoint_of_subset_left ?_ (Finset.disjoint_of_subset_right ?_ this)
    · intro v hv; exact List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath (List.mem_toFinset.1 hv))
    · intro v hv; exact List.mem_toFinset.2 (Paper.Lib.mem_of_mem_subpath (List.mem_toFinset.1 hv))

/-- `lem:s3-join-pairings`(ii), proof at line 8890: "we concatenate a linkage realizing `φ` and a linkage
realizing `ψ` through the paths of `𝓟_h` on the references with labels in `Y`, and we obtain a linkage
realizing `ψ ∘ φ`, by `lem:s3-parts`." Hypotheses: `lem_s3_parts.iii_concat` (the concatenation is a
linkage of `D_{g,h'}`), `sec_s3_pairing.refs_pass` (the paths of `𝓟_h` on the references) and
`sec_s3_pairing.refs_bijective` (the labels of the interface vertices). Tacit use of
`sec_prelim_digraphs.concat_wd`: the concatenated path for the label `x` starts at `a_g(x)`, the start of
its first piece, and ends at `b_{h'}(ψ(φ(x)))`, the end of its last piece (Lib `startsAt_concatFrom`,
`endsAt_concatFrom`). -/
theorem item_s3_join_comp (hcat : Paper.Statements.lem_s3_parts.iii_concat)
    (hpass : Paper.Statements.sec_s3_pairing.refs_pass)
    (hrb : Paper.Statements.sec_s3_pairing.refs_bijective)
    (hcwd : Paper.Statements.sec_prelim_digraphs.concat_wd) : Paper.Statements.item_s3_join_comp := by
  intro V _ _ s hs X Y Z hX hY hZ hXY hYZ g h h' hg hgh hhh hh' φ ψ hφ hψ
  classical
  rw [mem_fiber] at hφ hψ ⊢
  obtain ⟨Q₁, hQ₁, hQ₁d⟩ := hφ
  obtain ⟨Q₂, hQ₂, hQ₂d⟩ := hψ
  have hgI : g ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨hg, by omega⟩
  have hhI : h ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hh1I : h + 1 ∈ Finset.Icc 1 s.m := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hag := (hrb V s hs g hgI).2.1
  have hbh := (hrb V s hs h hhI).2.2
  have hah1 := (hrb V s hs (h + 1) hh1I).2.1
  -- the joining paths on the references with labels in `Y`
  have hJ : ∀ y : ↥Y, ∃ J ∈ s.P.P h, StartsAt J (s.b h y) ∧ EndsAt J (s.a (h + 1) y) := by
    intro y
    obtain ⟨J, hJ, h1, h2, -⟩ := hpass V s hs y (hY y.2) h (by omega) (by omega)
    exact ⟨J, hJ, h1, h2⟩
  choose J hJP hJs hJe using hJ
  have hne₁ : ∀ x, Q₁ x ≠ [] := fun x => (hQ₁ x).1.1.1
  have hne₂ : ∀ y, Q₂ y ≠ [] := fun y => (hQ₂ y).1.1.1
  have hinj₁ : Function.Injective Q₁ := by
    intro x x' h1
    by_contra hne
    have hd := hQ₁d x x' hne
    rw [h1] at hd
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne₁ x')
    exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 hv) (List.mem_toFinset.2 hv)
  have hinj₂ : Function.Injective Q₂ := by
    intro y y' h1
    by_contra hne
    have hd := hQ₂d y y' hne
    rw [h1] at hd
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (hne₂ y')
    exact Finset.disjoint_left.1 hd (List.mem_toFinset.2 hv) (List.mem_toFinset.2 hv)
  set L₁ : Finset (List V) := Finset.univ.image Q₁ with hL₁
  set L₂ : Finset (List V) := Finset.univ.image Q₂ with hL₂
  set M₁ : Finset (List V) := Finset.univ.image J with hM₁
  let Lc : ℕ → Finset (List V) := fun μ => if μ = 1 then L₁ else L₂
  let Mc : ℕ → Finset (List V) := fun _ => M₁
  let α : ℕ → ℕ := fun μ => if μ = 1 then g else h + 1
  let β : ℕ → ℕ := fun μ => if μ = 1 then h else h'
  have hcL₁ : L₁.card = X.card := by
    rw [hL₁, Finset.card_image_of_injective _ hinj₁, Finset.card_univ, Fintype.card_coe]
  have hcL₂ : L₂.card = X.card := by
    rw [hL₂, Finset.card_image_of_injective _ hinj₂, Finset.card_univ, Fintype.card_coe, hXY]
  have hsetup : IsPartsConcatSetup s.P 1 s.m 2 X.card α β Lc Mc := by
    refine ⟨by norm_num, by simp [α, hg], by simp [β, hh'], fun μ h1 h2 => ?_, fun μ h1 h2 => ?_,
      fun μ h1 h2 => ?_, fun μ h1 h2 => ?_⟩
    · by_cases hμ : μ = 1 <;> simp [α, β, hμ] <;> omega
    · have : μ = 1 := by omega
      subst this; simp [α, β]
    · by_cases hμ : μ = 1
      · simp only [Lc, α, β, hμ, ite_true]
        refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, hcL₁⟩
        · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ; exact (hQ₁ x).1
        · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
          obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hQ'
          exact hQ₁d x x' (fun e => hne (e ▸ rfl))
      · simp only [Lc, α, β, hμ, ite_false]
        refine ⟨⟨fun Q hQ => ?_, fun Q hQ Q' hQ' hne => ?_⟩, hcL₂⟩
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ; exact (hQ₂ y).1
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
          obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 hQ'
          exact hQ₂d y y' (fun e => hne (e ▸ rfl))
    · have : μ = 1 := by omega
      subst this
      simp only [Mc, Lc, β, ite_true, show (1 + 1 = 1) = False by simp, ite_false]
      refine ⟨fun Q hQ => ?_, ?_, ?_⟩
      · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ; exact hJP y
      · ext v
        rw [Paper.Lib.mem_starts, Paper.Lib.mem_ends]
        constructor
        · rintro ⟨Q, hQ, hQv⟩
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
          refine ⟨Q₁ (φ.symm y), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          have := (hQ₁ (φ.symm y)).2.2
          rw [Equiv.apply_symm_apply] at this
          rw [Option.some.inj (hQv.symm.trans (hJs y))]; exact this
        · rintro ⟨Q, hQ, hQv⟩
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hQ
          refine ⟨J (φ x), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rw [Option.some.inj (hQv.symm.trans (hQ₁ x).2.2)]; exact hJs _
      · ext v
        rw [Paper.Lib.mem_ends, Paper.Lib.mem_starts]
        constructor
        · rintro ⟨Q, hQ, hQv⟩
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
          refine ⟨Q₂ y, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rw [Option.some.inj (hQv.symm.trans (hJe y))]; exact (hQ₂ y).2.1
        · rintro ⟨Q, hQ, hQv⟩
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hQ
          refine ⟨J y, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rw [Option.some.inj (hQv.symm.trans (hQ₂ y).2.1)]; exact hJe _
  obtain ⟨R, hRmem, hRxy, -, -, -⟩ := hcat V s.D s.P s.N 1 s.m 2 X.card α β Lc Mc (set_wlpath hs)
    hsetup
  -- the concatenated paths
  let piece : ↥X → ℕ → List V := fun x c =>
    if c = 1 then Q₁ x else if c = 2 then J (φ x) else Q₂ (φ x)
  have halt : ∀ x, IsAltPieces Lc Mc 2 (piece x) := by
    intro x
    refine ⟨fun μ h1 h2 => ?_, fun μ h1 h2 => ?_, fun c h1 h2 => ?_⟩
    · by_cases hμ : μ = 1
      · subst hμ; simp only [piece, Lc]; simp [hL₁]
      · have : μ = 2 := by omega
        subst this; simp only [piece, Lc]; simp [hL₂]
    · have : μ = 1 := by omega
      subst this; simp only [piece, Mc]; simp [hM₁]
    · by_cases hc : c = 1
      · subst hc
        exact ⟨_, (hQ₁ x).2.2, by simpa [piece] using hJs (φ x)⟩
      · have : c = 2 := by omega
        subst this
        exact ⟨_, by simpa [piece] using hJe (φ x), by simpa [piece] using (hQ₂ (φ x)).2.1⟩
  have hmemR : ∀ x, concatRange (piece x) 1 3 ∈ R := fun x =>
    (hRmem _).2 ⟨piece x, halt x, rfl⟩
  have hst : ∀ x, StartsAt (concatRange (piece x) 1 3) (s.a g x) := fun x =>
    Paper.Lib.Stage3a1.startsAt_concatFrom hcwd (by simpa [piece] using (hQ₁ x).2.1) _
  have hen : ∀ x, EndsAt (concatRange (piece x) 1 3) (s.b h' (ψ (φ x))) := fun x =>
    Paper.Lib.Stage3a1.endsAt_concatFrom hcwd (fun k h1 h2 => (halt x).2.2 k h1 (by omega))
      (by simpa [piece] using (hQ₂ (φ x)).2.2)
  refine ⟨fun x => concatRange (piece x) 1 3, fun x => ⟨?_, hst x, hen x⟩, fun x x' hne => ?_⟩
  · have := hRxy.1.1 _ (hmemR x)
    simpa [α, β] using this
  · apply hRxy.1.2 (hmemR x) (hmemR x')
    intro e
    have h1 := hst x
    rw [e] at h1
    exact hne (Subtype.ext (hag.injOn (hX x.2) (hX x'.2) (Option.some.inj (h1.symm.trans (hst x')))))

end Paper.Proofs
