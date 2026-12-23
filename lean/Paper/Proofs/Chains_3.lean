import Paper.Statements.Chains
import Paper.Lib.Chains

/-!
# Proofs of Section 5, third part: the remark of line 4521 and the figures

`fig:windowed` and the remark of line 4521 are closed statements about explicit windowed webs,
evaluated in the kernel; `fig:transition` and `fig:levels` are proved for every windowed web and all
chains with the drawn sets, orders and levels.
-/

namespace Paper.Proofs

open Paper.Defs Paper.Defs.WindowedWeb Paper.Lib Paper.Lib.Chains

attribute [local instance] decIsWalk decIsPath decIsLinkage decIsWindowedWeb

theorem sec_chains.shared_remark : Paper.Statements.sec_chains.shared_remark := by
  let D : Digraph ℕ := linkGraph {[0, 1]}
  let W : WindowedWeb ℕ := ⟨{[0, 1]}, 1, fun _ => {0, 1}, fun _ => {[0, 1]}⟩
  refine ⟨ℕ, inferInstance, D, W, by decide +kernel, [0, 1], by decide, 1, by decide, [0, 1], by decide,
    (0, 1), by decide, by decide⟩

theorem fig_windowed : Paper.Statements.fig_windowed := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨(5, 2), (5, 3), by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩


theorem fig_transition (h_lo : Paper.Statements.sec_chains.line_order) :
    Paper.Statements.fig_transition := by
  intro V _ D W hW a hdist c c' hc hc' hk hY hY' hpw hpw'
  have hinj : Set.InjOn a (Finset.Icc 1 8 : Set ℕ) := fun i hi j hj h =>
    hdist i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) h
  have hinjS : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 8 → Set.InjOn a (S : Set ℕ) := fun S hS =>
    hinj.mono (by intro x hx; exact hS hx)
  have hinjU : ∀ S T : Finset ℕ, S ∪ T ⊆ Finset.Icc 1 8 → Set.InjOn a ((S : Set ℕ) ∪ T) :=
    fun S T hST => by rw [← Finset.coe_union]; exact hinjS _ hST
  -- the chain `c`
  set l : List (List V) := [1, 2, 3, 4, 5].map a with hl
  set l' : List (List V) := [3, 4, 6, 7, 8].map a with hl'
  have hlY : c.Y = l.toFinset := by rw [hY]; simp [hl]
  have hlY' : c'.Y = l'.toFinset := by rw [hY']; simp [hl']
  have hnd : l.Nodup := List.Nodup.map_on (fun i hi j hj h => hinjS {1, 2, 3, 4, 5} (by decide)
    (by simpa using hi) (by simpa using hj) h) (by decide)
  have hnd' : l'.Nodup := List.Nodup.map_on (fun i hi j hj h => hinjS {3, 4, 6, 7, 8} (by decide)
    (by simpa using hi) (by simpa using hj) h) (by decide)
  obtain ⟨hirr, htr, -⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  obtain ⟨hirr', htr', -⟩ := h_lo V D W hW c'.k hc'.1 c'.q hc'.2.1 c'.Y hc'.2.2.1 hc'.2.2.2.1
  have hasymm : ∀ x ∈ l, ∀ y ∈ l, Sees c.q x y → ¬ Sees c.q y x := by
    intro x hx y hy h1 h2
    have hx' : x ∈ c.Y := by rw [hlY]; exact List.mem_toFinset.2 hx
    have hy' : y ∈ c.Y := by rw [hlY]; exact List.mem_toFinset.2 hy
    exact hirr x hx' (htr x hx' y hy' x hx' h1 h2)
  have hasymm' : ∀ x ∈ l', ∀ y ∈ l', Sees c'.q x y → ¬ Sees c'.q y x := by
    intro x hx y hy h1 h2
    have hx' : x ∈ c'.Y := by rw [hlY']; exact List.mem_toFinset.2 hx
    have hy' : y ∈ c'.Y := by rw [hlY']; exact List.mem_toFinset.2 hy
    exact hirr' x hx' (htr' x hx' y hy' x hx' h1 h2)
  have hirrl : ∀ x ∈ l, ¬ Sees c.q x x := fun x hx =>
    hirr x (by rw [hlY]; exact List.mem_toFinset.2 hx)
  have hirrl' : ∀ x ∈ l', ¬ Sees c'.q x x := fun x hx =>
    hirr' x (by rw [hlY']; exact List.mem_toFinset.2 hx)
  have hpwl : l.Pairwise (Sees c.q) := List.pairwise_map.2 hpw
  have hpwl' : l'.Pairwise (Sees c'.q) := List.pairwise_map.2 hpw'
  have hlow : c.low 2 = ({1, 2} : Finset ℕ).image a := by
    rw [chain_low_of_list hlY hnd hpwl hirrl hasymm, hl, ← List.map_take, toFinset_map_eq_image]; rfl
  have hup : c.up 2 = ({3, 4, 5} : Finset ℕ).image a := by
    rw [chain_up_of_list hlY hnd hpwl hirrl hasymm, hl, ← List.map_drop, toFinset_map_eq_image]; rfl
  have hlow' : c'.low 2 = ({3, 4} : Finset ℕ).image a := by
    rw [chain_low_of_list hlY' hnd' hpwl' hirrl' hasymm', hl', ← List.map_take, toFinset_map_eq_image]; rfl
  have hup' : c'.up 2 = ({6, 7, 8} : Finset ℕ).image a := by
    rw [chain_up_of_list hlY' hnd' hpwl' hirrl' hasymm', hl', ← List.map_drop, toFinset_map_eq_image]; rfl
  have hint : c.up 2 ∩ c'.low 2 = ({3, 4} : Finset ℕ).image a := by
    rw [hup, hlow', ← Finset.image_inter_of_injOn _ _ (hinjU _ _ (by decide))]; rfl
  refine ⟨by rw [hlow]; simp, by rw [hup]; simp, by rw [hlow']; simp, by rw [hup']; simp,
    by rw [hint]; simp, hk, ?_⟩
  show 2 ≤ (c.up 2 ∩ c'.low 2).card
  rw [hint, Finset.card_image_of_injOn (hinjS _ (by decide))]; rfl


theorem fig_levels (h_lo : Paper.Statements.sec_chains.line_order) : Paper.Statements.fig_levels := by
  intro V _ D W hW a hdist c c' lam hc hc' hk hY hY' hpw hpw' l1 l2 l3 l4 l5 l6 m7 m8 m3 m5 m4 m9
    Ystar
  have hinj : Set.InjOn a (Finset.Icc 1 9 : Set ℕ) := fun i hi j hj h =>
    hdist i (Finset.mem_coe.1 hi) j (Finset.mem_coe.1 hj) h
  have hinjS : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 9 → Set.InjOn a (S : Set ℕ) := fun S hS =>
    hinj.mono (by intro x hx; exact hS hx)
  have hinjU : ∀ S T : Finset ℕ, S ∪ T ⊆ Finset.Icc 1 9 → Set.InjOn a ((S : Set ℕ) ∪ T) :=
    fun S T hST => by rw [← Finset.coe_union]; exact hinjS _ hST
  set l : List (List V) := [1, 2, 3, 4, 5, 6].map a with hl
  set l' : List (List V) := [7, 8, 3, 5, 4, 9].map a with hl'
  have hlY : c.Y = l.toFinset := by rw [hY]; simp [hl]
  have hlY' : c'.Y = l'.toFinset := by rw [hY']; simp [hl']
  have hnd : l.Nodup := List.Nodup.map_on (fun i hi j hj h => hinjS {1, 2, 3, 4, 5, 6} (by decide)
    (by simpa using hi) (by simpa using hj) h) (by decide)
  have hnd' : l'.Nodup := List.Nodup.map_on (fun i hi j hj h => hinjS {7, 8, 3, 5, 4, 9} (by decide)
    (by simpa using hi) (by simpa using hj) h) (by decide)
  obtain ⟨hirr, htr, -⟩ := h_lo V D W hW c.k hc.1 c.q hc.2.1 c.Y hc.2.2.1 hc.2.2.2.1
  obtain ⟨hirr', htr', -⟩ := h_lo V D W hW c'.k hc'.1 c'.q hc'.2.1 c'.Y hc'.2.2.1 hc'.2.2.2.1
  have hasymm : ∀ x ∈ l, ∀ y ∈ l, Sees c.q x y → ¬ Sees c.q y x := by
    intro x hx y hy h1 h2
    have hx' : x ∈ c.Y := by rw [hlY]; exact List.mem_toFinset.2 hx
    have hy' : y ∈ c.Y := by rw [hlY]; exact List.mem_toFinset.2 hy
    exact hirr x hx' (htr x hx' y hy' x hx' h1 h2)
  have hasymm' : ∀ x ∈ l', ∀ y ∈ l', Sees c'.q x y → ¬ Sees c'.q y x := by
    intro x hx y hy h1 h2
    have hx' : x ∈ c'.Y := by rw [hlY']; exact List.mem_toFinset.2 hx
    have hy' : y ∈ c'.Y := by rw [hlY']; exact List.mem_toFinset.2 hy
    exact hirr' x hx' (htr' x hx' y hy' x hx' h1 h2)
  have hirrl : ∀ x ∈ l, ¬ Sees c.q x x := fun x hx =>
    hirr x (by rw [hlY]; exact List.mem_toFinset.2 hx)
  have hirrl' : ∀ x ∈ l', ¬ Sees c'.q x x := fun x hx =>
    hirr' x (by rw [hlY']; exact List.mem_toFinset.2 hx)
  have hpwl : l.Pairwise (Sees c.q) := List.pairwise_map.2 hpw
  have hpwl' : l'.Pairwise (Sees c'.q) := List.pairwise_map.2 hpw'
  have hYs : Ystar = ({3, 4, 5} : Finset ℕ).image a := by simp [Ystar]
  have hcY : c.Y = ({1, 2, 3, 4, 5, 6} : Finset ℕ).image a := by rw [hlY, hl, toFinset_map_eq_image]; rfl
  have hcY' : c'.Y = ({7, 8, 3, 5, 4, 9} : Finset ℕ).image a := by
    rw [hlY', hl', toFinset_map_eq_image]; rfl
  have hup : c.up 2 = ({3, 4, 5, 6} : Finset ℕ).image a := by
    rw [chain_up_of_list hlY hnd hpwl hirrl hasymm, hl, ← List.map_drop, toFinset_map_eq_image]; rfl
  have hlow' : c'.low 4 = ({7, 8, 3, 5} : Finset ℕ).image a := by
    rw [chain_low_of_list hlY' hnd' hpwl' hirrl' hasymm', hl', ← List.map_take, toFinset_map_eq_image]; rfl
  have hint : c.up 2 ∩ c'.low 4 = ({3, 5} : Finset ℕ).image a := by
    rw [hup, hlow', ← Finset.image_inter_of_injOn _ _ (hinjU _ _ (by decide))]; rfl
  have hr3 : c.rank (a 3) = 2 := chain_rank_of_list hlY hnd hpwl hirrl hasymm 2 (by simp [hl])
  have hr4 : c'.rank (a 4) = 4 := chain_rank_of_list hlY' hnd' hpwl' hirrl' hasymm' 4 (by simp [hl'])
  have hlev : ∀ b ∈ Ystar, level lam c b = 2 ∧ level lam c' b = 2 := by
    intro b hb
    simp only [Ystar, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨l3, m3⟩
    · exact ⟨l4, m4⟩
    · exact ⟨l5, m5⟩
  have hlegal : WebState.Legal 2 ⟨c, 2⟩ ⟨c', 4⟩ := by
    refine ⟨hk, ?_⟩
    show 2 ≤ (c.up 2 ∩ c'.low 4).card
    rw [hint, Finset.card_image_of_injOn (hinjS _ (by decide))]; rfl
  have hlam1 : lam ⟨c, 2⟩ = level lam c (a 3) := by
    show lam ⟨c, 2⟩ = lam ⟨c, c.rank (a 3)⟩; rw [hr3]
  have hlam2 : lam ⟨c', 4⟩ = level lam c' (a 4) := by
    show lam ⟨c', 4⟩ = lam ⟨c', c'.rank (a 4)⟩; rw [hr4]
  have hcard : c.Y.card = 6 := by rw [hcY, Finset.card_image_of_injOn (hinjS _ (by decide))]; rfl
  have hcard' : c'.Y.card = 6 := by rw [hcY', Finset.card_image_of_injOn (hinjS _ (by decide))]; rfl
  refine ⟨⟨?_, ?_, hlev⟩, ⟨hr3, ?_⟩, ⟨hr4, ?_⟩, ?_, by rw [hint]; simp, hlegal, hlam1, hlam2,
    hlam1.trans l3, hlam2.trans m4, ?_⟩
  · rw [hYs, hcY, hcY', ← Finset.image_inter_of_injOn _ _ (hinjU _ _ (by decide))]
    exact Finset.image_subset_image (by decide)
  · rw [hYs, Finset.card_image_of_injOn (hinjS _ (by decide))]; rfl
  · intro b hb hb3
    simp only [Ystar, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · exact absurd rfl hb3
    · simpa [hl] using List.pairwise_iff_getElem.1 hpwl 2 3 (by simp [hl]) (by simp [hl]) (by omega)
    · simpa [hl] using List.pairwise_iff_getElem.1 hpwl 2 4 (by simp [hl]) (by simp [hl]) (by omega)
  · intro b hb hb4
    simp only [Ystar, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl
    · simpa [hl'] using List.pairwise_iff_getElem.1 hpwl' 2 4 (by simp [hl']) (by simp [hl']) (by omega)
    · exact absurd rfl hb4
    · simpa [hl'] using List.pairwise_iff_getElem.1 hpwl' 3 4 (by simp [hl']) (by simp [hl']) (by omega)
  · rw [hYs, hup]
    exact Finset.image_subset_image (by decide)
  · intro L C hcC hc'C hcol
    have hv1 : (⟨c, 2⟩ : WebState V) ∈ (statesDigraph 2 C).verts :=
      mem_statesDigraph_verts.2 ⟨hcC, by simp [hcard]⟩
    have hv2 : (⟨c', 4⟩ : WebState V) ∈ (statesDigraph 2 C).verts :=
      mem_statesDigraph_verts.2 ⟨hc'C, by simp [hcard']⟩
    exact hcol.2 _ hv1 _ hv2 hlegal ((hlam1.trans l3).trans (hlam2.trans m4).symm)

end Paper.Proofs
