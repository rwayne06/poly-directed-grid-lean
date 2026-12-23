import Paper.Statements.Main
import Paper.Lib.Main

/-!
# Proofs of Section 14: the blocks of the proof of `cor:strong-pattern` and `fig:strong-pattern-blocks`
-/

open Paper.Defs Paper.Lib Paper.Lib.Main

set_option linter.unusedSimpArgs false

namespace Paper.Proofs

theorem cor_strong_pattern.step_blocks_degrees :
    Paper.Statements.cor_strong_pattern.step_blocks_degrees := by
  intro s k hs hk v hv hj
  obtain ⟨i, j⟩ := v
  have hv' : (1 ≤ i ∧ i ≤ s * k) ∧ 1 ≤ j ∧ j ≤ 2 * (s * k) := by
    simpa [blockSubgraph, cylGrid] using hv
  simp only at hj
  have hmem : ∀ e, e ∈ (blockSubgraph s k).arcs ↔ e ∈ cylGridArcs (s * k) ∧
      (e.1.1 = e.2.1 ∨ (e.1.2 ≤ 2 * s ∧ min e.1.1 e.2.1 % s ≠ 0)) := fun e => Finset.mem_filter
  constructor
  · unfold Digraph.inDeg
    rw [Finset.card_eq_one]
    refine ⟨((i, j - 1), (i, j)), ?_⟩
    ext e
    rw [Finset.mem_filter, hmem, mem_cylGridArcs, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨i', j', hi', hj', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨i', j', hi', hj', hodd, rfl⟩ |
          ⟨i', j', hi', hj', hev, rfl⟩, hkeep⟩, he2⟩
      · simp only [Prod.mk.injEq] at he2 hkeep ⊢
        omega
      · simp only [Prod.mk.injEq] at he2 hkeep ⊢
        omega
      · simp only [Prod.mk.injEq] at he2 hkeep ⊢
        omega
      · simp only [Prod.mk.injEq] at he2 hkeep ⊢
        omega
    · rintro rfl
      refine ⟨⟨Or.inl ⟨i, j - 1, hv'.1, ⟨by omega, by omega⟩, ?_⟩, Or.inl rfl⟩, rfl⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  · unfold Digraph.outDeg
    rw [Finset.card_eq_one]
    refine ⟨((i, j), (i, if j = 2 * (s * k) then 1 else j + 1)), ?_⟩
    ext e
    rw [Finset.mem_filter, hmem, mem_cylGridArcs, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨i', j', hi', hj', rfl⟩ | ⟨i', hi', rfl⟩ | ⟨i', j', hi', hj', hodd, rfl⟩ |
          ⟨i', j', hi', hj', hev, rfl⟩, hkeep⟩, he1⟩ <;>
        simp only [Prod.mk.injEq] at he1 hkeep ⊢
      · split_ifs <;> omega
      · split_ifs <;> omega
      · omega
      · omega
    · rintro rfl
      refine ⟨⟨?_, Or.inl rfl⟩, rfl⟩
      split_ifs with h
      · exact Or.inr (Or.inl ⟨i, hv'.1, by rw [h]⟩)
      · exact Or.inl ⟨i, j, hv'.1, ⟨hv'.2.1, by omega⟩, rfl⟩


/-! ### Auxiliary definitions and facts for `cor_strong_pattern.step_blocks` -/

/-- The renaming of the vertices of `blockSubgraph s k` after the contractions of
`blockContractionArcs s k` that concern the cycles `C_1, …, C_{i-1}` and the arcs of `C_i` leaving
`v_{i,j'}` for `j' > j`: the vertices `v_{i',1}` and `v_{i',j'}` (`j' > 2s`) of an earlier cycle are named
`v_{i',2s+1}`; if `j < 2sk`, the vertices `v_{i,1}` and `v_{i,j'}` (`j' > j`) are named `v_{i,j+1}`. -/
private def bst (s k i j : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 < i ∧ (x.2 = 1 ∨ 2 * s + 1 ≤ x.2) then (x.1, 2 * s + 1)
  else if x.1 = i ∧ j < 2 * (s * k) ∧ (x.2 = 1 ∨ j + 1 ≤ x.2) then (i, j + 1)
  else x

private theorem mem_blockSubgraph_verts {s k : ℕ} {x : ℕ × ℕ} :
    x ∈ (blockSubgraph s k).verts ↔ (1 ≤ x.1 ∧ x.1 ≤ s * k) ∧ 1 ≤ x.2 ∧ x.2 ≤ 2 * (s * k) := by
  simp [blockSubgraph, cylGrid]

private theorem mem_blockSubgraph_arcs {s k : ℕ} {e : (ℕ × ℕ) × (ℕ × ℕ)} :
    e ∈ (blockSubgraph s k).arcs ↔ e ∈ cylGridArcs (s * k) ∧
      (e.1.1 = e.2.1 ∨ (e.1.2 ≤ 2 * s ∧ min e.1.1 e.2.1 % s ≠ 0)) := Finset.mem_filter

/-- The arc of `C_i` leaving `v_{i,j}`, for `j > 2s`, is an arc of `blockSubgraph s k`. -/
private theorem blockArc_mem {s k i j : ℕ} (hi : 1 ≤ i ∧ i ≤ s * k) (hj : 2 * s + 1 ≤ j ∧ j ≤ 2 * (s * k)) :
    ((i, j), (i, if j = 2 * (s * k) then 1 else j + 1)) ∈ (blockSubgraph s k).arcs := by
  rw [mem_blockSubgraph_arcs, mem_cylGridArcs]
  refine ⟨?_, Or.inl rfl⟩
  split_ifs with h
  · exact Or.inr (Or.inl ⟨i, hi, by rw [h]⟩)
  · exact Or.inl ⟨i, j, hi, ⟨by omega, by omega⟩, rfl⟩

private theorem bst_eq_self_iff {s k i j : ℕ} {x : ℕ × ℕ} :
    bst s k i j x = (i, j) → x = (i, j) := by
  unfold bst
  split_ifs with h1 h2
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · exact id

/-- One contraction: the arc `v_{i,j} v_{i,j+1}` (or `v_{i,2sk} v_{i,1}`) of the renamed digraph is an
arc, it is butterfly contractible (the vertex `v_{i,j}` has out-degree one), and contracting it gives the
next renaming. -/
private theorem block_step {s k i j : ℕ} (hs : 2 ≤ s) (hi : 1 ≤ i ∧ i ≤ s * k)
    (hj : 2 * s + 1 ≤ j ∧ j ≤ 2 * (s * k))
    (hdeg : ∀ v ∈ (blockSubgraph s k).verts, 2 * s < v.2 → (blockSubgraph s k).outDeg v = 1) :
    ∃ h : ((i, j), (i, if j = 2 * (s * k) then 1 else j + 1)) ∈ (quotBy (blockSubgraph s k) (bst s k i j)).arcs,
      IsContractibleArc (quotBy (blockSubgraph s k) (bst s k i j)) (i, j)
        (i, if j = 2 * (s * k) then 1 else j + 1) ∧
      contract (quotBy (blockSubgraph s k) (bst s k i j)) (i, j)
        (i, if j = 2 * (s * k) then 1 else j + 1) h = quotBy (blockSubgraph s k) (bst s k i (j - 1)) := by
  have hu : bst s k i j (i, j) = (i, j) := by
    unfold bst; split_ifs with h1 h2
    · simp at h1
    · simp at h2; omega
    · rfl
  have hv : bst s k i j (i, if j = 2 * (s * k) then 1 else j + 1) =
      (i, if j = 2 * (s * k) then 1 else j + 1) := by
    unfold bst; split_ifs with h0 h1 h2 h1 h2 <;> simp_all
  have harc := blockArc_mem hi hj
  have hne : (i, j) ≠ (i, if j = 2 * (s * k) then 1 else j + 1) := by
    intro h; simp only [Prod.mk.injEq, true_and] at h; split_ifs at h <;> omega
  have hmem : ((i, j), (i, if j = 2 * (s * k) then 1 else j + 1)) ∈
      (quotBy (blockSubgraph s k) (bst s k i j)).arcs :=
    mem_quotBy_arcs.2 ⟨⟨_, harc, hu, hv⟩, hne⟩
  refine ⟨hmem, ⟨hmem, Or.inl fun e he he1 => ?_⟩, ?_⟩
  · obtain ⟨a, b⟩ := e
    simp only at he1
    subst he1
    obtain ⟨⟨f, hf, h1, h2⟩, -⟩ := mem_quotBy_arcs.1 he
    have hf1 := bst_eq_self_iff h1
    have hdeg' := hdeg (i, j) ((blockSubgraph s k).arcs_sub _ harc).1 (by simp only; omega)
    unfold Digraph.outDeg at hdeg'
    have hff : f = ((i, j), (i, if j = 2 * (s * k) then 1 else j + 1)) :=
      Finset.card_le_one.1 hdeg'.le f (Finset.mem_filter.2 ⟨hf, hf1⟩) _ (Finset.mem_filter.2 ⟨harc, rfl⟩)
    rw [hff, hv] at h2
    rw [← h2]
  · rw [contract_quotBy]
    apply quotBy_congr
    intro x hx
    obtain ⟨a, c⟩ := x
    rw [mem_blockSubgraph_verts] at hx
    simp only at hx
    unfold bst mergeInto
    split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true, not_true_eq_false] at * <;> omega


/-- The contractions of the arcs of the cycle `C_i`. -/
private theorem block_cycle {s k i : ℕ} (hs : 2 ≤ s) (hi : 1 ≤ i ∧ i ≤ s * k)
    (hdeg : ∀ v ∈ (blockSubgraph s k).verts, 2 * s < v.2 → (blockSubgraph s k).outDeg v = 1) :
    ∀ m, m ≤ 2 * s * k - 2 * s →
      ContractsAlong (quotBy (blockSubgraph s k) (bst s k i (2 * s + m)))
        ((List.range' (2 * s + 1) m).reverse.map
          (fun j => ((i, j), (i, if j = 2 * s * k then 1 else j + 1))))
        (quotBy (blockSubgraph s k) (bst s k i (2 * s))) := by
  have hn : 2 * s * k = 2 * (s * k) := by ring
  intro m
  induction m with
  | zero => intro _; simpa using ContractsAlong.nil _
  | succ m ih =>
    intro hm
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    have hj : 2 * s + 1 ≤ 2 * s + 1 + 1 * m ∧ 2 * s + 1 + 1 * m ≤ 2 * (s * k) := by omega
    obtain ⟨h, hc, heq⟩ := block_step hs hi hj hdeg
    rw [hn]
    have h2 : 2 * s + (m + 1) = 2 * s + 1 + 1 * m := by omega
    rw [h2]
    refine ContractsAlong.cons _ _ _ _ _ h hc ?_
    rw [heq, show 2 * s + 1 + 1 * m - 1 = 2 * s + m by omega, ← hn]
    exact ih (by omega)

/-- The contractions of `blockContractionArcs s k` for the cycles `C_1, …, C_t`. -/
private theorem block_all {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    (hdeg : ∀ v ∈ (blockSubgraph s k).verts, 2 * s < v.2 → (blockSubgraph s k).outDeg v = 1) :
    ∀ t, t ≤ s * k →
      ContractsAlong (quotBy (blockSubgraph s k) (bst s k 1 (2 * (s * k))))
        ((List.range' 1 t).flatMap (fun i =>
          (List.range' (2 * s + 1) (2 * s * k - 2 * s)).reverse.map
            (fun j => ((i, j), (i, if j = 2 * s * k then 1 else j + 1)))))
        (quotBy (blockSubgraph s k) (bst s k (t + 1) (2 * (s * k)))) := by
  have hn : 2 * s * k = 2 * (s * k) := by ring
  have hsk : 2 * s + 2 ≤ 2 * (s * k) := by nlinarith
  intro t
  induction t with
  | zero => intro _; simpa using ContractsAlong.nil _
  | succ t ih =>
    intro ht
    rw [List.range'_concat, List.flatMap_append, List.flatMap_singleton]
    refine ContractsAlong.append (ih (by omega)) ?_
    have hc := block_cycle hs (i := 1 + 1 * t) ⟨by omega, by omega⟩ hdeg (2 * s * k - 2 * s) le_rfl
    rw [show 2 * s + (2 * s * k - 2 * s) = 2 * (s * k) by omega,
      show 1 + 1 * t = t + 1 by omega] at hc
    rw [show 1 + 1 * t = t + 1 by omega]
    convert hc using 1
    apply quotBy_congr
    intro x hx
    obtain ⟨a, c⟩ := x
    rw [mem_blockSubgraph_verts] at hx
    simp only at hx
    unfold bst
    split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true, not_true_eq_false] at * <;> omega


/-- The renaming after all the contractions: for `k ≥ 2`, the vertices `v_{i,1}` and `v_{i,j}`
(`j > 2s`) are named `v_{i,2s+1}`; for `k = 1` nothing is contracted. -/
private def bfin (s k : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  if 2 ≤ k ∧ (x.2 = 1 ∨ 2 * s + 1 ≤ x.2) then (x.1, 2 * s + 1) else x

/-- The index of the vertex of `G_s` on the path `P_j` (`j ≤ 2s`), or `1` (`j > 2s`). -/
private def bJ (s j : ℕ) : ℕ := if j ≤ 2 * s then j else 1

private theorem block_decomp {s i : ℕ} (hs : 1 ≤ s) (hi : 1 ≤ i) :
    ∃ q r, 1 ≤ r ∧ r ≤ s ∧ i = q * s + r := by
  refine ⟨(i - 1) / s, (i - 1) % s + 1, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (i - 1) (by omega : 0 < s); omega
  · have := Nat.div_add_mod (i - 1) s
    rw [mul_comm] at this
    omega

private theorem blockIsoMap_block {s q r j : ℕ} (_hs : 1 ≤ s) (hr1 : 1 ≤ r) (hrs : r ≤ s) :
    blockIsoMap s (q * s + r, j) = (q + 1, (r, if j = 2 * s + 1 then 1 else j)) := by
  have hdiv : (q * s + r + s - 1) / s = q + 1 :=
    Nat.div_eq_of_lt_le (by rw [add_mul]; omega) (by rw [add_mul, add_mul]; omega)
  simp only [blockIsoMap, hdiv, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

private theorem block_q_lt {s k q r : ℕ} (hr1 : 1 ≤ r) (h : q * s + r ≤ s * k) : q + 1 ≤ k := by
  by_contra h'
  have : k * s ≤ q * s := Nat.mul_le_mul_right s (by omega)
  rw [mul_comm k s] at this
  omega

private theorem phi_block {s k q r j : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrs : r ≤ s)
    (hj1 : 1 ≤ j) (hj : j ≤ 2 * (s * k)) :
    blockIsoMap s (bfin s k (q * s + r, j)) = (q + 1, (r, bJ s j)) := by
  have hsk1 : k = 1 → s * k = s := fun h => by rw [h, mul_one]
  unfold bfin bJ
  split_ifs with h1 h2 h2
  · rw [blockIsoMap_block (by omega) hr1 hrs]; simp only [ite_true, Prod.mk.injEq, true_and]; omega
  · rw [blockIsoMap_block (by omega) hr1 hrs]; simp only [ite_true, Prod.mk.injEq, true_and]
  · rw [blockIsoMap_block (by omega) hr1 hrs]
    simp only at h1
    by_cases hk2 : 2 ≤ k
    · simp only [Prod.mk.injEq, true_and]; split_ifs <;> omega
    · have := hsk1 (by omega); simp only [Prod.mk.injEq, true_and]; split_ifs <;> omega
  · simp only at h1 h2
    by_cases hk2 : 2 ≤ k
    · omega
    · have := hsk1 (by omega); omega

private theorem bfin_eq_of_bJ {s k i j₁ j₂ : ℕ} (hk : 1 ≤ k) (hj₁ : 1 ≤ j₁ ∧ j₁ ≤ 2 * (s * k))
    (hj₂ : 1 ≤ j₂ ∧ j₂ ≤ 2 * (s * k)) (h : bJ s j₁ = bJ s j₂) : bfin s k (i, j₁) = bfin s k (i, j₂) := by
  have hsk1 : k = 1 → s * k = s := fun h => by rw [h, mul_one]
  unfold bfin bJ at *
  by_cases hk2 : 2 ≤ k
  · split_ifs at * <;> simp only [Prod.mk.injEq, true_and, and_true] at * <;> omega
  · have := hsk1 (by omega)
    split_ifs at * <;> simp only [Prod.mk.injEq, true_and, and_true] at * <;> omega


private theorem mem_disjCopies_arcs {s k : ℕ} {P Q : ℕ × (ℕ × ℕ)} :
    (P, Q) ∈ (disjCopies k (cylGrid s)).arcs ↔
      ∃ b, (1 ≤ b ∧ b ≤ k) ∧ ∃ e ∈ cylGridArcs s, P = (b, e.1) ∧ Q = (b, e.2) := by
  simp only [disjCopies, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨b, e⟩, ⟨hb, he⟩, h1, h2⟩
    exact ⟨b, hb, e, he, h1.symm, h2.symm⟩
  · rintro ⟨b, hb, e, he, h1, h2⟩
    exact ⟨(b, e), ⟨hb, he⟩, h1.symm, h2.symm⟩

/-- The arcs of `blockSubgraph s k` that are not contracted to loops give arcs of the copies of `G_s`. -/
private theorem block_fwd {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) (f : (ℕ × ℕ) × (ℕ × ℕ))
    (hf : f ∈ (blockSubgraph s k).arcs) (hne : bfin s k f.1 ≠ bfin s k f.2) :
    (blockIsoMap s (bfin s k f.1), blockIsoMap s (bfin s k f.2)) ∈ (disjCopies k (cylGrid s)).arcs := by
  have hsk1 : k = 1 → s * k = s := fun h => by rw [h, mul_one]
  have hk2 : 2 * s + 2 ≤ 2 * (s * k) → 2 ≤ k := by
    intro h; by_contra h'; have := hsk1 (by omega); omega
  rw [mem_blockSubgraph_arcs, mem_cylGridArcs] at hf
  obtain ⟨hcls, hkeep⟩ := hf
  rcases hcls with ⟨i, j, hi, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, hodd, rfl⟩ | ⟨i, j, hi, hj, hev, rfl⟩
  · obtain ⟨q, r, hr1, hrs, rfl⟩ := block_decomp (by omega : 1 ≤ s) hi.1
    have hq := block_q_lt hr1 hi.2
    simp only at hne ⊢
    rw [phi_block hs hk hr1 hrs hj.1 (by omega), phi_block hs hk hr1 hrs (by omega) (by omega)]
    rw [mem_disjCopies_arcs]
    refine ⟨q + 1, ⟨by omega, hq⟩, ?_⟩
    by_cases hj2 : j + 1 ≤ 2 * s
    · refine ⟨((r, j), (r, j + 1)), mem_cylGridArcs.2 (Or.inl ⟨r, j, ⟨hr1, hrs⟩, ⟨hj.1, by omega⟩, rfl⟩), ?_, ?_⟩
      · simp only [bJ]; rw [ite_eq_left (by omega)]
      · simp only [bJ]; rw [ite_eq_left hj2]
    · by_cases hj3 : j = 2 * s
      · refine ⟨((r, 2 * s), (r, 1)), mem_cylGridArcs.2 (Or.inr (Or.inl ⟨r, ⟨hr1, hrs⟩, rfl⟩)), ?_, ?_⟩
        · simp only [bJ]; rw [ite_eq_left (by omega), hj3]
        · simp only [bJ]; rw [ite_eq_right (by omega)]
      · exfalso; apply hne
        have := hk2 (by omega)
        unfold bfin; rw [ite_eq_left ⟨this, Or.inr (by omega)⟩, ite_eq_left ⟨this, Or.inr (by omega)⟩]
  · obtain ⟨q, r, hr1, hrs, rfl⟩ := block_decomp (by omega : 1 ≤ s) hi.1
    have hq := block_q_lt hr1 hi.2
    simp only at hne ⊢
    by_cases hk2' : 2 ≤ k
    · exfalso; apply hne
      unfold bfin
      rw [ite_eq_left ⟨hk2', Or.inr (by nlinarith)⟩, ite_eq_left ⟨hk2', Or.inl rfl⟩]
    · have h1 := hsk1 (by omega)
      rw [phi_block hs hk hr1 hrs (by omega) le_rfl, phi_block hs hk hr1 hrs le_rfl (by omega),
        mem_disjCopies_arcs]
      refine ⟨q + 1, ⟨by omega, hq⟩, ((r, 2 * s), (r, 1)),
        mem_cylGridArcs.2 (Or.inr (Or.inl ⟨r, ⟨hr1, hrs⟩, rfl⟩)), ?_, ?_⟩
      · simp only [bJ]; rw [ite_eq_left (by omega), h1]
      · simp only [bJ]; rw [ite_eq_left (by omega)]
  · simp only at hkeep hne ⊢
    have hkeep' : j ≤ 2 * s ∧ i % s ≠ 0 := by
      rcases hkeep with h | h
      · omega
      · rw [min_eq_left (by omega)] at h; exact h
    obtain ⟨q, r, hr1, hrs, rfl⟩ := block_decomp (by omega : 1 ≤ s) hi.1
    have hrs' : r < s := by
      rcases Nat.lt_or_ge r s with h | h
      · exact h
      · exfalso; apply hkeep'.2
        rw [show r = s by omega]; simp
    have hq := block_q_lt hr1 (show q * s + r ≤ s * k by omega)
    rw [phi_block hs hk hr1 hrs hj.1 (by omega), show q * s + r + 1 = q * s + (r + 1) by ring,
      phi_block hs hk (by omega) (by omega) hj.1 (by omega), mem_disjCopies_arcs]
    refine ⟨q + 1, ⟨by omega, hq⟩, ((r, j), (r + 1, j)),
      mem_cylGridArcs.2 (Or.inr (Or.inr (Or.inl ⟨r, j, ⟨hr1, by omega⟩, ⟨hj.1, by omega⟩, hodd, rfl⟩))),
      ?_, ?_⟩
    · simp only [bJ]; rw [ite_eq_left hkeep'.1]
    · simp only [bJ]; rw [ite_eq_left hkeep'.1]
  · simp only at hkeep hne ⊢
    have hkeep' : j ≤ 2 * s ∧ i % s ≠ 0 := by
      rcases hkeep with h | h
      · omega
      · rw [min_eq_right (by omega)] at h; exact h
    obtain ⟨q, r, hr1, hrs, rfl⟩ := block_decomp (by omega : 1 ≤ s) hi.1
    have hrs' : r < s := by
      rcases Nat.lt_or_ge r s with h | h
      · exact h
      · exfalso; apply hkeep'.2
        rw [show r = s by omega]; simp
    have hq := block_q_lt hr1 (show q * s + r ≤ s * k by omega)
    rw [phi_block hs hk hr1 hrs hj.1 (by omega), show q * s + r + 1 = q * s + (r + 1) by ring,
      phi_block hs hk (by omega) (by omega) hj.1 (by omega), mem_disjCopies_arcs]
    refine ⟨q + 1, ⟨by omega, hq⟩, ((r + 1, j), (r, j)),
      mem_cylGridArcs.2 (Or.inr (Or.inr (Or.inr ⟨r, j, ⟨hr1, by omega⟩, ⟨hj.1, by omega⟩, hev, rfl⟩))),
      ?_, ?_⟩
    · simp only [bJ]; rw [ite_eq_left hkeep'.1]
    · simp only [bJ]; rw [ite_eq_left hkeep'.1]


/-- The arcs of the copies of `G_s` come from arcs of `blockSubgraph s k`. -/
private theorem block_bwd {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) (x₁ x₂ : ℕ × ℕ)
    (hx₁ : x₁ ∈ (blockSubgraph s k).verts) (hx₂ : x₂ ∈ (blockSubgraph s k).verts)
    (h : (blockIsoMap s (bfin s k x₁), blockIsoMap s (bfin s k x₂)) ∈ (disjCopies k (cylGrid s)).arcs) :
    (bfin s k x₁, bfin s k x₂) ∈ (quotBy (blockSubgraph s k) (bfin s k)).arcs := by
  have hsk1 : k = 1 → s * k = s := fun h => by rw [h, mul_one]
  obtain ⟨i₁, j₁⟩ := x₁
  obtain ⟨i₂, j₂⟩ := x₂
  rw [mem_blockSubgraph_verts] at hx₁ hx₂
  simp only at hx₁ hx₂
  obtain ⟨q₁, r₁, hr₁, hrs₁, rfl⟩ := block_decomp (by omega : 1 ≤ s) hx₁.1.1
  obtain ⟨q₂, r₂, hr₂, hrs₂, rfl⟩ := block_decomp (by omega : 1 ≤ s) hx₂.1.1
  have hq₁ := block_q_lt hr₁ hx₁.1.2
  have hsk : s ≤ s * k := Nat.le_mul_of_pos_right s hk
  -- the distinctness, read off the images
  have hdist : (q₁ + 1, (r₁, bJ s j₁)) ≠ (q₂ + 1, (r₂, bJ s j₂)) →
      bfin s k (q₁ * s + r₁, j₁) ≠ bfin s k (q₂ * s + r₂, j₂) := by
    intro hne heq
    apply hne
    have := congrArg (blockIsoMap s) heq
    rwa [phi_block hs hk hr₁ hrs₁ hx₁.2.1 hx₁.2.2, phi_block hs hk hr₂ hrs₂ hx₂.2.1 hx₂.2.2] at this
  have hbJ : ∀ j, j ≤ 2 * s → bJ s j = j := fun j hj => by simp only [bJ]; rw [ite_eq_left hj]
  rw [phi_block hs hk hr₁ hrs₁ hx₁.2.1 hx₁.2.2, phi_block hs hk hr₂ hrs₂ hx₂.2.1 hx₂.2.2,
    mem_disjCopies_arcs] at h
  obtain ⟨b, hb, e, he, h1, h2⟩ := h
  rw [mem_cylGridArcs] at he
  rcases he with ⟨r, c, hr, hc, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, c, hr, hc, hodd, rfl⟩ | ⟨r, c, hr, hc, hev, rfl⟩ <;>
    simp only [Prod.mk.injEq] at h1 h2 <;> obtain ⟨hqb, hr₁e, hc₁⟩ := h1 <;>
    obtain ⟨hqb', hr₂e, hc₂⟩ := h2 <;> have hq : q₂ = q₁ := (by omega) <;> subst hq <;>
    subst r₁ <;> subst r₂
  · -- an arc of a cycle of `G_s`
    have hj₂ : j₂ = c + 1 := by
      simp only [bJ] at hc₂; split_ifs at hc₂ <;> omega
    subst hj₂
    refine mem_quotBy_arcs.2 ⟨⟨((q₂ * s + r, c), (q₂ * s + r, c + 1)), ?_, ?_, rfl⟩,
      hdist (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)⟩
    · rw [mem_blockSubgraph_arcs, mem_cylGridArcs]
      exact ⟨Or.inl ⟨_, c, hx₁.1, ⟨hc.1, by omega⟩, rfl⟩, Or.inl rfl⟩
    · exact bfin_eq_of_bJ hk ⟨hc.1, by omega⟩ hx₁.2 (by rw [hbJ c (by omega), hc₁])
  · -- the closing arc of a cycle of `G_s`
    have hj₁ : j₁ = 2 * s := by
      simp only [bJ] at hc₁; split_ifs at hc₁ <;> omega
    subst hj₁
    by_cases hk2 : 2 ≤ k
    · have h2s : 2 * s ≤ s * k := by nlinarith
      refine mem_quotBy_arcs.2 ⟨⟨((q₂ * s + r, 2 * s), (q₂ * s + r, 2 * s + 1)), ?_, rfl, ?_⟩,
        hdist (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)⟩
      · rw [mem_blockSubgraph_arcs, mem_cylGridArcs]
        exact ⟨Or.inl ⟨_, 2 * s, hx₁.1, ⟨by omega, by omega⟩, rfl⟩, Or.inl rfl⟩
      · exact bfin_eq_of_bJ hk ⟨by omega, by omega⟩ hx₂.2
          (by rw [hc₂]; simp only [bJ]; rw [ite_eq_right (by omega)])
    · have h1 := hsk1 (by omega)
      refine mem_quotBy_arcs.2 ⟨⟨((q₂ * s + r, 2 * s), (q₂ * s + r, 1)), ?_, rfl, ?_⟩,
        hdist (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)⟩
      · rw [mem_blockSubgraph_arcs, mem_cylGridArcs]
        refine ⟨Or.inr (Or.inl ⟨_, hx₁.1, ?_⟩), Or.inl rfl⟩
        rw [h1]
      · exact bfin_eq_of_bJ hk ⟨le_rfl, by omega⟩ hx₂.2 (by rw [hc₂, hbJ 1 (by omega)])
  · -- an arc of an odd path of `G_s`
    have hqk : q₂ * s + r + 1 ≤ s * k := by
      have : (q₂ + 1) * s ≤ k * s := Nat.mul_le_mul_right s hq₁
      rw [add_mul, mul_comm k s] at this; omega
    refine mem_quotBy_arcs.2 ⟨⟨((q₂ * s + r, c), (q₂ * s + r + 1, c)), ?_, ?_, ?_⟩,
      hdist (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)⟩
    · rw [mem_blockSubgraph_arcs, mem_cylGridArcs]
      refine ⟨Or.inr (Or.inr (Or.inl ⟨_, c, ⟨by omega, by omega⟩, ⟨hc.1, by omega⟩, hodd, rfl⟩)),
        Or.inr ⟨by dsimp only; omega, ?_⟩⟩
      dsimp only
      rw [min_eq_left (by omega), mul_comm q₂ s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact bfin_eq_of_bJ hk ⟨hc.1, by omega⟩ hx₁.2 (by rw [hbJ c (by omega), hc₁])
    · rw [show q₂ * s + r + 1 = q₂ * s + (r + 1) by ring]
      exact bfin_eq_of_bJ hk ⟨hc.1, by omega⟩ hx₂.2 (by rw [hbJ c (by omega), hc₂])
  · -- an arc of an even path of `G_s`
    have hqk : q₂ * s + r + 1 ≤ s * k := by
      have : (q₂ + 1) * s ≤ k * s := Nat.mul_le_mul_right s hq₁
      rw [add_mul, mul_comm k s] at this; omega
    refine mem_quotBy_arcs.2 ⟨⟨((q₂ * s + r + 1, c), (q₂ * s + r, c)), ?_, ?_, ?_⟩,
      hdist (by intro h; simp only [Prod.mk.injEq, true_and] at h; omega)⟩
    · rw [mem_blockSubgraph_arcs, mem_cylGridArcs]
      refine ⟨Or.inr (Or.inr (Or.inr ⟨_, c, ⟨by omega, by omega⟩, ⟨hc.1, by omega⟩, hev, rfl⟩)),
        Or.inr ⟨by dsimp only; omega, ?_⟩⟩
      dsimp only
      rw [min_eq_right (by omega), mul_comm q₂ s, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show q₂ * s + r + 1 = q₂ * s + (r + 1) by ring]
      exact bfin_eq_of_bJ hk ⟨hc.1, by omega⟩ hx₁.2 (by rw [hbJ c (by omega), hc₁])
    · exact bfin_eq_of_bJ hk ⟨hc.1, by omega⟩ hx₂.2 (by rw [hbJ c (by omega), hc₂])


/-- The map `blockIsoMap s` is an isomorphism from the contracted digraph onto `k` copies of `G_s`. -/
private theorem block_iso {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) :
    IsIsoBy (blockIsoMap s) (quotBy (blockSubgraph s k) (bfin s k)) (disjCopies k (cylGrid s)) := by
  have hsk : s ≤ s * k := Nat.le_mul_of_pos_right s hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_quotBy_verts.1 hy
    obtain ⟨i, j⟩ := x
    rw [mem_blockSubgraph_verts] at hx
    simp only at hx
    obtain ⟨q, r, hr1, hrs, rfl⟩ := block_decomp (by omega : 1 ≤ s) hx.1.1
    have hq := block_q_lt hr1 hx.1.2
    rw [Finset.mem_coe, phi_block hs hk hr1 hrs hx.2.1 hx.2.2]
    simp only [disjCopies, cylGrid, Finset.mem_product, Finset.mem_Icc, bJ]
    split_ifs <;> omega
  · intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨x₁, hx₁, rfl⟩ := mem_quotBy_verts.1 hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := mem_quotBy_verts.1 hy₂
    obtain ⟨i₁, j₁⟩ := x₁
    obtain ⟨i₂, j₂⟩ := x₂
    rw [mem_blockSubgraph_verts] at hx₁ hx₂
    simp only at hx₁ hx₂
    obtain ⟨q₁, r₁, hr₁, hrs₁, rfl⟩ := block_decomp (by omega : 1 ≤ s) hx₁.1.1
    obtain ⟨q₂, r₂, hr₂, hrs₂, rfl⟩ := block_decomp (by omega : 1 ≤ s) hx₂.1.1
    rw [phi_block hs hk hr₁ hrs₁ hx₁.2.1 hx₁.2.2, phi_block hs hk hr₂ hrs₂ hx₂.2.1 hx₂.2.2] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hq, hr, hj⟩ := heq
    have : q₁ = q₂ := by omega
    subst this
    subst hr
    exact bfin_eq_of_bJ hk hx₁.2 hx₂.2 hj
  · rintro ⟨b, ⟨r, c⟩⟩ hz
    simp only [Finset.mem_coe, disjCopies, cylGrid, Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨hb, hr, hc⟩ := hz
    have hbs : (b - 1) * s + s ≤ s * k := by
      have := Nat.mul_le_mul_right s (show b - 1 + 1 ≤ k by omega)
      rw [add_mul, one_mul, mul_comm k s] at this; exact this
    have hmem : ((b - 1) * s + r, c) ∈ (blockSubgraph s k).verts := by
      rw [mem_blockSubgraph_verts]
      exact ⟨⟨by omega, by omega⟩, hc.1, by omega⟩
    refine ⟨bfin s k ((b - 1) * s + r, c), mem_quotBy_verts.2 ⟨_, hmem, rfl⟩, ?_⟩
    rw [phi_block hs hk hr.1 hr.2 hc.1 (by omega)]
    simp only [bJ, ite_eq_left hc.2, Prod.mk.injEq, and_true]
    omega
  · intro y₁ hy₁ y₂ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := mem_quotBy_verts.1 hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := mem_quotBy_verts.1 hy₂
    constructor
    · intro h
      obtain ⟨⟨f, hf, h1, h2⟩, hne⟩ := mem_quotBy_arcs.1 h
      rw [← h1, ← h2]
      exact block_fwd hs hk f hf (by rwa [h1, h2])
    · exact block_bwd hs hk x₁ x₂ hx₁ hx₂

/-- The contractions of `blockContractionArcs s k`, in this order, are possible and give the renamed
digraph `quotBy (blockSubgraph s k) (bfin s k)`. -/
private theorem block_contracts {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k)
    (hdeg : ∀ v ∈ (blockSubgraph s k).verts, 2 * s < v.2 → (blockSubgraph s k).outDeg v = 1) :
    ContractsAlong (blockSubgraph s k) (blockContractionArcs s k)
      (quotBy (blockSubgraph s k) (bfin s k)) := by
  by_cases hk2 : 2 ≤ k
  · have hstart : quotBy (blockSubgraph s k) (bst s k 1 (2 * (s * k))) = blockSubgraph s k := by
      rw [quotBy_congr (ρ' := id), quotBy_id]
      intro x hx
      rw [mem_blockSubgraph_verts] at hx
      unfold bst
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    have hend : quotBy (blockSubgraph s k) (bst s k (s * k + 1) (2 * (s * k))) =
        quotBy (blockSubgraph s k) (bfin s k) := by
      apply quotBy_congr
      intro x hx
      rw [mem_blockSubgraph_verts] at hx
      unfold bst bfin
      split_ifs <;> (try simp only [Prod.mk.injEq, true_and, and_true, not_true_eq_false] at *) <;> omega
    have := block_all hs hk2 hdeg (s * k) le_rfl
    rw [hstart, hend] at this
    exact this
  · have hk1 : k = 1 := by omega
    subst hk1
    have hnil : blockContractionArcs s 1 = [] := by
      simp [blockContractionArcs]
    have hid : quotBy (blockSubgraph s 1) (bfin s 1) = blockSubgraph s 1 := by
      rw [quotBy_congr (ρ' := id), quotBy_id]
      intro x _
      unfold bfin
      rw [ite_eq_right (by omega)]; rfl
    rw [hnil, hid]
    exact ContractsAlong.nil _

theorem cor_strong_pattern.step_blocks (hbd : Paper.Statements.cor_strong_pattern.step_blocks_degrees) :
    Paper.Statements.cor_strong_pattern.step_blocks := by
  intro s k hs hk
  have hn : 2 * s * k = 2 * (s * k) := by ring
  have hsk : s ≤ s * k := Nat.le_mul_of_pos_right s hk
  refine ⟨?_, quotBy (blockSubgraph s k) (bfin s k),
    block_contracts hs hk (fun v hv hj => (hbd s k hs hk v hv hj).2), block_iso hs hk⟩
  ext e
  simp only [List.mem_toFinset, Finset.mem_filter, blockContractionArcs, List.mem_flatMap, List.mem_map,
    List.mem_reverse, List.mem_range'_1]
  rw [show (cylGrid (s * k)).arcs = cylGridArcs (s * k) from rfl, mem_cylGridArcs]
  constructor
  · rintro ⟨i, ⟨hi1, hi2⟩, j, ⟨hj1, hj2⟩, rfl⟩
    refine ⟨?_, rfl, by dsimp only; omega⟩
    split_ifs with h
    · exact Or.inr (Or.inl ⟨i, ⟨by omega, by omega⟩, by rw [h, hn]⟩)
    · exact Or.inl ⟨i, j, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨⟨i, j, hi, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, hodd, rfl⟩ | ⟨i, j, hi, hj, hev, rfl⟩,
      h1, h2⟩
    · dsimp only at h2
      refine ⟨i, ⟨by omega, by omega⟩, j, ⟨by omega, by omega⟩, ?_⟩
      rw [ite_eq_right (by omega)]
    · dsimp only at h2
      refine ⟨i, ⟨by omega, by omega⟩, 2 * (s * k), ⟨by omega, by omega⟩, ?_⟩
      rw [ite_eq_left hn.symm]
    · simp at h1
    · simp at h1


theorem fig_strong_pattern_blocks (hbl : Paper.Statements.cor_strong_pattern.step_blocks)
    (hbd : Paper.Statements.cor_strong_pattern.step_blocks_degrees) :
    Paper.Statements.fig_strong_pattern_blocks := by
  obtain ⟨-, G, hCA, hiso⟩ := hbl 2 2 le_rfl (by norm_num)
  refine ⟨?_, fun v hv hj => hbd 2 2 le_rfl (by norm_num) v hv (by omega), ?_, G, hCA, ?_, hiso⟩
  · show (cylGrid 4).arcs.filter (fun e => e.1.1 = e.2.1 ∨ (e.1.2 ≤ 2 * 2 ∧ min e.1.1 e.2.1 % 2 ≠ 0)) = _
    apply Finset.filter_congr
    intro e he
    rw [show (cylGrid 4).arcs = cylGridArcs 4 from rfl, mem_cylGridArcs] at he
    rcases he with ⟨i, j, hi, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hj, hodd, rfl⟩ | ⟨i, j, hi, hj, hev, rfl⟩
    · simp
    · simp
    · simp only
      rw [min_eq_left (by omega)]
      omega
    · simp only
      rw [min_eq_right (by omega)]
      omega
  · decide
  · rw [ContractsAlong.verts_eq hCA]
    decide

end Paper.Proofs
