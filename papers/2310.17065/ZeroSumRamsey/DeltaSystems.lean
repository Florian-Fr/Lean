module

public import ZeroSumRamsey.StarsAndMatchings

/-!
# Zero-sum matchings and prescribed cores

The matching bound of Y. Caro, *On zero-sum delta systems and multiple copies of
hypergraphs* (1991). Each block of `k` edges contributes zero modulo `k`. Adjoining
a prescribed core to each edge gives a zero-sum sunflower.
-/

@[expose] public section

open Finset

namespace ZeroSumRamsey

variable {α : Type*} {r k t : ℕ}

private theorem matching_block_on (hk : 0 < k) (hr : 0 < r)
    (c : {e : Finset α // e.card = r} → ZMod k) (S : Finset α)
    (hS : (r + 1) * k - 1 ≤ S.card) :
    ∃ A : Fin k → {e : Finset α // e.card = r}, (∀ i, (A i).val ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (A i).val (A j).val) ∧ ∑ i, c (A i) = 0 := by
  obtain ⟨f⟩ : Nonempty (Fin ((r + 1) * k - 1) ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  let g := f.trans (Function.Embedding.subtype (· ∈ S))
  let F (e : {e : Finset (Fin ((r + 1) * k - 1)) // e.card = r}) :
      {e : Finset α // e.card = r} := ⟨e.val.map g, by rw [card_map, e.property]⟩
  obtain ⟨B, _, hd, hz⟩ := disjoint_matching_zero hk hr (c ∘ F)
  refine ⟨F ∘ B, ?_, fun i j hij ↦ (disjoint_map g).mpr (hd i j hij), hz⟩
  intro i x hx
  obtain ⟨y, _, rfl⟩ := mem_map.mp hx
  exact (f y).property

private theorem matching_card [DecidableEq α] (A : Fin t → {e : Finset α // e.card = r})
    (hd : ∀ i j, i ≠ j → Disjoint (A i).val (A j).val) :
    (univ.biUnion fun i ↦ (A i).val).card = r * t := by
  rw [card_biUnion (fun i _ j _ hij ↦ hd i j hij),
    sum_congr rfl (fun i _ ↦ (A i).property)]
  simp [Nat.mul_comm]

/-- The matching assertion of Caro (1991) on a specified set of vertices.
The number of edges can be any multiple of the modulus. -/
theorem matching_zero_of_dvd_on (hk : 0 < k) (hr : 0 < r) (ht : k ∣ t)
    (c : {e : Finset α // e.card = r} → ZMod k) (S : Finset α)
    (hS : r * t + k - 1 ≤ S.card) :
    ∃ A : Fin t → {e : Finset α // e.card = r}, (∀ i, (A i).val ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (A i).val (A j).val) ∧ ∑ i, c (A i) = 0 := by
  classical
  obtain ⟨b, rfl⟩ := ht
  induction b generalizing S with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ b ih =>
    rw [Nat.mul_succ] at hS ⊢
    rw [Nat.mul_add] at hS
    obtain ⟨A, hA, hAd, hAz⟩ := matching_block_on hk hr c S
      (by rw [Nat.add_mul, one_mul]; omega)
    let U := univ.biUnion fun i ↦ (A i).val
    have hU : U ⊆ S := biUnion_subset.mpr (fun i _ ↦ hA i)
    obtain ⟨B, hB, hBd, hBz⟩ := ih (S \ U)
      (by rw [card_sdiff_of_subset hU, show U.card = r * k from matching_card A hAd]; omega)
    have hm (i : Fin (k * b)) (j : Fin k) : Disjoint (B i).val (A j).val :=
      disjoint_left.mpr fun x hi hj ↦
        (mem_sdiff.mp (hB i hi)).2 (show x ∈ U from mem_biUnion.mpr ⟨j, mem_univ j, hj⟩)
    refine ⟨Fin.append B A, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact (hB i).trans sdiff_subset
      | right j => rw [Fin.append_right]; exact hA j
    · intro i j h
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact hBd _ _ (fun e ↦ h (congrArg (Fin.castAdd _) e))
      · exact hm _ _
      · exact (hm _ _).symm
      · exact hAd _ _ (fun e ↦ h (congrArg (Fin.natAdd _) e))
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hAz, hBz, add_zero]

/-- Below the matching threshold, count the marked vertices of each edge modulo
`k`, with at most `k − 1` marked vertices in the whole set. -/
theorem matching_coloring_no_zero [Fintype α] (hk : 0 < k) (hr : 0 < r) (ht : 0 < t)
    (hn : Fintype.card α < r * t + k - 1) :
    ∃ c : {e : Finset α // e.card = r} → ZMod k,
      ∀ A : Fin t → {e : Finset α // e.card = r},
        (∀ i j, i ≠ j → Disjoint (A i).val (A j).val) → ∑ i, c (A i) ≠ 0 := by
  classical
  obtain ⟨M, _, hM⟩ := exists_subset_card_eq
    (show min (Fintype.card α) (k - 1) ≤ (univ : Finset α).card by
      rw [card_univ]; exact min_le_left _ _)
  refine ⟨fun e ↦ ((e.val ∩ M).card : ZMod k), fun A hd ↦ ?_⟩
  let U := univ.biUnion fun i ↦ (A i).val
  have hU : U.card = r * t := matching_card A hd
  have hu := card_le_univ (U ∪ M)
  have hi := card_union_add_card_inter U M
  have hl : 0 < (U ∩ M).card := by
    have := Nat.mul_pos hr ht
    omega
  have hb : (U ∩ M).card < k := by
    have h : (U ∩ M).card ≤ M.card := card_le_card inter_subset_right
    omega
  have hc : (U ∩ M).card = ∑ i, ((A i).val ∩ M).card := by
    unfold U
    rw [biUnion_inter, card_biUnion]
    exact fun i _ j _ hij ↦ disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left (hd i j hij))
  rw [← Nat.cast_sum, ← hc, ne_eq, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ hb.not_ge (Nat.le_of_dvd hl h)

/-- Caro's matching threshold (1991). For positive `t` divisible by `k`, every coloring
of the `r`-sets modulo `k` has a zero-sum matching of size `t` precisely when the number
of vertices is at least `rt + k − 1`. -/
theorem matching_zero_iff (α : Type*) [Fintype α] (hk : 0 < k) (hr : 0 < r)
    (ht : 0 < t) (hd : k ∣ t) :
    (∀ c : {e : Finset α // e.card = r} → ZMod k,
      ∃ A : Fin t → {e : Finset α // e.card = r}, Function.Injective A ∧
        (∀ i j, i ≠ j → Disjoint (A i).val (A j).val) ∧ ∑ i, c (A i) = 0) ↔
      r * t + k - 1 ≤ Fintype.card α := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨c, hc⟩ := matching_coloring_no_zero hk hr ht hn
    obtain ⟨A, _, hdis, hz⟩ := h c
    exact hc A hdis hz
  · intro hn c
    obtain ⟨A, _, hdis, hz⟩ :=
      matching_zero_of_dvd_on hk hr hd c univ (by simpa using hn)
    refine ⟨A, ?_, hdis, hz⟩
    intro i j he
    by_contra h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (A i).val.card by rw [(A i).property]; exact hr)
    exact disjoint_left.mp (hdis i j h) hx (he ▸ hx)

/-- Prescribed-core consequence of Caro's matching bound (1991). For an `r`-uniform
sunflower with `t` petals and prescribed core `C`, it suffices to have
`|C| + (r − |C|)t + k − 1` vertices when `k` divides `t`. -/
theorem sunflower_zero_prescribed_core [DecidableEq α] (hk : 0 < k) (ht : k ∣ t)
    (c : {e : Finset α // e.card = r} → ZMod k) (S C : Finset α) (hC : C ⊆ S)
    (hr : C.card < r) (hS : C.card + (r - C.card) * t + k - 1 ≤ S.card) :
    ∃ A : Fin t → {e : Finset α // e.card = r}, Function.Injective A ∧
      (∀ i, C ⊆ (A i).val ∧ (A i).val ⊆ S) ∧
      (∀ i j, i ≠ j → (A i).val ∩ (A j).val = C) ∧ ∑ i, c (A i) = 0 := by
  let F (p : {e : Finset α // e.card = r - C.card}) (h : Disjoint C p.val) :
      {e : Finset α // e.card = r} :=
    ⟨C ∪ p.val, by rw [card_union_of_disjoint h, p.property, Nat.add_sub_of_le hr.le]⟩
  let d (p : {e : Finset α // e.card = r - C.card}) :=
    if h : Disjoint C p.val then c (F p h) else 0
  obtain ⟨B, hB, hdis, hz⟩ := matching_zero_of_dvd_on hk (Nat.sub_pos_of_lt hr)
    ht d (S \ C) (by rw [card_sdiff_of_subset hC]; omega)
  have hd (i : Fin t) : Disjoint C (B i).val :=
    disjoint_right.mpr fun _ hx ↦ (mem_sdiff.mp (hB i hx)).2
  let A (i : Fin t) := F (B i) (hd i)
  have hi (i j : Fin t) (h : i ≠ j) : (A i).val ∩ (A j).val = C := by
    change (C ∪ (B i).val) ∩ (C ∪ (B j).val) = C
    rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp (hdis i j h), union_empty]
  refine ⟨A, ?_, fun i ↦ ⟨subset_union_left, union_subset hC ((hB i).trans sdiff_subset)⟩,
    hi, ?_⟩
  · intro i j he
    by_contra h
    have hcard := congrArg Finset.card (hi i j h)
    rw [he, inter_self, (A j).property] at hcard
    exact hr.ne hcard.symm
  · exact (sum_congr rfl (fun i _ ↦ (dite_eq_left (hd i)).symm)).trans hz

end ZeroSumRamsey
