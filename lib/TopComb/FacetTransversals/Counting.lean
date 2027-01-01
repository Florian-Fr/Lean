module

public import TopComb.FacetTransversals.Blocks

/-!
# Counting transversals by blocks

For the lower bound of Lemma 5.2 of arXiv:2407.19693 it is enough to have a
facet of alternating vertices in each block and every union of consecutive
pairs from distinct blocks. The argument allows additional facets.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

variable {m b d k : ℕ}

/-- Indices of the blocks containing fewer than `d` members of the transversal. -/
def light (T : Finset (Fin m × Fin b)) (d : ℕ) :=
  univ.filter fun i => #{j : Fin b | (i, j) ∈ T} < d

theorem count_of_light {T : Finset (Fin m × Fin b)} (h : #(light T d) ≤ k) :
    m * d - k * d ≤ #T := by
  let S := fun i : Fin m => univ.filter fun j : Fin b => (i, j) ∈ T
  have hc : ∑ i, #(S i) = #T := by
    rw [← card_sigma]
    refine card_nbij' (fun p => (p.1, p.2)) (fun p => ⟨p.1, p.2⟩) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      exact (mem_filter.1 (mem_sigma.1 hp).2).2
    exact fun p hp => mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hp⟩⟩
  have hl : ∑ _i ∈ univ \ light T d, d ≤ ∑ i, #(S i) := by
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (univ \ light T d)))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h' => (mem_sdiff.1 hi).2 (mem_filter.2 ⟨mem_univ _, h'⟩)
  rw [hc, sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin, Nat.sub_mul] at hl
  exact (Nat.sub_le_sub_left (Nat.mul_le_mul_right d h) _).trans hl

/-- Every light block has an uncovered adjacent pair if the even positions of
the block form a facet. The positions in each block start at zero. -/
theorem pair_of_light {T : Finset (Fin m × Fin b)} (hb : b + 1 = 2 * d)
    (i : Fin m) (hi : i ∈ light T d) (h : ∃ j : Fin b, Even j.val ∧ (i, j) ∈ T) :
    ∃ u v : Fin b, u.val + 1 = v.val ∧ (i, u) ∉ T ∧ (i, v) ∉ T := by
  obtain ⟨e, ⟨r, hr⟩, he⟩ := h
  by_contra! hpair
  let A := univ.filter fun j => (i, j) ∈ T
  have hsel (j : Fin d) :
      ∃ a ∈ A, 2 * j.val ≤ a.val + (if j.val > r then 1 else 0) ∧
        a.val ≤ 2 * j.val + (if j.val < r then 1 else 0) := by
    rcases lt_trichotomy j.val r with hj | hj | hj
    · let u : Fin b := ⟨2 * j.val, by omega⟩
      let v : Fin b := ⟨2 * j.val + 1, by omega⟩
      by_cases hu : (i, u) ∈ T
      · exact ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩, by dsimp [u]; omega, by dsimp [u]; omega⟩
      exact ⟨v, mem_filter.2 ⟨mem_univ _, hpair u v rfl hu⟩,
        by dsimp [v]; omega, by simp [v, hj]⟩
    · exact ⟨e, mem_filter.2 ⟨mem_univ _, he⟩, by omega, by omega⟩
    · let u : Fin b := ⟨2 * j.val - 1, by omega⟩
      let v : Fin b := ⟨2 * j.val, by omega⟩
      by_cases hu : (i, u) ∈ T
      · exact ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩,
          by dsimp [u]; split_ifs <;> omega, by dsimp [u]; omega⟩
      exact ⟨v, mem_filter.2 ⟨mem_univ _, hpair u v (by dsimp [u, v]; omega) hu⟩,
        by dsimp [v]; omega, by dsimp [v]; omega⟩
  choose f hf hlo hhi using hsel
  have hinj : Function.Injective f := by
    intro u v huv
    have hu := hlo u
    have hv := hlo v
    have hu' := hhi u
    have hv' := hhi v
    split_ifs at hu hv hu' hv' <;> omega
  have hcard := card_le_card (show univ.image f ⊆ A from image_subset_iff.2 fun j _ => hf j)
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
  exact (mem_filter.1 hi).2.not_ge hcard

/-- **Block counting bound**, the lower bound of Lemma 5.2 of arXiv:2407.19693.
The pair and alternating facets suffice even if the family has other members. -/
theorem block_lower {T : Finset (Fin m × Fin b)} (hb : b + 1 = 2 * d) (hk : 2 ≤ k)
    (hlocal : ∀ i : Fin m, ∃ j : Fin b, Even j.val ∧ (i, j) ∈ T)
    (hpairs : ∀ (A : Finset (Fin m)) (u v : Fin m → Fin b), #A = k →
      (∀ i ∈ A, (u i).val + 1 = (v i).val) → ∃ p ∈ pairBlocks A u v, p ∈ T) :
    m * d - (k - 1) * d ≤ #T := by
  apply count_of_light
  by_contra! hbad
  obtain ⟨A, ha, hc⟩ := exists_subset_card_eq (show k ≤ #(light T d) by omega)
  have : NeZero b := ⟨by omega⟩
  choose! u v hadj hu hv using fun i hi => pair_of_light hb i (ha hi) (hlocal i)
  obtain ⟨p, hp, ht⟩ := hpairs A u v hc hadj
  obtain ⟨i, hi, rfl | rfl⟩ := mem_pairBlocks.1 hp
  · exact hu i hi ht
  exact hv i hi ht

end TopComb.FacetTransversals
