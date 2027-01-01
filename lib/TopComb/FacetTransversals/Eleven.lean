module

public import TopComb.FacetTransversals.ElevenSigns

/-!
# Lower facets of the eleven-point lift

The integer signs on complements in `ElevenSigns` are those of the ordinary
rational divided differences and interpolation residuals.
-/

@[expose] public section

open Finset

namespace TopComb.FacetTransversals

open ElevenSigns

private theorem selection (T : Finset (Fin 11)) {d : ℕ} (hT : #T = d) :
    ∃ t ∈ selections d, t.Nodup ∧ t.toFinset = T := by
  let t := (List.finRange 11).filter (· ∈ T)
  have he : t.toFinset = T := by ext; simp [t]
  have ht : t.Nodup := (List.nodup_finRange _).filter _
  refine ⟨t, List.mem_sublistsLen.2 ⟨List.filter_sublist, ?_⟩, ht, he⟩
  rwa [← List.toFinset_card_of_nodup ht, he]

private theorem pr_eq (i) {t : List (Fin 11)} (h : t.Nodup) :
    factorList i t = rowProduct i t.toFinset := (List.prod_toFinset _ h).symm

private theorem num_eq {t : List (Fin 11)} (h : t.Nodup) :
    differenceList t = scaledDifference t.toFinset := by
  simp only [differenceList, pr_eq _ h, scaledDifference]

private theorem test_passes {t : List (Fin 11)} (h : t.Nodup) (ht : lowerTest t.toFinset) :
    admissibleList t = true := by
  unfold admissibleList
  rw [List.all_eq_true]
  intro i hi
  have he : (t.erase i).toFinset = t.toFinset.erase i := by
    ext j
    simp [h.mem_erase_iff]
  rw [decide_eq_true_eq, num_eq (h.erase _), pr_eq _ (h.erase _), he]
  exact ht i (List.mem_toFinset.2 hi)

private theorem noZeros : ∀ T ∈ univ.powersetCard 4, scaledDifference T ≠ 0 := by
  intro T hT
  obtain ⟨t, ht, hn, rfl⟩ := selection T (mem_powersetCard.1 hT).2
  have hh := List.all_eq_true.1 all_nonzero t ht
  rw [decide_eq_true_eq, num_eq hn] at hh
  exact hh

private theorem checked : ∀ T ∈ univ.powersetCard 5, lowerTest T → univ \ T ∈ elevenList := by
  intro T hT h
  obtain ⟨t, ht, hn, rfl⟩ := selection T (mem_powersetCard.1 hT).2
  have hh := List.all_eq_true.1 all_checked t ht
  simpa [test_passes hn h] using hh

private theorem denom_eq (i : Fin 11) : wholeDenom i = rowProduct i (univ.erase i) := by
  revert i
  decide +kernel

private theorem weight_mul (i : Fin 11) :
    (scaledWeight i : ℚ) * wholeDenom i = 3628800 * elevenHeight i := by
  revert i
  decide +kernel

private theorem product_ne {i : Fin 11} {S : Finset (Fin 11)} (hi : i ∉ S) :
    rowProduct i S ≠ 0 := prod_ne_zero_iff.2 fun _ hj => sub_ne_zero.2 fun h =>
  hi ((Fin.ext (Int.ofNat_injective h)).symm ▸ hj)

private theorem split_product {i : Fin 11} {U : Finset (Fin 11)} (hi : i ∈ U) :
    rowProduct i (univ \ U) * rowProduct i (U.erase i) = wholeDenom i := by
  have he : univ \ U ∪ U.erase i = univ.erase i := by
    ext j
    by_cases h : j = i <;> simp [h, hi]; tauto
  have hd : Disjoint (univ \ U) (U.erase i) :=
    disjoint_left.2 fun j hj h => (mem_sdiff.1 hj).2 (mem_erase.1 h).2
  rw [denom_eq, ← he, rowProduct, rowProduct, rowProduct, prod_union hd]

private theorem numerator_eq (T : Finset (Fin 11)) :
    scaledDifference T = ∑ i, scaledWeight i * rowProduct i T := by
  have he : (univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [he]
  norm_num [scaledWeight, scaledDifference]
  ring

private theorem numerator_diff (U : Finset (Fin 11)) :
    (scaledDifference (univ \ U) : ℚ) = 3628800 * rationalDiff elevenHeight U := by
  rw [numerator_eq, ← sum_subset (subset_univ U) (by
    intro i _ hi
    have he : rowProduct i (univ \ U) = 0 :=
      prod_eq_zero (mem_sdiff.2 ⟨mem_univ _, hi⟩) (sub_self _)
    rw [he, mul_zero]), Int.cast_sum, rationalDiff, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hn : (rowProduct i (U.erase i) : ℚ) ≠ 0 := by
    exact_mod_cast product_ne (notMem_erase i U)
  have hprod : (rowProduct i (U.erase i) : ℚ) =
      ∏ j ∈ U.erase i, ((i.val : ℚ) - j.val) := by simp [rowProduct]
  rw [← hprod, ← mul_div_assoc, eq_div_iff hn, ← Int.cast_mul,
    mul_assoc, split_product hi, Int.cast_mul, weight_mul]

private theorem test_lower (U : Finset (Fin 11)) :
    lowerTest (univ \ U) ↔ LowerFacet elevenHeight U := by
  unfold lowerTest LowerFacet
  simp only [mem_sdiff, mem_univ, true_and]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have he : (univ \ U).erase i = univ \ insert i U := by
    ext j
    simp
  have hn : (rowProduct i (univ \ insert i U) : ℚ) ≠ 0 := by
    exact_mod_cast product_ne (by simp : i ∉ univ \ insert i U)
  have hp := split_product (mem_insert_self i U)
  rw [erase_insert hi] at hp
  rw [he, ← hp, ← Int.cast_pos (R := ℚ)]
  simp only [Int.cast_mul, numerator_diff]
  have he' : (rowProduct i U : ℚ) = ∏ j ∈ U, ((i.val : ℚ) - j.val) := by simp [rowProduct]
  rw [← he']
  let D := rationalDiff elevenHeight (insert i U)
  let P := (rowProduct i (univ \ insert i U) : ℚ)
  let Q := (rowProduct i U : ℚ)
  change 0 < 3628800 * D * (P * Q) * P ↔ 0 < D * Q
  rw [show 3628800 * D * (P * Q) * P = 3628800 * P ^ 2 * (D * Q) by ring]
  exact mul_pos_iff_of_pos_left (mul_pos (by norm_num) (sq_pos_of_ne_zero hn))

theorem eleven_lower : LowerList 6 elevenHeight elevenList := by
  refine ⟨fun U h => ?_, fun B h => ?_, fun B h => (listedEleven B h).1⟩
  · have hn := noZeros (univ \ U)
      (mem_powersetCard.2 ⟨subset_univ _, by simp [card_sdiff_of_subset (subset_univ U), h]⟩)
    intro he
    have hh := numerator_diff U
    rw [he, mul_zero] at hh
    exact hn (by exact_mod_cast hh)
  rw [← test_lower]
  refine ⟨fun h => (listedEleven B h).2, fun ht => ?_⟩
  have hh := checked (univ \ B)
    (mem_powersetCard.2 ⟨subset_univ _, by simp [card_sdiff_of_subset (subset_univ B), h]⟩) ht
  simpa using hh
end TopComb.FacetTransversals
