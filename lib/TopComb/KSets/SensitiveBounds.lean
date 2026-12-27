module

public import TopComb.KSets.LevelBounds
public import TopComb.KSets.LevelSampling

@[expose] public section

/-!
# Bounds for k-facets from bounds for halving facets

Suppose that `n` points in general position in `ℝ^d` have at most `B n ^ e` halving facets, for all
`n`. By `TopComb.KSets.maxKFacets_le_two_mul` they have at most `2 B (2 n + d) ^ e` `k`-facets, for
every `k`. A bound that takes `k` into account is `C B n ^ ⌊d/2⌋ (k + 1) ^ (e - ⌊d/2⌋)`, where `C`
depends only on `d`. For `e = d` this is the bound from Clarkson's theorem on levels, and for
`e < d` it is better by the factor `(k + 1) ^ (d - e)`.

The `k`-facets are the vertices of two levels in the dual arrangement. The number of vertices of
level `k` is bounded by the numbers in small subarrangements, see
`TopComb.KSets.ncard_vertices_level_eq_le_of_forall_subset`, and for these the first bound is used.

## Main results

* `TopComb.KSets.one_le_maxHalvingFacets_self`: `d` points have a halving facet.
* `TopComb.KSets.maxKFacets_le_of_forall_maxHalvingFacets_le`: the bound above, with the constant
  `TopComb.KSets.sensitiveConstant d`.

## References

* P. K. Agarwal, B. Aronov, T. M. Chan, M. Sharir, *On levels in arrangements of lines, segments,
  planes, and triangles*, Discrete Comput. Geom. 19 (1998).
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Theorem 11.1.1.
-/

noncomputable section

open Module Finset EuclideanSpace Real TopComb.AffineArrangement TopComb.Vertical

namespace TopComb.KSets

variable {ι : Type*} {d n k : ℕ}

/-- `d ≥ 1` points in general position in `ℝ^d` form a halving facet: the hyperplane through them
has no points on both sides. -/
theorem one_le_maxHalvingFacets_self (hd : 0 < d) : 1 ≤ maxHalvingFacets d d := by
  obtain ⟨p, hp, h⟩ := exists_ncard_halvingFacets_eq d d
  rw [← h, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos (Set.toFinite _)]
  obtain ⟨f, hf, h0⟩ := exists_sideForm hd hp (T := univ) (card_fin d)
  refine ⟨univ, by simp, f, hf, h0, ?_⟩
  simp [h0]

/-- The constant in `maxKFacets_le_of_forall_maxHalvingFacets_le`. -/
def sensitiveConstant (d : ℕ) : ℝ :=
  4 * levelSamplingConstant d * (d + 2 : ℝ) ^ d + 12 * (d : ℝ) ^ d

theorem sensitiveConstant_pos (d : ℕ) : 0 < sensitiveConstant d := by
  have := levelSamplingConstant_pos d
  unfold sensitiveConstant
  positivity

/-- A bound for the vertices of level `k` in subarrangements. -/
private theorem ncard_level_subset_le {e B : ℝ} (he : e ≤ (d + 1 : ℕ)) (hB0 : 0 ≤ B)
    (hB : ∀ n, (maxHalvingFacets (d + 1) n : ℝ) ≤ B * (n : ℝ) ^ e)
    {q : ι → EuclideanSpace ℝ (Fin (d + 1))} (h1 : InGeneralPosition q)
    (h2 : InGeneralPosition fun i => (splitLast d (q i)).1) (H : Finset ι)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : u = up d ∨ u = -up d) (k : ℕ) :
    ({v | (zeroIndices (fun i : H => dualForms q i) v).card = d + 1 ∧
      level (fun i : H => dualForms q i) u v = k}.ncard : ℝ) ≤
        2 * B * (k + 1 : ℝ) ^ e * ((d + 1 : ℕ) + 2 : ℝ) ^ (d + 1) *
          (#H / (k + 1 : ℝ) + 1) ^ (d + 1) := by
  let q' : H → EuclideanSpace ℝ (Fin (d + 1)) := fun i => q i
  have hq1 : InGeneralPosition q' := h1.comp_injective Subtype.val_injective
  have hq2 : InGeneralPosition fun i => (splitLast d (q' i)).1 :=
    h2.comp_injective Subtype.val_injective
  have hk : (0 : ℝ) < k + 1 := by positivity
  rcases Set.eq_empty_or_nonempty {v | (zeroIndices (dualForms q') v).card = d + 1 ∧
    level (dualForms q') u v = k} with h0 | ⟨v, h3, h4⟩
  · change (Set.ncard {v | (zeroIndices (dualForms q') v).card = d + 1 ∧
      level (dualForms q') u v = k} : ℝ) ≤ _
    rw [h0, Set.ncard_empty, Nat.cast_zero]
    positivity
  -- there are more than `k` points in `H`
  have hH : k + 1 ≤ #H := by
    have h5 : level (dualForms q') u v + (zeroIndices (dualForms q') v).card ≤ Fintype.card H :=
      level_add_card_le
    rw [Fintype.card_coe] at h5
    omega
  have h5 : {v | (zeroIndices (dualForms q') v).card = d + 1 ∧
      level (dualForms q') u v = k}.ncard ≤ 2 * maxHalvingFacets (d + 1) (2 * #H + (d + 1)) := by
    have h6 := ncard_kFacets_le_two_mul hq1 k
    rw [ncard_kFacets_eq_ncard_vertices hq1 hq2, Nat.card_eq_fintype_card, Fintype.card_coe] at h6
    rcases hu with rfl | rfl
    · exact (Nat.le_add_right _ _).trans h6
    · exact (Nat.le_add_left _ _).trans h6
  set X : ℝ := ((2 * #H + (d + 1) : ℕ) : ℝ) with hX
  have hXk : (k + 1 : ℝ) ≤ X := by
    rw [hX]
    exact_mod_cast (show k + 1 ≤ 2 * #H + (d + 1) by omega)
  have h6 : (1 : ℝ) ≤ X / (k + 1) := (one_le_div hk).2 hXk
  have h7 : X / (k + 1) ≤ ((d + 1 : ℕ) + 2 : ℝ) * (#H / (k + 1 : ℝ) + 1) := by
    rw [div_le_iff₀ hk, mul_assoc, add_mul (_ / _), div_mul_cancel₀ _ hk.ne', hX]
    push_cast
    have : (0 : ℝ) ≤ (#H : ℝ) * d := by positivity
    have : (0 : ℝ) ≤ (k : ℝ) * d := by positivity
    nlinarith
  have h8 : X ^ e ≤ (k + 1 : ℝ) ^ e *
      (((d + 1 : ℕ) + 2 : ℝ) * (#H / (k + 1 : ℝ) + 1)) ^ (d + 1) := by
    calc X ^ e = ((k + 1 : ℝ) * (X / (k + 1))) ^ e := by rw [mul_div_cancel₀ _ hk.ne']
      _ = (k + 1 : ℝ) ^ e * (X / (k + 1)) ^ e := mul_rpow hk.le (by positivity)
      _ ≤ (k + 1 : ℝ) ^ e * (X / (k + 1)) ^ (d + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← rpow_natCast]
          exact rpow_le_rpow_of_exponent_le h6 he
      _ ≤ _ := by gcongr
  calc _ ≤ 2 * (maxHalvingFacets (d + 1) (2 * #H + (d + 1)) : ℝ) := by exact_mod_cast h5
    _ ≤ 2 * (B * X ^ e) := mul_le_mul_of_nonneg_left (hB _) two_pos.le
    _ ≤ 2 * (B * ((k + 1 : ℝ) ^ e *
        (((d + 1 : ℕ) + 2 : ℝ) * (#H / (k + 1 : ℝ) + 1)) ^ (d + 1))) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **Bounds for halving facets give bounds for `k`-facets** that are sensitive to `k`: if any `n`
points in general position in `ℝ^d` have at most `B n ^ e` halving facets, `e ≤ d`, then any `n`
points in general position have at most `C B n ^ ⌊d/2⌋ (k + 1) ^ (e - ⌊d/2⌋)` `k`-facets, where `C`
depends only on `d`. -/
theorem maxKFacets_le_of_forall_maxHalvingFacets_le {e B : ℝ} (he : e ≤ d)
    (hB : ∀ n, (maxHalvingFacets d n : ℝ) ≤ B * (n : ℝ) ^ e) (n k : ℕ) :
    (maxKFacets d n k : ℝ) ≤
      sensitiveConstant d * B * (n : ℝ) ^ (d / 2) * (k + 1 : ℝ) ^ (e - (d / 2 : ℕ)) := by
  have hB0 : 0 ≤ B := by simpa using (Nat.cast_nonneg _).trans (hB 1)
  have hC := levelSamplingConstant_pos d
  obtain ⟨p, hp, h⟩ := exists_ncard_kFacets_eq d n k
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [← h, Set.eq_empty_iff_forall_notMem.2 fun F hF => (pos_of_mem_kFacets hF).ne' rfl,
      Set.ncard_empty, Nat.cast_zero]
    have := sensitiveConstant_pos 0
    positivity
  rcases k.eq_zero_or_pos with rfl | hk
  · -- the bound from Clarkson's theorem
    have h1 := maxKFacets_le_pow d n 0
    rw [zero_add, one_pow, mul_one] at h1
    have h2 : 1 ≤ B * (d : ℝ) ^ d := by
      have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      calc (1 : ℝ) ≤ maxHalvingFacets d d := by exact_mod_cast one_le_maxHalvingFacets_self hd
        _ ≤ B * (d : ℝ) ^ e := hB d
        _ ≤ B * (d : ℝ) ^ d := by
          rw [← rpow_natCast (d : ℝ) d]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h3 he) hB0
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (d / 2) := by positivity
    rw [Nat.cast_zero, zero_add, one_rpow, mul_one]
    calc (maxKFacets d n 0 : ℝ) ≤ 12 * (n : ℝ) ^ (d / 2) := by exact_mod_cast h1
      _ ≤ 12 * (n : ℝ) ^ (d / 2) * (B * (d : ℝ) ^ d) := le_mul_of_one_le_right (by positivity) h2
      _ = 12 * (d : ℝ) ^ d * B * (n : ℝ) ^ (d / 2) := by ring
      _ ≤ _ := by
        unfold sensitiveConstant
        gcongr
        exact le_add_of_nonneg_left (by positivity)
  obtain _ | d := d
  · exact absurd hd (lt_irrefl 0)
  obtain ⟨A, h1, h2⟩ := exists_linearEquiv_inGeneralPosition hp
  set q : Fin n → EuclideanSpace ℝ (Fin (d + 1)) := fun i => A (p i)
  have hf := isGeneralPosition_verticalForm h1 h2
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have key : ∀ u : EuclideanSpace ℝ (Fin (d + 1)), u = up d ∨ u = -up d →
      ({v | (zeroIndices (dualForms q) v).card = d + 1 ∧ level (dualForms q) u v = k}.ncard : ℝ) ≤
        levelSamplingConstant (d + 1) *
          (2 * B * (k + 1 : ℝ) ^ e * ((d + 1 : ℕ) + 2 : ℝ) ^ (d + 1)) *
            (n / (k + 1 : ℝ)) ^ ((d + 1) / 2) := by
    intro u hu
    have hu' : AffineArrangement.IsNonvertical (dualForms q) u := by
      rcases hu with rfl | rfl
      exacts [isNonvertical_verticalForm q, (isNonvertical_verticalForm q).neg]
    have h3 := ncard_vertices_level_eq_le_of_forall_subset (by simp) hf hu' hk
      (N := 2 * B * (k + 1 : ℝ) ^ e * ((d + 1 : ℕ) + 2 : ℝ) ^ (d + 1)) (by positivity) fun H => by
        rw [finrank_euclideanSpace_fin]
        exact ncard_level_subset_le he hB0 hB h1 h2 H hu k
    rwa [finrank_euclideanSpace_fin, Fintype.card_fin] at h3
  have h3 : (maxKFacets (d + 1) n k : ℝ) = _ := congrArg Nat.cast
    ((h.symm.trans (ncard_kFacets_affineEquiv A.toAffineEquiv p k).symm).trans
      (ncard_kFacets_eq_ncard_vertices h1 h2 k))
  rw [h3, Nat.cast_add]
  refine (add_le_add (key _ (.inl rfl)) (key _ (.inr rfl))).trans ?_
  rw [rpow_sub hk1, rpow_natCast, div_pow]
  calc _ = 4 * levelSamplingConstant (d + 1) * ((d + 1 : ℕ) + 2 : ℝ) ^ (d + 1) * B *
        (n : ℝ) ^ ((d + 1) / 2) * ((k + 1 : ℝ) ^ e / (k + 1 : ℝ) ^ ((d + 1) / 2)) := by ring
    _ ≤ _ := by
      unfold sensitiveConstant
      gcongr
      exact le_add_of_nonneg_right (by positivity)

end TopComb.KSets
