module

public import SplittingLoops.Inscribed
public import SplittingLoops.Necklace
public import TopComb.Loops.Splitting

/-!
# Rectifiable loops

Theorems 3.1 and 3.2 and the remark after Theorem 3.1 of arXiv:1806.02484. A rectifiable loop
admits an equal-length partition with zero displacement in each class. A simple rectifiable loop
in three dimensions has an inscribed parallelogram whose opposite pairs of arcs have equal total
length; in the plane, it has an inscribed rectangle with this property.
-/

@[expose] public section

noncomputable section
open Set Finset TopComb TopComb.Necklace TopComb.Loops

namespace SplittingLoops

/--
Theorem 3.1 of arXiv:1806.02484 for every `r ≥ 2`. Each class has zero total displacement and
equal total arc length, so translations concatenate its pieces into a closed loop.
-/
theorem theorem_3_1 (d r : ℕ) (hr : 2 ≤ r) (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (hc : ContinuousOn γ (Icc 0 1)) (h01 : γ 0 = γ 1)
    (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ∃ t : Fin ((r - 1) * (d + 1) + 2) → ℝ, IsCutSeq t ∧
      ∃ T : Fin ((r - 1) * (d + 1) + 1) → Fin r,
        (∀ i, ∑ j ∈ univ.filter (fun j ↦ T j = i),
          (γ (t j.succ) - γ (t j.castSucc)) = 0) ∧
        ∀ i i', ∑ j ∈ univ.filter (fun j ↦ T j = i), arcLen γ (t j.castSucc) (t j.succ) =
          ∑ j ∈ univ.filter (fun j ↦ T j = i'), arcLen γ (t j.castSucc) (t j.succ) :=
  equalLength_closed_partition_of_splits d r (by omega) (splits (by omega)) γ hc h01 hbv

/--
The remark after Theorem 3.1 of arXiv:1806.02484: a simple rectifiable loop in three dimensions
has an inscribed parallelogram with distinct vertices whose opposite pairs of arcs have equal
total length. The final arc passes through the identified endpoints of the parameter interval.
-/
theorem exists_inscribed_parallelogram_equal_opposite_arcs
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : IsSimpleLoop γ)
    (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ∃ t, Inscribes γ IsParallelogram t ∧
      arcLen γ (t 0) (t 1) + arcLen γ (t 2) (t 3) =
        arcLen γ (t 1) (t 2) + (arcLen γ (t 3) 1 + arcLen γ 0 (t 0)) := by
  have hne : γ 0 ≠ γ (1 / 2 : ℝ) := by
    intro h
    have hh := hγ.injOn (by constructor <;> norm_num) (by constructor <;> norm_num) h
    norm_num at hh
  have hL : 0 < cumulativeLength γ 1 := by
    rw [cumulativeLength_one]
    exact arcLen_pos_of_ne γ hbv (by constructor <;> norm_num)
      (by constructor <;> norm_num) hne
  obtain ⟨t, ht, hbal⟩ := exists_inscribed_parallelogram_of_auxiliary γ hγ
    (cumulativeLength γ) (continuousOn_cumulativeLength γ hγ.continuousOn hbv)
    (by simpa only [cumulativeLength_zero, sub_zero] using ne_of_gt hL)
  refine ⟨t, ht, ?_⟩
  have hlen (i j : Fin 4) (hij : i ≤ j) :
      arcLen γ (t i) (t j) = cumulativeLength γ (t j) - cumulativeLength γ (t i) :=
    arcLen_eq_sub γ hbv (ht.2.1 i).1 (ht.1 hij) (ht.2.1 j).2
  rw [hlen 0 1 (by decide), hlen 2 3 (by decide), hlen 1 2 (by decide),
    arcLen_eq_sub γ hbv (ht.2.1 3).1 (ht.2.1 3).2 le_rfl,
    arcLen_eq_sub γ hbv le_rfl (ht.2.1 0).1 (ht.2.1 0).2]
  linarith

/--
Theorem 3.2 of arXiv:1806.02484: a simple rectifiable planar loop has an inscribed nondegenerate
rectangle whose opposite pairs of arcs have equal total length. The final arc passes through the
identified endpoints of the parameter interval.
-/
theorem theorem_3_2 (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (hγ : IsSimpleLoop γ)
    (hbv : BoundedVariationOn γ (Icc 0 1)) :
    ∃ t, Inscribes γ IsRectangle t ∧
      arcLen γ (t 0) (t 1) + arcLen γ (t 2) (t 3) =
        arcLen γ (t 1) (t 2) + (arcLen γ (t 3) 1 + arcLen γ 0 (t 0)) := by
  have hne : γ 0 ≠ γ (1 / 2 : ℝ) := by
    intro h
    have hh := hγ.injOn (by constructor <;> norm_num) (by constructor <;> norm_num) h
    norm_num at hh
  have hL : 0 < cumulativeLength γ 1 := by
    rw [cumulativeLength_one]
    exact arcLen_pos_of_ne γ hbv (by constructor <;> norm_num)
      (by constructor <;> norm_num) hne
  obtain ⟨t, ht, hbal⟩ := exists_inscribed_rectangle_of_auxiliary γ hγ
    (cumulativeLength γ) (continuousOn_cumulativeLength γ hγ.continuousOn hbv)
    (by simpa only [cumulativeLength_zero, sub_zero] using ne_of_gt hL)
  refine ⟨t, ht, ?_⟩
  have hlen (i j : Fin 4) (hij : i ≤ j) :
      arcLen γ (t i) (t j) = cumulativeLength γ (t j) - cumulativeLength γ (t i) :=
    arcLen_eq_sub γ hbv (ht.2.1 i).1 (ht.1 hij) (ht.2.1 j).2
  rw [hlen 0 1 (by decide), hlen 2 3 (by decide), hlen 1 2 (by decide),
    arcLen_eq_sub γ hbv (ht.2.1 3).1 (ht.2.1 3).2 le_rfl,
    arcLen_eq_sub γ hbv le_rfl (ht.2.1 0).1 (ht.2.1 0).2]
  linarith

end SplittingLoops
