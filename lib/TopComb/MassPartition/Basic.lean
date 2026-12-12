module

public import TopComb.MassPartition.Defs

/-!
# Basic properties of two-hyperplane equipartitions

Symmetry, nonzero normals, and half-space masses of an equipartition.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TopComb.MassPartition

variable {d : ℕ} {μ : Measure (E d)} {u v : E d} {a b : ℝ}

/-- Interchanging the two hyperplanes preserves an equipartition. -/
theorem IsEquipartition.swap (h : IsEquipartition μ u a v b) :
    IsEquipartition μ v b u a := by
  intro s t hs ht
  simpa only [and_comm] using h t s ht hs

/-- Each normal of an equipartition is nonzero. -/
theorem IsEquipartition.normal_left_ne_zero (h : IsEquipartition μ u a v b) : u ≠ 0 := by
  intro hu
  rcases le_total 0 a with ha | ha
  · have hh := h 1 1 (by decide) (by decide)
    have hn : ¬0 < -a := by linarith
    norm_num [hu, hn] at hh
    exact (ENNReal.inv_ne_zero.mpr (by norm_num)) hh.symm
  · have hh := h (-1) 1 (by decide) (by decide)
    have hn : ¬0 < a := by linarith
    norm_num [hu, hn] at hh
    exact (ENNReal.inv_ne_zero.mpr (by norm_num)) hh.symm

/-- Each normal of an equipartition is nonzero. -/
theorem IsEquipartition.normal_right_ne_zero (h : IsEquipartition μ u a v b) : v ≠ 0 :=
  h.swap.normal_left_ne_zero

/-- If the other hyperplane has zero mass, an equipartition bisects the measure. -/
theorem IsEquipartition.halfspace_left [IsProbabilityMeasure μ]
    (h : IsEquipartition μ u a v b) (hv : μ {x | inner ℝ v x = b} = 0) :
    μ.real {x | a < inner ℝ u x} = 1 / 2 := by
  let P := {x : E d | a < inner ℝ u x ∧ b < inner ℝ v x}
  let N := {x : E d | a < inner ℝ u x ∧ inner ℝ v x < b}
  have hP : μ.real P = 1 / 4 := by
    rw [measureReal_def, show μ P = 1 / 4 by
      simpa [P, sub_pos] using h 1 1 (by decide) (by decide)]
    norm_num
  have hN : μ.real N = 1 / 4 := by
    rw [measureReal_def, show μ N = 1 / 4 by
      simpa [N, neg_sub, sub_pos] using h 1 (-1) (by decide) (by decide)]
    norm_num
  have hcu : Measurable (fun x : E d => inner ℝ u x) := by fun_prop
  have hcv : Measurable (fun x : E d => inner ℝ v x) := by fun_prop
  have hPm : MeasurableSet P :=
    (measurableSet_lt measurable_const hcu).inter
      (measurableSet_lt measurable_const hcv)
  have hNm : MeasurableSet N :=
    (measurableSet_lt measurable_const hcu).inter
      (measurableSet_lt hcv measurable_const)
  have hdisj : Disjoint P N := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact lt_asymm hx.2 hy.2
  have hsub : P ∪ N ⊆ {x | a < inner ℝ u x} := by
    rintro x (hx | hx) <;> exact hx.1
  have hnull : μ ({x | a < inner ℝ u x} \ (P ∪ N)) = 0 := by
    refine measure_mono_null ?_ hv
    rintro x ⟨hx, hy⟩
    change inner ℝ v x = b
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hy (Or.inr ⟨hx, hlt⟩)
    · exact hy (Or.inl ⟨hx, hgt⟩)
  calc
    μ.real {x | a < inner ℝ u x} =
        μ.real ({x | a < inner ℝ u x} \ (P ∪ N)) +
          μ.real ({x | a < inner ℝ u x} ∩ (P ∪ N)) :=
      (measureReal_sdiff_add_inter (hPm.union hNm)).symm
    _ = μ.real (P ∪ N) := by
      rw [inter_eq_right.2 hsub, measureReal_def, hnull, ENNReal.toReal_zero, zero_add]
    _ = 1 / 2 := by rw [measureReal_union hdisj hNm, hP, hN]; norm_num

/-- The analogous bisection statement for the second hyperplane. -/
theorem IsEquipartition.halfspace_right [IsProbabilityMeasure μ]
    (h : IsEquipartition μ u a v b) (hu : μ {x | inner ℝ u x = a} = 0) :
    μ.real {x | b < inner ℝ v x} = 1 / 2 := h.swap.halfspace_left hu

end TopComb.MassPartition
