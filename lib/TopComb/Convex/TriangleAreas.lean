module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TopComb.Subdivisions.Representation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# The area of a triangle

* `TopComb.volume_real_convexHull_triangle`: **the area of the triangle** with the vertices `u`,
  `v`, `w` in the Euclidean plane is half of the absolute value of the determinant with the rows
  `v - u` and `w - u`. The vertices may lie on a line.

The formula is reduced to the triangle with the vertices `0`, `e₀`, `e₁` by the linear map that
sends `e₀` to `v - u` and `e₁` to `w - u`.
-/

@[expose] public section

open MeasureTheory TopComb.Subdivisions
open Set (range)

namespace TopComb

/-- The set of the points with nonnegative coordinates `x`, `y` and `x + y ≤ 1`. -/
private def cornerTriangle : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

private theorem volume_cornerTriangle : volume.real cornerTriangle = 1 / 2 := by
  have hc : IsClosed {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have h1 : volume cornerTriangle = volume {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage hc.measurableSet.nullMeasurableSet
  have h2 (x : ℝ) : volume (Prod.mk x ⁻¹' {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) x := by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx,
        show Prod.mk x ⁻¹' {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} =
        Set.Icc 0 (1 - x) from ?_, Real.volume_Icc, sub_zero]
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨-, h, h'⟩; exact ⟨h, by linarith⟩
      · rintro ⟨h, h'⟩; exact ⟨hx.1, h, by linarith⟩
    · rw [Set.indicator_of_notMem hx, show Prod.mk x ⁻¹' {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
        x.1 + x.2 ≤ 1} = ∅ from ?_, measure_empty]
      refine Set.eq_empty_of_forall_notMem fun y hy => hx ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
      exact ⟨hy.1, by linarith [hy.2.1, hy.2.2]⟩
  rw [measureReal_def, h1, Measure.volume_eq_prod, Measure.prod_apply hc.measurableSet]
  simp_rw [h2]
  rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  · rw [intervalIntegral.integral_sub (by simp) (by simp), integral_id,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  · exact (by fun_prop : Continuous fun x : ℝ => 1 - x).continuousOn.integrableOn_compact
      isCompact_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun x hx => ?_)
    simpa using hx.2

/-- **The area of a triangle** in the Euclidean plane. -/
theorem volume_real_convexHull_triangle (u v w : EuclideanSpace ℝ (Fin 2)) :
    volume.real (convexHull ℝ {u, v, w}) =
      |(v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)| / 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![v 0 - u 0, w 0 - u 0; v 1 - u 1, w 1 - u 1] with hM
  have hrange : ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) = range ![u, v, w] := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty]; rfl
  have hset : WithLp.toLp 2 ⁻¹' convexHull ℝ {u, v, w} =
      (fun x => x + u.ofLp) '' (Matrix.toLin' M '' cornerTriangle) := by
    ext x
    rw [Set.mem_preimage, hrange, mem_convexHull_range_iff, Set.image_image]
    constructor
    · rintro ⟨c, hc⟩
      have h1 := hc.sum_eq
      have h2 := hc.sum_smul
      rw [Fin.sum_univ_three] at h1 h2
      have h3 (i : Fin 2) : c 0 * u i + c 1 * v i + c 2 * w i = x i := by
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z i) h2
      refine ⟨![c 1, c 2], ⟨hc.nonneg 1, hc.nonneg 2, ?_⟩, ?_⟩
      · change c 1 + c 2 ≤ 1
        linarith [hc.nonneg 0]
      · ext i
        change Matrix.toLin' M ![c 1, c 2] i + u i = x i
        rw [← h3 i, show c 0 = 1 - c 1 - c 2 by linarith]
        fin_cases i <;> simp [hM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · rintro ⟨c, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨![1 - c 0 - c 1, c 0, c 1], ⟨?_, ?_, ?_⟩⟩
      · intro i
        fin_cases i
        · change 0 ≤ 1 - c 0 - c 1; linarith
        · exact h1
        · exact h2
      · rw [Fin.sum_univ_three]
        change 1 - c 0 - c 1 + c 0 + c 1 = 1
        ring
      · rw [Fin.sum_univ_three]
        ext i
        fin_cases i <;> simp [hM, dotProduct, Fin.sum_univ_two] <;> ring
  have hK : IsCompact (convexHull ℝ {u, v, w}) := (Set.toFinite _).isCompact_convexHull ℝ
  have h0 := (PiLp.volume_preserving_toLp (Fin 2)).measureReal_preimage
    hK.measurableSet.nullMeasurableSet
  rw [← h0, hset, measureReal_def, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, ENNReal.toReal_mul, ← measureReal_def, volume_cornerTriangle,
    LinearMap.det_toLin', ENNReal.toReal_ofReal (abs_nonneg _), hM, Matrix.det_fin_two_of]
  rw [mul_one_div]
  congr 2
  ring

end TopComb
