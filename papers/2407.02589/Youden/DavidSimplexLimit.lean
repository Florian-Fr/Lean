module

public import Youden.DavidConcentration
public import Youden.DavidKernel

/-! # The asymptotic simplex correction to David's integral -/

@[expose] public section

noncomputable section
namespace Youden

open MeasureTheory Filter
open scoped Topology

private theorem integrable_simplexKernel {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    Integrable (fun x => (1 + c * simplexSquareSum x) ^ (-((d:ℝ)+1)/2)) (simplexProb d) := by
  apply Integrable.of_bound (C:=1)
  · have cont : Continuous (fun x : Pt (d+1) => 1 + c*simplexSquareSum x) := by
      unfold simplexSquareSum
      fun_prop
    exact (cont.rpow_const (fun x => Or.inl (by linarith [mul_nonneg hc (simplexSquareSum_nonneg x)]))).aestronglyMeasurable
  · filter_upwards with x
    have bs : 0 ≤ c * simplexSquareSum x := mul_nonneg hc (simplexSquareSum_nonneg x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1+c*simplexSquareSum x) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) d])

/-- The integrated kernel error splits into the absolute concentration
error and a term controlled by the second moment of the squared length. -/
theorem simplexKernelExpectation_error (c : ℝ) (hc : 0 ≤ c) (d : ℕ) :
    |simplexKernelExpectation c d - Real.exp (-c)| ≤
      (c/2)*(∫ x, |simplexDeviation d x| ∂simplexProb d) + (c^2/2)*(24/((d:ℝ)+1)) := by
  let m := (d:ℝ)+1
  let K (x : Pt (d+1)) := (1+c*simplexSquareSum x)^(-m/2)
  have hK : Integrable K (simplexProb d) := integrable_simplexKernel hc d
  have h₁ := (integrable_simplexDeviation d).abs.const_mul (c/2)
  have h₂ := (integrable_simplexSquareSum_sq d).const_mul ((c^2/2)*m)
  have point (x : Pt (d+1)) : |K x - Real.exp (-c)| ≤
      (c/2)*|simplexDeviation d x| + ((c^2/2)*m)*simplexSquareSum x ^ 2 := by
    have bound := david_kernel_bound_general (d+1) hc (simplexSquareSum_nonneg x)
    simp only [Nat.cast_add, Nat.cast_one] at bound
    change |K x - Real.exp (-c)| ≤ c/2 * |simplexDeviation d x| + m*(c*simplexSquareSum x)^2/2 at bound
    convert bound using 1
    ring
  calc
    |simplexKernelExpectation c d - Real.exp (-c)| = |∫ x, K x - Real.exp (-c) ∂simplexProb d| := by
      rw [integral_sub hK (integrable_const _), integral_const, probReal_univ, one_smul]
      rfl
    _ ≤ ∫ x, |K x - Real.exp (-c)| ∂simplexProb d := abs_integral_le_integral_abs
    _ ≤ ∫ x, (c/2)*|simplexDeviation d x| + ((c^2/2)*m)*simplexSquareSum x ^ 2 ∂simplexProb d :=
      integral_mono (hK.sub (integrable_const _)).abs (h₁.add h₂) point
    _ = (c/2)*(∫ x, |simplexDeviation d x| ∂simplexProb d) + (c^2/2)*(m*(∫ x, simplexSquareSum x ^ 2 ∂simplexProb d)) := by
      rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, mul_assoc]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (simplexSquareSum_scaled_secondMoment_le d) (by positivity)) _

/-- For fixed `c ≥ 0`, the rescaled shape factor on the sequence of uniform
simplex laws tends to `exp (-c)`. -/
theorem tendsto_simplexKernelExpectation (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (simplexKernelExpectation c) atTop (𝓝 (Real.exp (-c))) := by
  have lim := (tendsto_simplexDeviation_abs.const_mul (c/2)).add (tendsto_simplex_error_bound.const_mul (c^2/2))
  rw [mul_zero, mul_zero, add_zero] at lim
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [lim (Iio_mem_nhds hε)] with d hd
  exact (simplexKernelExpectation_error c hc d).trans_lt hd

/-- The correction in the one-positive case is `e⁻¹`. -/
theorem tendsto_simplexExpectation : Tendsto simplexExpectation atTop (𝓝 (Real.exp (-1))) := by
  rw [← show simplexKernelExpectation 1 = simplexExpectation from funext simplexKernelExpectation_one]
  exact tendsto_simplexKernelExpectation 1 zero_le_one

end Youden
