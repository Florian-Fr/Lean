module

public import Youden.DavidSimplexMoments
public import Mathlib.Probability.Moments.Variance

/-! # Concentration of the squared length of a uniform simplex point -/

@[expose] public section

noncomputable section
namespace Youden

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Deviation of `m ∑ W_i²` from its limit 2, with `m=d+1`. -/
def simplexDeviation (d : ℕ) (x : Pt (d+1)) : ℝ := ((d:ℝ)+1)*simplexSquareSum x - 2

theorem integrable_simplexDeviation (d : ℕ) : Integrable (simplexDeviation d) (simplexProb d) :=
  ((integrable_simplexSquareSum d).const_mul ((d:ℝ)+1)).sub (integrable_const 2)

private theorem deviation_sq (d : ℕ) (x : Pt (d+1)) :
    simplexDeviation d x ^ 2 = ((d:ℝ)+1)^2 * simplexSquareSum x ^ 2 -
      (4*((d:ℝ)+1))*simplexSquareSum x + 4 := by
  unfold simplexDeviation
  ring

theorem integrable_simplexDeviation_sq (d : ℕ) : Integrable (fun x => simplexDeviation d x ^ 2) (simplexProb d) := by
  simp only [deviation_sq]
  exact (((integrable_simplexSquareSum_sq d).const_mul _).sub ((integrable_simplexSquareSum d).const_mul _)).add (integrable_const _)

/-- Exact mean square deviation, including the one-coordinate simplex. -/
theorem integral_simplexDeviation_sq (d : ℕ) :
    (∫ x, simplexDeviation d x ^ 2 ∂simplexProb d) = 4*((d:ℝ)^2+d+6)/((d+2)*(d+3)*(d+4)) := by
  simp only [deviation_sq]
  have h₁ := (integrable_simplexSquareSum_sq d).const_mul (((d:ℝ)+1)^2)
  have h₂ := (integrable_simplexSquareSum d).const_mul (4*((d:ℝ)+1))
  have hs : Integrable (fun x => ((d:ℝ)+1)^2 * simplexSquareSum x ^ 2 -
    4*((d:ℝ)+1)*simplexSquareSum x) (simplexProb d) := h₁.sub h₂
  rw [integral_add hs (integrable_const 4), integral_sub h₁ h₂,
    integral_const_mul, integral_const_mul, integral_simplexSquareSum_sq, integral_simplexSquareSum]
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

theorem simplexDeviation_secondMoment_le (d : ℕ) :
    (∫ x, simplexDeviation d x ^ 2 ∂simplexProb d) ≤ 24/((d:ℝ)+1) := by
  rw [integral_simplexDeviation_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem simplexSquareSum_scaled_secondMoment_le (d : ℕ) :
    ((d:ℝ)+1) * (∫ x, simplexSquareSum x ^ 2 ∂simplexProb d) ≤ 24/((d:ℝ)+1) := by
  rw [integral_simplexSquareSum_sq, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- The first absolute deviation is controlled by the square root of the
mean square deviation. -/
theorem simplexDeviation_abs_le (d : ℕ) :
    (∫ x, |simplexDeviation d x| ∂simplexProb d) ≤ Real.sqrt (24/((d:ℝ)+1)) := by
  let f (x : Pt (d+1)) := |simplexDeviation d x|
  have hL : MemLp f 2 (simplexProb d) := (memLp_two_iff_integrable_sq
    (integrable_simplexDeviation d).abs.aestronglyMeasurable).2 (by
      simpa only [sq_abs] using integrable_simplexDeviation_sq d)
  have h := variance_nonneg f (simplexProb d)
  rw [variance_eq_sub hL] at h
  change 0 ≤ (∫ x, |simplexDeviation d x| ^ 2 ∂simplexProb d) - (∫ x, |simplexDeviation d x| ∂simplexProb d)^2 at h
  simp only [sq_abs] at h
  exact Real.le_sqrt_of_sq_le ((sub_nonneg.mp h).trans (simplexDeviation_secondMoment_le d))

theorem tendsto_simplex_error_bound :
    Tendsto (fun d : ℕ => 24/((d:ℝ)+1)) atTop (𝓝 0) := by
  simpa only [mul_zero,mul_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (24:ℝ)

theorem tendsto_simplexDeviation_abs :
    Tendsto (fun d : ℕ => ∫ x, |simplexDeviation d x| ∂simplexProb d) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) simplexDeviation_abs_le
  exact (Real.sqrt_zero ▸ Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_simplex_error_bound)

/-- As the number of coordinates grows, `m ∑ W_i²` tends to 2 in probability
for the uniform simplex laws on their respective dimensions. -/
theorem simplexSquareSum_in_probability {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun d : ℕ => (simplexProb d).real {x | ε ≤ |simplexDeviation d x|}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun d => ?_)
    (show Tendsto (fun d : ℕ => (∫ x, |simplexDeviation d x| ∂simplexProb d) / ε) _ _ by
      simpa only [zero_div] using tendsto_simplexDeviation_abs.div_const ε)
  apply (le_div_iff₀ hε).2
  rw [mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => abs_nonneg (simplexDeviation d x))
    (integrable_simplexDeviation d).abs ε

end Youden
