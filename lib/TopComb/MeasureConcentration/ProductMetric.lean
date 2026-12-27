module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential integrals of Lipschitz functions on products

Let `P` and `Q` be probability measures on metric spaces `X` and `Y`. Suppose that
`∫ exp (l g) dP ≤ a` for all integrable functions `g` on `X` with Lipschitz constant `1` and mean
`0`, and `∫ exp (l g) dQ ≤ b` for those on `Y`. Then `∫ exp (l f) ≤ a b` for all integrable
functions `f` on `X × Y` with mean `0` and Lipschitz constant `1` for the sum of the metrics. In the
language of the Laplace functional, the functional of a product is at most the product of the
functionals. The function `f` is written as the sum of `f x y - g y` and `g y`, where `g y` is the
mean of `f` over `X`.

* `TopComb.lintegral_exp_mul_prod_le`: this inequality.

## References

* M. Ledoux, *The concentration of measure phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2001, Section 1.6.
* J. Matoušek, *Lectures on Discrete Geometry*, notes to Section 14.3.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace TopComb

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace X]
  [MeasurableSpace Y] [OpensMeasurableSpace X]

/-- **The Laplace functional of a product** (J. Matoušek, *Lectures on Discrete Geometry*, notes to
Section 14.3). If `∫ exp (l g) dP ≤ a` and `∫ exp (l g) dQ ≤ b` for the integrable functions `g`
with Lipschitz constant `1` and mean `0` on the two factors, then `∫ exp (l f) ≤ a b` for the
integrable functions `f` with mean `0` on the product that have the Lipschitz constant `1` for the
sum of the two metrics. -/
theorem lintegral_exp_mul_prod_le {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {l : ℝ} {a b : ℝ≥0∞}
    (ha : ∀ g : X → ℝ, LipschitzWith 1 g → Integrable g P → ∫ x, g x ∂P = 0 →
      ∫⁻ x, ENNReal.ofReal (Real.exp (l * g x)) ∂P ≤ a)
    (hb : ∀ g : Y → ℝ, LipschitzWith 1 g → Integrable g Q → ∫ y, g y ∂Q = 0 →
      ∫⁻ y, ENNReal.ofReal (Real.exp (l * g y)) ∂Q ≤ b)
    {f : X × Y → ℝ} (hf : ∀ p q, |f p - f q| ≤ dist p.1 q.1 + dist p.2 q.2)
    (hi : Integrable f (P.prod Q)) (h0 : ∫ p, f p ∂P.prod Q = 0) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (l * f p)) ∂P.prod Q ≤ a * b := by
  -- the function `f` is integrable on every slice
  have hslice : ∀ y, Integrable (fun x => f (x, y)) P := by
    obtain ⟨y₀, hy₀⟩ := hi.prod_left_ae.exists
    intro y
    have hL : LipschitzWith 1 fun x => f (x, y) := LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      simpa using hf (x, y) (x', y)
    refine (hy₀.norm.add (integrable_const (dist y y₀))).mono'
      hL.continuous.measurable.aestronglyMeasurable (.of_forall fun x => ?_)
    have h1 := hf (x, y) (x, y₀)
    simp only [dist_self, zero_add] at h1
    have h2 := abs_sub_abs_le_abs_sub (f (x, y)) (f (x, y₀))
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  set g : Y → ℝ := fun y => ∫ x, f (x, y) ∂P with hg
  have hgL : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun y y' => by
    rw [Real.dist_eq, NNReal.coe_one, one_mul, hg, ← integral_sub (hslice y) (hslice y'),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := dist y y') (.of_forall fun x => ?_)).trans
      (by simp)
    simpa using hf (x, y) (x, y')
  have hgi : Integrable g Q := hi.integral_prod_right
  have hg0 : ∫ y, g y ∂Q = 0 := by rw [hg, ← integral_prod_symm _ hi, h0]
  have hm : AEMeasurable (fun p => ENNReal.ofReal (Real.exp (l * f p))) (P.prod Q) :=
    (hi.aemeasurable.const_mul l).exp.ennreal_ofReal
  rw [lintegral_prod_symm _ hm]
  calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (l * f (x, y))) ∂P ∂Q
      ≤ ∫⁻ y, a * ENNReal.ofReal (Real.exp (l * g y)) ∂Q := by
        refine lintegral_mono fun y => ?_
        have h1 : ∀ x, ENNReal.ofReal (Real.exp (l * f (x, y))) =
            ENNReal.ofReal (Real.exp (l * (f (x, y) - g y))) *
              ENNReal.ofReal (Real.exp (l * g y)) := fun x => by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          congr 2
          ring
        simp only [h1]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        refine ha (fun x => f (x, y) - g y) (LipschitzWith.of_dist_le_mul fun x x' => ?_)
          ((hslice y).sub (integrable_const _)) ?_
        · rw [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_right]
          simpa using hf (x, y) (x', y)
        · rw [integral_sub (hslice y) (integrable_const _)]
          simp [hg]
    _ = a * ∫⁻ y, ENNReal.ofReal (Real.exp (l * g y)) ∂Q :=
        lintegral_const_mul'' _ (hgi.aemeasurable.const_mul l).exp.ennreal_ofReal
    _ ≤ a * b := by gcongr; exact hb g hgL hgi hg0

end TopComb
