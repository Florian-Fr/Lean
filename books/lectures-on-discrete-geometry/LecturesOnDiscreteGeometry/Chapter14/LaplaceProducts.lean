module

public import LecturesOnDiscreteGeometry.Chapter14.LaplaceFunctional
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TopComb.MeasureConcentration.ProductMetric

/-!
# Chapter 14: The Laplace functional of a product

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.3, bibliography, p. 341.
-/

public section

open MeasureTheory

namespace LecturesOnDiscreteGeometry

variable {Ω₁ Ω₂ : Type*} [PseudoMetricSpace Ω₁] [PseudoMetricSpace Ω₂] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₁]

/-- **The Laplace functional of a product** (p. 341). Let `P_1` and `P_2` be probability measures on
the metric spaces `Ω_1` and `Ω_2`, and let `Ω_1 × Ω_2` have the product measure and the sum of the
two metrics. Then `E(l) ≤ E_1(l) E_2(l)` for the Laplace functionals of the three spaces and all
`l`. Infinite values are included. -/
theorem page_341_laplace_product (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] (l : ℝ) :
    laplaceFunctional ((P₁.prod P₂).map (WithLp.toLp 1)) l ≤
      laplaceFunctional P₁ l * laplaceFunctional P₂ l := by
  have hm : Measurable (WithLp.toLp 1 : Ω₁ × Ω₂ → WithLp 1 (Ω₁ × Ω₂)) := WithLp.measurable_toLp 1 _
  have he : MeasurableEmbedding (WithLp.toLp 1 : Ω₁ × Ω₂ → WithLp 1 (Ω₁ × Ω₂)) :=
    (MeasurableEquiv.toLp 1 (Ω₁ × Ω₂)).measurableEmbedding
  refine iSup₂_le fun f hf => ?_
  obtain ⟨hL, hi, h0⟩ := hf
  rw [he.lintegral_map]
  rw [he.integral_map] at h0
  refine TopComb.lintegral_exp_mul_prod_le (f := fun p => f (WithLp.toLp 1 p))
    (fun g h1 h2 h3 => ?_) (fun g h1 h2 h3 => ?_) (fun p q => ?_)
    ((he.integrable_map_iff).1 hi) h0
  · exact le_iSup₂ (f := fun (g : Ω₁ → ℝ)
      (_ : LipschitzWith 1 g ∧ Integrable g P₁ ∧ ∫ x, g x ∂P₁ = 0) =>
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * g x)) ∂P₁) g ⟨h1, h2, h3⟩
  · exact le_iSup₂ (f := fun (g : Ω₂ → ℝ)
      (_ : LipschitzWith 1 g ∧ Integrable g P₂ ∧ ∫ x, g x ∂P₂ = 0) =>
        ∫⁻ x, ENNReal.ofReal (Real.exp (l * g x)) ∂P₂) g ⟨h1, h2, h3⟩
  · have h := hL.dist_le_mul (WithLp.toLp 1 p) (WithLp.toLp 1 q)
    rw [Real.dist_eq, NNReal.coe_one, one_mul,
      WithLp.prod_dist_eq_add (by simp : 0 < (1 : ENNReal).toReal)] at h
    simpa using h

end LecturesOnDiscreteGeometry
