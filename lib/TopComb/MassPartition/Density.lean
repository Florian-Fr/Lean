module

public import TopComb.MassPartition.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Absolutely continuous nondegenerate Gaussian measures

Nondegenerate Gaussians are absolutely continuous, with a smooth, everywhere positive density
(`multivariateGaussian_has_smooth_positive_density`).

From the formalization of arXiv:2609.26723 (`papers/2609.26723`).
-/

@[expose] public section

noncomputable section

namespace TopComb.MassPartition

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

variable {m d : ℕ}

theorem multivariateGaussian_absolutelyContinuous {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (c : E d) : multivariateGaussian c S ≪ volume := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS c]
  exact withDensity_absolutelyContinuous _ _

/-- The Gaussian examples also have an everywhere strictly positive density. -/
theorem multivariateGaussian_has_positive_density {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (c : E d) :
    ∃ f : E d → ℝ≥0∞, (∀ x, 0 < f x) ∧ multivariateGaussian c S = volume.withDensity f := by
  exact ⟨TauCeti.Probability.multivariateGaussianPDF c S,
    TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos c,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS c⟩

/-- The density of a Gaussian is smooth: the exponential of a quadratic polynomial. -/
theorem contDiff_multivariateGaussianPDFReal (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ∞ (TauCeti.Probability.multivariateGaussianPDFReal c S) := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  let L : E d →L[ℝ] E d := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S⁻¹)
  have hL : ∀ x, Matrix.toEuclideanLin S⁻¹ x = L x := fun x => rfl
  simp_rw [hL]
  exact contDiff_const.mul (Real.contDiff_exp.comp
    ((((contDiff_id.sub contDiff_const).inner ℝ
      (L.contDiff.comp (contDiff_id.sub contDiff_const))).neg).div_const _))

/-- **Smooth positive densities.** A nondegenerate Gaussian has a smooth, everywhere positive
density (arXiv:2609.26723, after Theorem 1.1). -/
theorem multivariateGaussian_has_smooth_positive_density {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (c : E d) :
    ∃ f : E d → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < f x) ∧
      multivariateGaussian c S = volume.withDensity fun x => ENNReal.ofReal (f x) :=
  ⟨_, contDiff_multivariateGaussianPDFReal c S,
    TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos c,
    by rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS c,
      TauCeti.Probability.multivariateGaussianPDF_def]⟩

/-- A universal equipartition theorem applies, in particular, to nondegenerate Gaussians. -/
theorem EquipartProp.gaussian (h : EquipartProp m d) : GaussEquipartProp m d := by
  intro c S hS
  apply h
  intro i
  exact ⟨inferInstance, multivariateGaussian_absolutelyContinuous (hS i) (c i)⟩

end TopComb.MassPartition
