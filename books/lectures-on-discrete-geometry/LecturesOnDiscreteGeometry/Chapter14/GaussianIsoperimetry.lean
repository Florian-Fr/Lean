module

public import TopComb.MeasureConcentration.GaussianIsoperimetry

/-!
# Chapter 14: The isoperimetric inequality for the Gaussian measure

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2, pp. 334 and 336. The text quotes the
isoperimetric inequality for the Gaussian measure and derives Theorem 14.2.2 from it.
-/

public section

open MeasureTheory Metric ProbabilityTheory TopComb

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The isoperimetric inequality for the Gaussian measure** (p. 334). Let `A ⊆ ℝ^n`, let `v` be a
unit vector, and let `t ≥ 0`. If a half-space `H = {x : ⟪v, x⟫ ≤ c}` has measure at most `γ(A)`, in
particular if `γ(H) = γ(A)`, then `γ(H_t) ≤ γ(A_t)` for the closed `t`-neighbourhoods. Such a
half-space with `γ(H) = γ(A)` exists if `0 < γ(A) < 1`. The set `A` need not be measurable; then
`γ(A)` is the outer measure. -/
theorem page_334_gaussian_isoperimetry (A : Set (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ c : ℝ, (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ⟪v, x⟫ ≤ c} ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real A →
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening t {x | ⟪v, x⟫ ≤ c}) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening t A)) ∧
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).real A ∈ Set.Ioo 0 1 →
        ∃ c : ℝ, (stdGaussian (EuclideanSpace ℝ (Fin n))).real {x | ⟪v, x⟫ ≤ c} =
          (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) :=
  ⟨fun _ hA => measureReal_cthickening_halfSpace_le hv hA ht, fun h =>
    ⟨_, (stdGaussian_setOf_inner_le hv _).trans (cdf_quantile_gaussianReal h)⟩⟩

/-- **Theorem 14.2.2, concentration of the Gaussian measure** (p. 334), with the exponent of the
text. If `A ⊆ ℝ^n` satisfies `γ(A) ≥ 1/2`, then `γ(A_t) ≥ 1 - e^(-t² / 2)` for all `t ≥ 0`, and
even `γ(A_t) ≥ 1 - e^(-t² / 2) / 2`. The set `A` need not be measurable. -/
theorem theorem_14_2_2_printed {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : 1 / 2 ≤ (stdGaussian (EuclideanSpace ℝ (Fin n))).real A) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-t ^ 2 / 2) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening t A) ∧
      1 - Real.exp (-t ^ 2 / 2) / 2 ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening t A) := by
  have h := measureReal_compl_cthickening_le_exp hA ht
  constructor <;> linarith [Real.exp_pos (-t ^ 2 / 2)]

end LecturesOnDiscreteGeometry
