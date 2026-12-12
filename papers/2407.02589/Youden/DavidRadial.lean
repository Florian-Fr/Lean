module

public import Youden.DavidOrthant
public import Youden.DavidSimplex
public import Youden.DavidRadialIntegral
public import TauCeti.Probability.Distributions.Dirichlet.Factorization

/-! # Radial factorization of the Gaussian orthant integral

Weighting independent exponential variables by the exponential of their sum
cancels their joint density. Their normalized coordinates are independent of
that sum and have the uniform Dirichlet distribution.
-/

@[expose] public section

noncomputable section

namespace Youden

open Set MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

private def radialWeight {n : ℕ} (b : ℝ) (p : Pt n × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (p.2 - (b + simplexSquareSum p.1) / 2 * p.2^2))

private theorem measurable_radialWeight (n : ℕ) (b : ℝ) :
    Measurable (radialWeight (n := n) b) := by
  unfold radialWeight simplexSquareSum
  fun_prop

private theorem integral_independent_exponentials (d : ℕ) (b : ℝ) :
    orthantIntegral (d+1) b = ∫⁻ y : Fin (d+1) → ℝ,
      radialWeight b (dirichletNormalize y, ∑ i, y i)
        ∂Measure.pi (fun _ : Fin (d+1) => gammaMeasure 1 1) := by
  have hpd : (Measure.pi fun _ : Fin (d+1) => gammaMeasure 1 1) =
      volume.withDensity (fun y => ∏ i, gammaPDF 1 1 (y i)) := by
    let : IsProbabilityMeasure (gammaMeasure 1 1) := isProbabilityMeasure_gammaMeasure one_pos one_pos
    let : SigmaFinite (volume.withDensity (gammaPDF 1 1)) :=
      inferInstanceAs (SigmaFinite (gammaMeasure 1 1))
    exact TauCeti.pi_withDensity _ (fun _ => measurable_gammaPDF 1 1)
  have hweight : Measurable (fun y : Fin (d+1) → ℝ => radialWeight b (dirichletNormalize y, ∑ i, y i)) :=
    (measurable_radialWeight (d+1) b).comp (measurable_dirichletNormalize.prodMk (by fun_prop))
  rw [hpd, lintegral_withDensity_eq_lintegral_mul volume (f := fun y : Fin (d+1) → ℝ => ∏ i, gammaPDF 1 1 (y i))
    (Finset.univ.measurable_fun_prod (fun i _ => (measurable_gammaPDF 1 1).comp (measurable_pi_apply i))) hweight]
  unfold orthantIntegral
  rw [← lintegral_indicator (measurableSet_positiveOrthant (d+1))]
  have hnz : ∀ᵐ y : Fin (d+1) → ℝ ∂volume, ∀ i, y i ≠ 0 :=
    Filter.eventually_all.2 fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (d+1) => (volume : Measure ℝ)) (i := i)).eventually
        (volume.ae_ne (0:ℝ))
  apply lintegral_congr_ae
  filter_upwards [hnz] with y hy
  by_cases h : y ∈ positiveOrthant (d+1)
  · have hp : ∀ i, 0 < y i := h
    have hsum : 0 < ∑ i, y i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    have hscale : simplexSquareSum (dirichletNormalize y) =
        (∑ i, (y i)^2) / (∑ i, y i)^2 := by
      simp only [simplexSquareSum, dirichletNormalize_apply, div_pow, Finset.sum_div]
    have hpdf (i : Fin (d+1)) : gammaPDF 1 1 (y i) = ENNReal.ofReal (exp (-y i)) := by
      simp [gammaPDF_of_nonneg (hp i).le]
    rw [indicator_of_mem h]
    simp only [Pi.mul_apply, hpdf]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos (-(y i))).le), ← exp_sum, Finset.sum_neg_distrib]
    unfold radialWeight
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, hscale]
    congr 2
    unfold orthantQuadratic
    field_simp [hsum.ne']
    ring
  · rw [indicator_of_notMem h]
    have hl : ¬ ∀ i, 0 < y i := h
    obtain ⟨i, hi⟩ := not_forall.mp hl
    have hi' : y i < 0 := lt_of_le_of_ne (le_of_not_gt hi) (hy i)
    have hz : ∏ j, gammaPDF 1 1 (y j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (gammaPDF_of_neg hi')
    simp [hz]

/-- The first radial disintegration. Here `b = 1/k` for `k` unconstrained observations. -/
theorem orthantIntegral_eq_radial (d : ℕ) (b : ℝ) :
    orthantIntegral (d+1) b = ∫⁻ w : Pt (d+1), ∫⁻ r : ℝ,
      ENNReal.ofReal (exp (r - (b + simplexSquareSum w)/2 * r^2))
        ∂gammaMeasure ((d:ℝ)+1) 1 ∂simplexProb d := by
  let f (y : Fin (d+1) → ℝ) := (dirichletNormalize y, ∑ i, y i)
  have h := map_dirichletNormalize_sum_pi_gammaMeasure
    (a := fun _ : Fin (d+1) => (1:ℝ)) (r := 1) (fun _ => one_pos) one_pos
  change (Measure.pi _).map f = _ at h
  have law : (Measure.pi (fun _ : Fin (d+1) => gammaMeasure 1 1)).map f =
      (simplexProb d).prod (gammaMeasure ((d:ℝ)+1) 1) := by
    simpa [simplexProb] using h
  let : IsProbabilityMeasure (gammaMeasure ((d:ℝ)+1) 1) := isProbabilityMeasure_gammaMeasure (by positivity) one_pos
  rw [integral_independent_exponentials]
  change (∫⁻ y, radialWeight b (f y) ∂_) = _
  rw [← lintegral_map (measurable_radialWeight (d+1) b)
    (measurable_dirichletNormalize.prodMk (by fun_prop)), law, lintegral_prod _ (measurable_radialWeight _ _).aemeasurable]
  rfl

private theorem radial_factor (d : ℕ) {k : ℝ} (hk : 0 < k) (w : Pt (d+1)) :
    ((k⁻¹ + simplexSquareSum w)/2) ^ (-((d:ℝ)+1)/2) =
      (2*k) ^ (((d:ℝ)+1)/2) * (1+k*simplexSquareSum w) ^ (-((d:ℝ)+1)/2) := by
  have hs := simplexSquareSum_nonneg w
  have h : (k⁻¹ + simplexSquareSum w)/2 = (1+k*simplexSquareSum w)/(2*k) := by
    field_simp
  rw [h, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
  have e : -((d:ℝ)+1)/2 = -(((d:ℝ)+1)/2) := by ring
  rw [mul_comm, e, Real.rpow_neg (mul_nonneg (by norm_num) hk.le), inv_inv]

/-- Evaluation of the Gaussian orthant integral as a uniform simplex expectation. -/
theorem orthantIntegral_eq_simplex (d : ℕ) {k : ℝ} (hk : 0 < k) :
    (orthantIntegral (d+1) k⁻¹).toReal =
      ((d.factorial:ℝ)⁻¹ * (1/2) * Gamma (((d:ℝ)+1)/2) * (2*k) ^ (((d:ℝ)+1)/2)) *
        simplexKernelExpectation k d := by
  let a : ℝ := -((d:ℝ)+1)/2
  let C : ℝ := (d.factorial:ℝ)⁻¹ * (1/2) * Gamma (((d:ℝ)+1)/2) * (2*k) ^ (((d:ℝ)+1)/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hkern : Measurable (fun w : Pt (d+1) => (1+k*simplexSquareSum w)^a) := by
    unfold simplexSquareSum
    fun_prop
  have hnonneg (w : Pt (d+1)) : 0 ≤ (1+k*simplexSquareSum w)^a := by
    have := simplexSquareSum_nonneg w
    positivity
  have h (w : Pt (d+1)) :
      (∫⁻ r : ℝ, ENNReal.ofReal (exp (r - (k⁻¹+simplexSquareSum w)/2*r^2))
        ∂gammaMeasure ((d:ℝ)+1) 1) = ENNReal.ofReal C * ENNReal.ofReal ((1+k*simplexSquareSum w)^a) := by
    have := simplexSquareSum_nonneg w
    rw [radial_gammaIntegral d (by positivity), radial_factor d hk w, ← mul_assoc, ENNReal.ofReal_mul hC]
  rw [orthantIntegral_eq_radial]
  simp_rw [h]
  rw [lintegral_const_mul _ hkern.ennreal_ofReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hkern.aestronglyMeasurable]
  rfl

end Youden
