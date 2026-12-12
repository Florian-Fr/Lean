module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Cdf

/-!
# Linear images of the standard Gaussian

Let `E` be a finite-dimensional real inner product space with its standard Gaussian measure
`stdGaussian E`. This file computes some of its linear images, by comparing characteristic
functions (the linear-image property of the multivariate normal distribution; see
R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, §1.2).

* `stdGaussian_map_of_inner_eq`: a continuous linear map `T : E → F` with
  `⟪T x, t⟫ = ⟪x, S t⟫` for a norm-preserving `S : F → E` pushes `stdGaussian E` to
  `stdGaussian F`.
* `stdGaussian_real`: on `ℝ` the standard Gaussian is `gaussianReal 0 1`.
* `stdGaussian_map_inner`: for a unit vector `u`, the marginal `⟪u, x⟫` is standard normal.
* `stdGaussian_setOf_inner_eq`: affine hyperplanes are null sets.
* `measureReal_stdGaussian_setOf_inner_pos`: an open half-space bounded by a hyperplane through
  the origin has probability `1/2`.
* `stdGaussian_map_complex_of_orthonormal`: an orthonormal pair `u, w` maps the standard Gaussian
  of `E` to the standard Gaussian of the plane `ℂ` by `x ↦ ⟪u, x⟫ + ⟪w, x⟫ i`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TopComb.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `⟪u, x⟫` in terms of the normalized vector `‖u‖⁻¹ • u`. -/
private theorem inner_eq_norm_mul {u : E} (hu : u ≠ 0) (x : E) :
    inner ℝ u x = ‖u‖ * inner ℝ (‖u‖⁻¹ • u) x := by
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]

private theorem norm_normalize {u : E} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Let `T : E → F` be continuous linear and `S : F → E` norm-preserving with
`⟪T x, t⟫ = ⟪x, S t⟫`. Then `T` maps the standard Gaussian of `E` to that of `F`: both sides have
the characteristic function `t ↦ exp (-‖t‖² / 2)`. This is the linear-image property of the
multivariate normal distribution (Muirhead, *Aspects of Multivariate Statistical Theory*, 1982,
§1.2) for a coisometry `T`. -/
theorem stdGaussian_map_of_inner_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (T : E →L[ℝ] F) (S : F → E)
    (hTS : ∀ x t, inner ℝ (T x) t = inner ℝ x (S t)) (hS : ∀ t, ‖S t‖ = ‖t‖) :
    (stdGaussian E).map T = stdGaussian F := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map T.continuous.aemeasurable (by fun_prop), charFun_stdGaussian]
  simp_rw [hTS]
  rw [← charFun_apply, charFun_stdGaussian, hS]

/-- The standard Gaussian of the one-dimensional space `ℝ` is the standard normal distribution. -/
theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  simp [neg_div]

/-- The inner product of a standard Gaussian vector with a unit vector is standard normal
(Muirhead, *Aspects of Multivariate Statistical Theory*, 1982, §1.2). -/
theorem stdGaussian_map_inner {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun x => inner ℝ u x) = gaussianReal 0 1 := by
  rw [← stdGaussian_real]
  refine stdGaussian_map_of_inner_eq (innerSL ℝ u) (fun t => t • u) (fun x t => ?_) (fun t => ?_)
  · simp [real_inner_smul_right, real_inner_comm]
  · simp [norm_smul, hu]

/-- An affine hyperplane `{x | ⟪u, x⟫ = a}` with `u ≠ 0` is a null set of the standard Gaussian,
because the marginal along `u` is a nondegenerate normal law. For `a = 0` this says that
`⟪u, x⟫ = 0` with probability `0`. -/
theorem stdGaussian_setOf_inner_eq {u : E} (hu : u ≠ 0) (a : ℝ) :
    stdGaussian E {x | inner ℝ u x = a} = 0 := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hset : {x | inner ℝ u x = a} = (fun x => inner ℝ (‖u‖⁻¹ • u) x) ⁻¹' {a / ‖u‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, inner_eq_norm_mul hu x]
    rw [eq_div_iff hn.ne', mul_comm]
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _),
    stdGaussian_map_inner (norm_normalize hu)]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton _

/-- An open half-space `{x | 0 < ⟪u, x⟫}` bounded by a hyperplane through the origin has
standard Gaussian probability `1/2`, by the symmetry of the standard normal law about `0`. -/
theorem measureReal_stdGaussian_setOf_inner_pos {u : E} (hu : u ≠ 0) :
    (stdGaussian E).real {x | 0 < inner ℝ u x} = 1 / 2 := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hset : {x | 0 < inner ℝ u x} = (fun x => inner ℝ (‖u‖⁻¹ • u) x) ⁻¹' Set.Ioi 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, inner_eq_norm_mul hu x]
    exact mul_pos_iff_of_pos_left hn
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    stdGaussian_map_inner (norm_normalize hu), Measure.measureReal_Ioi_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- An orthonormal pair `u, w` gives a standard Gaussian in the plane: the map
`x ↦ ⟪u, x⟫ + ⟪w, x⟫ i` sends the standard Gaussian of `E` to the standard Gaussian of `ℂ`
(Muirhead, *Aspects of Multivariate Statistical Theory*, 1982, §1.2). -/
theorem stdGaussian_map_complex_of_orthonormal {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) :
    (stdGaussian E).map (fun x => (inner ℝ u x : ℂ) + (inner ℝ w x : ℂ) * Complex.I) =
      stdGaussian ℂ := by
  let T : E →L[ℝ] ℂ := (innerSL ℝ u).smulRight (1 : ℂ) + (innerSL ℝ w).smulRight Complex.I
  have hT : (fun x => (inner ℝ u x : ℂ) + (inner ℝ w x : ℂ) * Complex.I) = T := by
    funext x
    simp [T]
  rw [hT]
  -- The adjoint of `T` is `t ↦ re t • u + im t • w`, an isometry because `u ⊥ w`.
  refine stdGaussian_map_of_inner_eq T (fun t => t.re • u + t.im • w) (fun x t => ?_) (fun t => ?_)
  · simp [T, Complex.inner, inner_add_right, real_inner_smul_right, real_inner_comm]
    ring
  · have hsq : ‖t.re • u + t.im • w‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        huw, hu, hw, Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [mul_pow, sq_abs]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end TopComb.Gaussian
