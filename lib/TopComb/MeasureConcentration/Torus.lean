module

public import TauCeti.Probability.McDiarmid.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TopComb.MeasureConcentration.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Affine
import TauCeti.Probability.Distributions.Uniform.AddCircle
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle
import TauCeti.Probability.Quantile
import TopComb.MeasureConcentration.Gaussian
import TopComb.MeasureConcentration.GaussianIsoperimetry

/-!
# Concentration of measure on the torus

The torus is the product of `n` circles of radius `1` in the plane, a subset of the space of
dimension `2n`, with the product of the uniform measures. The circle is an image of the real line
with the Gaussian measure under a map with the Lipschitz constant `√(2π)`: the distribution function
of the Gaussian measure takes it to the uniform measure on `[0, 1]`, and the density is at most
`1 / √(2π)`. The product of these maps has the same Lipschitz constant for the Euclidean distances.
So the concentration on the torus follows from the concentration for the Gaussian measure, with
constants that do not depend on `n`.

* `TopComb.hasSubgaussianMGF_torus`: a function with the Lipschitz constant `L` for the Euclidean
  distance is sub-Gaussian around its mean with the constant `2 π L²`.
* `TopComb.measureReal_torus_le`: if `A` has measure at least `1 / 2`, then the points at distance
  more than `t` from `A` have measure at most `exp (-t² / (4 π))`.
* `TopComb.hasSubgaussianMGF_torus_sum`: the bound for the sum of the distances in the `n` circles.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.2.
-/

public section

open MeasureTheory Metric ProbabilityTheory TauCeti TauCeti.Probability

open scoped NNReal

namespace TopComb

/-- The point of the unit circle with a given angle. -/
private noncomputable def anglePoint (t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos t, Real.sin t], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]⟩

private theorem norm_anglePoint_sub_le (s t : ℝ) :
    ‖(anglePoint s : EuclideanSpace ℝ (Fin 2)) - anglePoint t‖ ≤ |s - t| := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s - t)
  rw [Real.cos_sub] at h1
  simp only [anglePoint, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.cos_sq_add_sin_sq s, Real.cos_sq_add_sin_sq t]

/-- The map from the line to the circle that takes the Gaussian measure to the uniform measure. -/
private noncomputable def gaussCircle (x : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  anglePoint (2 * Real.pi * cdf (gaussianReal 0 1) x)

private theorem abs_cdf_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤ (√(2 * Real.pi))⁻¹ * |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := cdf (gaussianReal 0 1)) (f' := gaussianPDFReal 0 1) (C := (√(2 * Real.pi))⁻¹)
    (fun z _ => (hasDerivAt_cdf_gaussianReal 0 one_ne_zero z).hasDerivWithinAt) (fun z _ => ?_)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  · simpa [Real.norm_eq_abs] using h
  · rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), gaussianPDFReal]
    push_cast
    rw [mul_one]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num)

private theorem norm_gaussCircle_sub_le (x y : ℝ) :
    ‖(gaussCircle x : EuclideanSpace ℝ (Fin 2)) - gaussCircle y‖ ≤ √(2 * Real.pi) * |x - y| := by
  refine (norm_anglePoint_sub_le _ _).trans ?_
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (abs_cdf_sub_le x y) hp.le).trans (le_of_eq ?_)
  have h1 := Real.sq_sqrt hp.le
  have h2 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp
  rw [h1]

private theorem continuous_gaussCircle : Continuous gaussCircle := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(2 * Real.pi), Real.sqrt_nonneg _⟩)
    fun x y => ?_).continuous
  rw [Subtype.dist_eq, dist_eq_norm, Real.dist_eq]
  exact norm_gaussCircle_sub_le x y

private theorem torusPeriodPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

attribute [local instance] torusPeriodPos

private theorem map_gaussCircle :
    (gaussianReal 0 1).map gaussCircle = uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  have h0 : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u => 2 * Real.pi * u) =
      uniformMeasure 0 (0 + 2 * Real.pi) := by
    have h := uniformMeasure_map_affine_pos 0 1 0 Real.two_pi_pos
    simp only [zero_add, mul_zero, mul_one] at h ⊢
    rw [← h, uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h1 : gaussCircle = circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) ∘
      (fun u => 2 * Real.pi * u) ∘ cdf (gaussianReal 0 1) := by
    funext x
    exact Subtype.ext (circleSphereHomeomorph_coe _).symm
  have hm : Measurable (cdf (gaussianReal 0 1)) := (cdf (gaussianReal 0 1)).mono.measurable
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [h1, ← Measure.map_map circleSphereHomeomorph.measurable
      (AddCircle.measurable_mk'.comp ((measurable_const_mul _).comp hm)),
    ← Measure.map_map AddCircle.measurable_mk' ((measurable_const_mul _).comp hm),
    ← Measure.map_map (measurable_const_mul _) hm, Measure.cdf_map_eq_volume_restrict, h0,
    map_coe_uniformMeasure, map_circleSphereHomeomorph_haarAddCircle]

section Torus

variable {ι : Type*} [Fintype ι]

/-- The product of the maps to the circles. -/
private noncomputable def gaussTorus (x : EuclideanSpace ℝ ι) :
    ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i => gaussCircle (x i)

omit [Fintype ι] in
private theorem continuous_gaussTorus : Continuous (gaussTorus (ι := ι)) :=
  continuous_pi fun i => continuous_gaussCircle.comp (EuclideanSpace.proj i).continuous

private theorem map_gaussTorus :
    (stdGaussian (EuclideanSpace ℝ ι)).map gaussTorus =
      Measure.pi fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map continuous_gaussTorus.measurable (by fun_prop)]
  have h := Measure.pi_map_pi (μ := fun _ : ι => gaussianReal 0 1) (f := fun _ => gaussCircle)
    fun _ => continuous_gaussCircle.measurable.aemeasurable
  simp only [map_gaussCircle] at h
  exact h

private theorem sqrt_sum_gaussTorus_le (x y : EuclideanSpace ℝ ι) :
    √(∑ i, ‖(gaussTorus x i : EuclideanSpace ℝ (Fin 2)) - gaussTorus y i‖ ^ 2) ≤
      √(2 * Real.pi) * dist x y := by
  rw [EuclideanSpace.dist_eq, ← Real.sqrt_mul Real.two_pi_pos.le, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_gaussCircle_sub_le (x i) (y i)) 2).trans
    (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt Real.two_pi_pos.le, Real.dist_eq]

/-- **Lipschitz functions on the torus** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). Let `f` be a function on the product of circles of radius `1` with
`|f x - f y| ≤ L ‖x - y‖`, where `‖x - y‖` is the Euclidean distance. Then `f` is sub-Gaussian
around its mean with the constant `2 π L²`, for every number of circles. -/
theorem hasSubgaussianMGF_torus {f : (ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, |f x - f y| ≤
      L * √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - y i‖ ^ 2)) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y
        ∂Measure.pi fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (2 * NNReal.pi * L ^ 2)
      (Measure.pi fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun y => (Real.dist_eq _ _).trans_le (hf y x)) ?_
    have h1 : Continuous fun y : ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (L : ℝ) * √(∑ i, ‖(y i : EuclideanSpace ℝ (Fin 2)) - x i‖ ^ 2) := by fun_prop
    simpa using h1.tendsto x
  have hK : LipschitzWith (L * NNReal.sqrt (2 * NNReal.pi)) (f ∘ gaussTorus (ι := ι)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    refine (hf _ _).trans ((mul_le_mul_of_nonneg_left (sqrt_sum_gaussTorus_le x y) L.2).trans
      (le_of_eq ?_))
    push_cast
    rw [mul_assoc]
    rfl
  have h := hasSubgaussianMGF_stdGaussian hK
  rw [mul_pow, NNReal.sq_sqrt, mul_comm (L ^ 2)] at h
  have hT := (continuous_gaussTorus (ι := ι)).measurable
  have hint : ∫ y, (f ∘ gaussTorus) y ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι)).map gaussTorus :=
    (integral_map hT.aemeasurable hcont.aestronglyMeasurable).symm
  rw [hint] at h
  rw [← map_gaussTorus]
  have hg : Measurable fun x => f x - ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ ι)).map gaussTorus :=
    hcont.measurable.sub_const _
  rw [← HasSubgaussianMGF.id_map_iff hg.aemeasurable, Measure.map_map hg hT,
    HasSubgaussianMGF.id_map_iff (hg.comp hT).aemeasurable]
  exact h

/-- **Concentration of measure on the torus** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.2). Let `A` be a measurable subset of the product of circles of radius `1` with measure
at least `1 / 2`. The points at Euclidean distance more than `t` from all points of `A` have measure
at most `exp (-t² / (4 π))`, for every number of circles. -/
theorem measureReal_torus_le {A : Set (ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hA : MeasurableSet A)
    (hA2 : 1 / 2 ≤ (Measure.pi fun _ : ι =>
      uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real A) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real
      {x | ∀ a ∈ A, t < √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - a i‖ ^ 2)} ≤
        Real.exp (-t ^ 2 / (4 * Real.pi)) := by
  have hcont : ∀ a : ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Continuous fun x : ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - a i‖ ^ 2) := fun a => by fun_prop
  set B : Set (ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {x | ∀ a ∈ A, t ≤ √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - a i‖ ^ 2)} with hB
  have hBm : MeasurableSet B := by
    have h1 : B = ⋂ a ∈ A, {x | t ≤ √(∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - a i‖ ^ 2)} := by
      ext x
      simp [hB]
    rw [h1]
    exact (isClosed_biInter fun a _ => isClosed_le continuous_const (hcont a)).measurableSet
  refine (measureReal_mono (s₂ := B) fun x hx a ha => (hx a ha).le).trans ?_
  have hT := (continuous_gaussTorus (ι := ι)).measurable
  have hs : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.2 Real.two_pi_pos
  rw [← map_gaussTorus, map_measureReal_apply hT hA] at hA2
  rw [← map_gaussTorus, map_measureReal_apply hT hBm]
  refine (hasConcentration_stdGaussian_exp (hT hA) (hT hBm) hA2 (t := t / √(2 * Real.pi))
    (by positivity) fun a ha b hb => ?_).trans (le_of_eq (congrArg _ ?_))
  · rw [div_le_iff₀ hs, dist_comm, mul_comm]
    exact (hb _ ha).trans (sqrt_sum_gaussTorus_le b a)
  · rw [div_pow, Real.sq_sqrt Real.two_pi_pos.le, ← neg_div, div_div]
    ring_nf

/-- **The torus with the sum of the distances.** If `|f x - f y|` is at most `L` times the sum of
the distances of the `n` components, then `f` is sub-Gaussian around its mean with the constant
`n L²`. -/
theorem hasSubgaussianMGF_torus_sum {f : (ι → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) → ℝ}
    (hm : Measurable f) {L : ℝ≥0}
    (hf : ∀ x y, |f x - f y| ≤ L * ∑ i, ‖(x i : EuclideanSpace ℝ (Fin 2)) - y i‖) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y
        ∂Measure.pi fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
      (Fintype.card ι * L ^ 2)
      (Measure.pi fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  have h := hasSubgaussianMGF_of_bounded_differences
    (fun _ : ι => uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) f hm (fun _ => 2 * (L : ℝ))
    fun i x y hxy => by
      refine (hf x y).trans ?_
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hxy j hj, sub_self, norm_zero])
        fun h => absurd (Finset.mem_univ i) h, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ L.2
      refine (norm_sub_le _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.1 (x i).2, mem_sphere_zero_iff_norm.1 (y i).2]
      norm_num
  have h1 : (∑ _i : ι, (2 * (L : ℝ)).toNNReal ^ 2 / 4) = Fintype.card ι * L ^ 2 := by
    have h2 : (2 * (L : ℝ)).toNNReal = 2 * L := by
      rw [← NNReal.coe_ofNat, ← NNReal.coe_mul, Real.toNNReal_coe]
    rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    refine NNReal.eq ?_
    push_cast
    ring
  rwa [h1] at h

end Torus

end TopComb
