module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The integral of an affine function over a simplex

* `integral_coord_eq`: the integrals over a simplex of its barycentric coordinates are all equal.
* `integral_affineMap_simplex`: the integral of an affine function over a simplex of full dimension
  is the volume of the simplex times the mean of the values at the vertices.

The measure is any additive Haar measure.
-/

@[expose] public section

open MeasureTheory Finset
open Set (range)

namespace TopComb.Subdivisions

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : AffineBasis J ℝ E)

theorem isCompact_simplex [Finite J] : IsCompact (convexHull ℝ (range b)) :=
  (Set.finite_range b).isCompact_convexHull ℝ

theorem continuous_coord [FiniteDimensional ℝ E] (j : J) : Continuous (b.coord j) :=
  (b.coord j).continuous_of_finiteDimensional

/-- The affine map that exchanges two vertices of a simplex. -/
private noncomputable def swapMap (i j : J) : E →ᵃ[ℝ] E :=
  AffineMap.id ℝ E + ((LinearMap.toSpanSingleton ℝ E (b j - b i)).toAffineMap.comp
    (b.coord i - b.coord j))

private theorem swapMap_apply (i j : J) (x : E) :
    swapMap b i j x = x + (b.coord i x - b.coord j x) • (b j - b i) := rfl

private theorem coord_swapMap [DecidableEq J] (i j k : J) (x : E) :
    b.coord k (swapMap b i j x) = b.coord (Equiv.swap i j k) x := by
  have hlin (y v : E) : b.coord k (y + v) = b.coord k y + (b.coord k).linear v := by
    rw [add_comm y v, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, add_comm]
  have hv : (b.coord k).linear (b j - b i) = (if k = j then 1 else 0) - if k = i then 1 else 0 := by
    rw [← vsub_eq_sub, AffineMap.linear_apply_vsub, b.coord_apply, b.coord_apply, vsub_eq_sub]
  rw [swapMap_apply, hlin, map_smul, hv, smul_eq_mul]
  rcases eq_or_ne k i with rfl | hki
  · rcases eq_or_ne k j with rfl | hkj
    · simp
    · simp [hkj]
  · rcases eq_or_ne k j with rfl | hkj
    · simp [hki]
    · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne]

variable [Fintype J]

private theorem swapMap_swapMap (i j : J) (x : E) : swapMap b i j (swapMap b i j x) = x := by
  classical
  have h (k : J) : b.coord k (swapMap b i j (swapMap b i j x)) = b.coord k x := by
    rw [coord_swapMap, coord_swapMap, Equiv.swap_apply_self]
  rw [← b.linear_combination_coord_eq_self (swapMap b i j (swapMap b i j x))]
  simp_rw [h]
  exact b.linear_combination_coord_eq_self x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

private theorem measurePreserving_swapMap (i j : J) :
    MeasurePreserving (swapMap b i j) μ μ := by
  set L := (swapMap b i j).linear with hL
  have hτ (x : E) : swapMap b i j x = L x + swapMap b i j 0 := by
    have := (swapMap b i j).map_vadd 0 x
    simpa using this
  have hLL : L ∘ₗ L = LinearMap.id := by
    ext x
    have h1 := swapMap_swapMap b i j x
    have h0 := swapMap_swapMap b i j 0
    rw [hτ (swapMap b i j x), hτ x, map_add] at h1
    rw [hτ (swapMap b i j 0)] at h0
    rw [add_assoc, h0, add_zero] at h1
    simpa using h1
  have hdet : |LinearMap.det L| = 1 := by
    have : LinearMap.det L * LinearMap.det L = 1 := by
      rw [← LinearMap.det_comp, hLL, LinearMap.det_id]
    have h2 : |LinearMap.det L| * |LinearMap.det L| = 1 := by rw [← abs_mul, this, abs_one]
    nlinarith [abs_nonneg (LinearMap.det L)]
  have hdet0 : LinearMap.det L ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; exact zero_ne_one hdet
  have hLp : MeasurePreserving L μ μ := by
    refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet0, abs_inv, hdet]
    simp
  have := (measurePreserving_add_right μ (swapMap b i j 0)).comp hLp
  convert this using 1
  ext x
  exact hτ x

/-- The barycentric coordinates of a simplex have the same integral over the simplex. -/
theorem integral_coord_eq (i j : J) :
    ∫ x in convexHull ℝ (range b), b.coord i x ∂μ = ∫ x in convexHull ℝ (range b), b.coord j x ∂μ := by
  classical
  have hpre : swapMap b i j ⁻¹' convexHull ℝ (range b) = convexHull ℝ (range b) := by
    ext x
    rw [Set.mem_preimage, b.convexHull_eq_nonneg_coord]
    simp only [Set.mem_ofPred_eq, coord_swapMap]
    exact ⟨fun h k => by simpa using h (Equiv.swap i j k), fun h k => h _⟩
  have hcont : Continuous (swapMap b i j) := (swapMap b i j).continuous_of_finiteDimensional
  have hemb : MeasurableEmbedding (swapMap b i j) :=
    (Homeomorph.mk ⟨swapMap b i j, swapMap b i j, swapMap_swapMap b i j, swapMap_swapMap b i j⟩
      hcont hcont).measurableEmbedding
  have h := (measurePreserving_swapMap b μ i j).setIntegral_preimage_emb hemb (b.coord j)
    (convexHull ℝ (range b))
  rw [hpre] at h
  simp only [coord_swapMap, Equiv.swap_apply_right] at h
  exact h

theorem card_mul_integral_coord (i : J) :
    Fintype.card J * ∫ x in convexHull ℝ (range b), b.coord i x ∂μ =
      μ.real (convexHull ℝ (range b)) := by
  have hint (j : J) : IntegrableOn (b.coord j) (convexHull ℝ (range b)) μ :=
    (continuous_coord b j).continuousOn.integrableOn_compact (isCompact_simplex b)
  have h1 : ∑ j, ∫ x in convexHull ℝ (range b), b.coord j x ∂μ = μ.real (convexHull ℝ (range b)) := by
    rw [← integral_finsetSum _ fun j _ => hint j]
    simp_rw [b.sum_coord_apply_eq_one]
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← h1, sum_congr rfl fun j _ => integral_coord_eq b μ j i]
  simp

/-- **The integral of an affine function over a simplex** is the volume times the mean of the values
at the vertices. -/
theorem integral_affineMap_simplex (ℓ : E →ᵃ[ℝ] ℝ) :
    Fintype.card J * ∫ x in convexHull ℝ (range b), ℓ x ∂μ =
      μ.real (convexHull ℝ (range b)) * ∑ j, ℓ (b j) := by
  have hint (j : J) : IntegrableOn (fun x => b.coord j x * ℓ (b j)) (convexHull ℝ (range b)) μ :=
    ((continuous_coord b j).mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_simplex b)
  have hℓ (x : E) : ℓ x = ∑ j, b.coord j x * ℓ (b j) := by
    have hlin (y : E) : ℓ y = ℓ.linear y + ℓ 0 := by
      have := ℓ.map_vadd 0 y
      simpa using this
    conv_lhs => rw [← b.linear_combination_coord_eq_self x, hlin, map_sum]
    simp_rw [hlin (b _), mul_add, sum_add_distrib, ← sum_mul, b.sum_coord_apply_eq_one, map_smul,
      smul_eq_mul, one_mul]
  rw [integral_congr_ae (Filter.Eventually.of_forall hℓ), integral_finsetSum _ fun j _ => hint j,
    mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, ← mul_assoc, card_mul_integral_coord]

end TopComb.Subdivisions
