module

public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Chapter 14: The measure on the sphere and the Gaussian measure

J. Matoušek, *Lectures on Discrete Geometry*, Sections 14.1 and 14.2, pp. 330–334.
-/

public section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability

open scoped ENNReal Pointwise

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-- **The surface measure of the sphere** (pp. 330–332). For `n ≥ 1` the uniform measure `P` on the
unit sphere `S^(n-1)` of `ℝ^n` is a probability measure, it is invariant under all linear
isometries, and for a measurable set `A ⊆ S^(n-1)` the number `P[A]` is the volume of the union of
the segments from `0` to the points of `A`, divided by the volume of the unit ball. -/
theorem page_332_surface_measure (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
          (Subtype.map f fun x hx => by simpa using hx) =
            uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ∧
      ∀ A : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1), MeasurableSet A →
        uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) A =
          volume {y | ∃ x ∈ A, ∃ α ∈ Set.Icc (0 : ℝ) 1,
              y = α • (x : EuclideanSpace ℝ (Fin n))} /
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨inferInstance, fun f => f.map_uniformSphereMeasure, fun A hA => ?_⟩
  have h1 : volume {y | ∃ x ∈ A, ∃ α ∈ Set.Icc (0 : ℝ) 1,
      y = α • (x : EuclideanSpace ℝ (Fin n))} =
        volume (Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine le_antisymm ?_ (measure_mono ?_)
    · have h2 : {y | ∃ x ∈ A, ∃ α ∈ Set.Icc (0 : ℝ) 1,
          y = α • (x : EuclideanSpace ℝ (Fin n))} ⊆
            Set.Ioo (0 : ℝ) 1 • ((↑) '' A : Set (EuclideanSpace ℝ (Fin n))) ∪ ({0} ∪
              sphere 0 1) := by
        rintro _ ⟨x, hx, α, hα, rfl⟩
        rcases hα.1.eq_or_lt with rfl | h0
        · exact .inr (.inl (by simp))
        rcases hα.2.eq_or_lt with rfl | h1
        · exact .inr (.inr (by simp))
        · exact .inl (Set.smul_mem_smul ⟨h0, h1⟩ ⟨x, hx, rfl⟩)
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [measure_union_null (measure_singleton 0) (Measure.addHaar_sphere _ _ _), add_zero]
    · rintro _ ⟨α, hα, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, α, Set.Ioo_subset_Icc_self hα, rfl⟩
  rw [h1, uniformSphereMeasure_def, smul_apply, Measure.toSphere_apply_univ,
    Measure.toSphere_apply' _ hA, smul_eq_mul, finrank_euclideanSpace_fin, mul_comm,
    ← div_eq_mul_inv]
  refine ENNReal.mul_div_mul_left _ _ ?_ (ENNReal.natCast_ne_top n)
  exact Nat.cast_ne_zero.2 (by omega)

/-- **Formula (14.1)** (p. 331): `vol((A + B) / 2) ≥ √(vol(A) vol(B))` for nonempty compact sets `A`
and `B` in `ℝ^n`. -/
theorem formula_14_1 {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) (hB : IsCompact B) :
    √(volume.real A * volume.real B) ≤ volume.real ((1 / 2 : ℝ) • (A + B)) := by
  have h := TauCeti.volume_rpow_mul_volume_rpow_le (A := A) hB.measurableSet.nullMeasurableSet
    (θ := 1 / 2) (by norm_num) (by norm_num)
  have h1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1, ← smul_add] at h
  have h2 := ENNReal.toReal_mono ((hA.add hB).smul (1 / 2 : ℝ)).measure_lt_top.ne h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h2
  rw [Real.sqrt_eq_rpow, Real.mul_rpow measureReal_nonneg measureReal_nonneg]
  exact h2

/-- **The Gaussian measure** (p. 334). The measure `γ` on `ℝ^n` with the density
`(2 π)^(-n/2) e^(-‖x‖²/2)` is a probability measure. It is the distribution of `(Z_1, …, Z_n)` for
independent variables `Z_i` with the standard normal distribution, and it is invariant under all
linear isometries. -/
theorem page_334_gaussian_measure :
    stdGaussian (EuclideanSpace ℝ (Fin n)) = volume.withDensity (fun x =>
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) ∧
      IsProbabilityMeasure (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (WithLp.toLp 2) =
        stdGaussian (EuclideanSpace ℝ (Fin n)) ∧
      ∀ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map f =
          stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨?_, inferInstance, map_pi_eq_stdGaussian, fun f => stdGaussian_map f⟩
  rw [stdGaussian_eq_withDensity, Fintype.card_fin]

end LecturesOnDiscreteGeometry
