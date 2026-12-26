module

public import TopComb.SystolicGeometry.Overview

/-!
# Chapter 8, Section 5: bounds for the asymptotic volume

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.5.3, pp. 305–306:
Theorem 8.5.20 and Exercises 8.5.21 and 8.5.22.

A `ℤⁿ`-periodic Riemannian metric on `ℝⁿ` is a continuous Riemannian metric on the manifold
`Fin n → ℝ` such that the translations by the vectors of `ℤⁿ` preserve the lengths of tangent
vectors, `IsPeriodicRiemannian (integerLattice n)`. Its distance function is
`riemannianPeriodicMetric h`, and `asymptoticVolume` is the number `Ω (d)` of Definition 8.5.17.

An affine cube is the image of `[-1, 1]ⁿ` under an invertible affine map.
-/

@[expose] public section

open Module Set Metric TauCeti MeasureTheory Bundle Manifold
open TopComb.PeriodicMetrics TopComb.SystolicGeometry
open scoped ContDiff

namespace MetricGeometry

/-- The set of the quotients `μ (D) / μ (Q)`, where `Q` is an affine cube that contains `D`. -/
def affineCubeRatios {n : ℕ} (D : Set (Fin n → ℝ)) : Set ℝ :=
  {t | ∃ (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (c : Fin n → ℝ),
    D ⊆ (fun x ↦ c + T x) '' Icc (-1) 1 ∧
      t = volume.real D / volume.real ((fun x ↦ c + T x) '' Icc (-1) 1)}

/-- The number `λ (D)` of **Exercise 8.5.21** (p. 306): the supremum of `μ (D) / μ (Q)` over the
affine cubes `Q` that contain `D`. For unit balls of norms see `isLUB_cubeRatio`. -/
noncomputable def cubeRatio {n : ℕ} (D : Set (Fin n → ℝ)) : ℝ := sSup (affineCubeRatios D)

private theorem volume_affineCube {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (c : Fin n → ℝ) :
    volume.real ((fun x ↦ c + T x) '' Icc (-1) 1) = volume.real (T '' Icc (-1) 1) := by
  rw [show (fun x ↦ c + T x) '' Icc (-1) 1 = (fun y ↦ c + y) '' (T '' Icc (-1) 1) by
    rw [image_image], measureReal_def, measureReal_def, image_add_left,
    measure_preimage_add]

section Riemannian

variable {n : ℕ} [RiemannianBundle (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)]
  [IsContinuousRiemannianBundle (Fin n → ℝ) (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)]

/-- **Theorem 8.5.20** (p. 305): the asymptotic volume of a `ℤⁿ`-periodic Riemannian metric on `ℝⁿ`
is at least `(2 / n)ⁿ`. -/
theorem theorem_8_5_20 (h : IsPeriodicRiemannian (integerLattice n)) :
    (2 / n : ℝ) ^ n ≤ (riemannianPeriodicMetric h).asymptoticVolume
      (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) := by
  simpa only [finrank_fin_fun] using two_div_pow_le_riemannian_asymptoticVolume h

/-- **Exercise 8.5.21** (p. 306): `Ω (d) ≥ 2ⁿ λ (D)` for a `ℤⁿ`-periodic Riemannian metric `d` on
`ℝⁿ`, where `D` is the unit ball of the stable norm. -/
theorem exercise_8_5_21 (h : IsPeriodicRiemannian (integerLattice n)) :
    2 ^ n * cubeRatio {v | (riemannianPeriodicMetric h).stableNorm v ≤ 1} ≤
      (riemannianPeriodicMetric h).asymptoticVolume
        (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) := by
  have h0 := (riemannian_asymptoticVolume_pos h).le
  rw [← le_div_iff₀' (by positivity)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨T, c, hQ, rfl⟩
  rw [volume_affineCube, le_div_iff₀' (by positivity), ← mul_div_assoc]
  refine div_le_of_le_mul₀ measureReal_nonneg h0 ?_
  exact two_pow_mul_le_riemannian_asymptoticVolume_mul h T (abs_symm_apply_le_of_subset
    (fun x ↦ (riemannianPeriodicMetric h).eq_zero_of_stableNorm_eq_zero) hQ) volume

end Riemannian

/-- For **Exercise 8.5.21** (p. 306): if `D` is the unit ball of a norm, then `λ (D)` is the least
upper bound of a nonempty bounded set of quotients, and `n⁻ⁿ ≤ λ (D) ≤ 1`. -/
theorem isLUB_cubeRatio {n : ℕ} {N : Seminorm ℝ (Fin n → ℝ)} (hN : ∀ x, N x = 0 → x = 0) :
    IsLUB (affineCubeRatios {v | N v ≤ 1}) (cubeRatio {v | N v ≤ 1}) ∧
      ((n : ℝ) ^ n)⁻¹ ≤ cubeRatio {v | N v ≤ 1} ∧ cubeRatio {v | N v ≤ 1} ≤ 1 := by
  have hD := measureReal_seminorm_le_one_pos hN volume
  obtain ⟨T, hT, hTv⟩ := exists_parallelepiped hN (finrank_fin_fun ℝ) volume
  have hsub : {v | N v ≤ 1} ⊆ (fun x ↦ 0 + T x) '' Icc (-1) 1 := fun v hv ↦
    ⟨T.symm v, ⟨fun i ↦ (abs_le.1 ((hT v i).trans hv)).1,
      fun i ↦ (abs_le.1 ((hT v i).trans hv)).2⟩, by simp⟩
  have h1 : ∀ t ∈ affineCubeRatios {v | N v ≤ 1}, t ≤ 1 := by
    rintro _ ⟨T, c, hQ, rfl⟩
    refine div_le_one_of_le₀ (measureReal_mono hQ ?_) measureReal_nonneg
    exact (isCompact_Icc.image (by fun_prop)).measure_lt_top.ne
  have hne : volume.real {v | N v ≤ 1} / volume.real ((fun x ↦ 0 + T x) '' Icc (-1) 1) ∈
      affineCubeRatios {v | N v ≤ 1} := ⟨T, 0, hsub, rfl⟩
  have hlub := isLUB_csSup ⟨_, hne⟩ ⟨1, h1⟩
  refine ⟨hlub, le_trans ?_ (hlub.1 hne), hlub.2 h1⟩
  rw [volume_affineCube] at hne ⊢
  have hQ : 0 < volume.real (T '' Icc (-1) 1) := by
    refine hD.trans_le (measureReal_mono ?_
      (isCompact_Icc.image T.continuous).measure_lt_top.ne)
    simpa using hsub
  have hn : (0 : ℝ) < (n : ℝ) ^ n := by
    by_contra! hneg
    have := hQ.trans_le (hTv.trans (mul_nonpos_of_nonpos_of_nonneg hneg hD.le))
    exact lt_irrefl _ this
  rw [le_div_iff₀ hQ, inv_mul_le_iff₀ hn]
  exact hTv

/-- **Exercise 8.5.22** (p. 306): for every `n ≥ 2` and every `C` there is a smooth `ℤⁿ`-periodic
Riemannian metric on `ℝⁿ` with asymptotic volume at least `C`. -/
theorem exercise_8_5_22 {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
        (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
      letI : RiemannianBundle (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
        ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
      ∃ h : IsPeriodicRiemannian (integerLattice n),
        C ≤ (riemannianPeriodicMetric h).asymptoticVolume
          (riemannianVolume 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) := by
  obtain ⟨g, h, hC⟩ := exists_lt_riemannian_asymptoticVolume hn C
  exact ⟨g, h, hC.le⟩

end MetricGeometry
