module

public import TopComb.MassPartition.StandardGaussian

/-!
# The equipartition criterion for nondegenerate Gaussians

Two hyperplanes `⟪u, x⟫ = a` and `⟪v, x⟫ = b` equipartition `N(c, Σ)`, `Σ` positive definite,
exactly when both contain `c` and `u^T Σ v = 0`: equation (3) of arXiv:2609.26723.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace TopComb.MassPartition

variable {d : ℕ}

/-- The square-root covariance operator used in Mathlib's definition of a Gaussian. -/
def sqrtCovariance (S : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

/-- A square-root covariance operator is self-adjoint. -/
theorem inner_sqrtCovariance_left (S : Matrix (Fin d) (Fin d) ℝ) (u x : E d) :
    inner ℝ (sqrtCovariance S u) x = inner ℝ u (sqrtCovariance S x) := by
  unfold sqrtCovariance
  rw [← ContinuousLinearMap.adjoint_inner_left, IsSelfAdjoint.adjoint_eq]
  exact (CFC.sqrt_nonneg S).isSelfAdjoint.map _

/-- Inner products of the transformed normals are precisely covariance pairings. -/
theorem inner_sqrtCovariance {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (u v : E d) :
    inner ℝ (sqrtCovariance S u) (sqrtCovariance S v) = u.ofLp ⬝ᵥ S *ᵥ v.ofLp := by
  rw [inner_sqrtCovariance_left]
  unfold sqrtCovariance
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hS.nonneg, Matrix.inner_toEuclideanCLM]

/-- Positive-definite covariance keeps each nonzero normal nonzero under its square root. -/
theorem sqrtCovariance_ne_zero {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    {u : E d} (hu : u ≠ 0) : sqrtCovariance S u ≠ 0 := by
  intro hz
  have hu' : u.ofLp ≠ 0 := by
    intro hu0
    apply hu
    ext i
    exact congrFun hu0 i
  have hpos : 0 < u.ofLp ⬝ᵥ S *ᵥ u.ofLp := by
    simpa using hS.dotProduct_mulVec_pos hu'
  have hinner := inner_sqrtCovariance hS.posSemidef u u
  rw [hz, inner_zero_left] at hinner
  linarith

/-- Pulling a Gaussian equipartition back to the standard Gaussian transforms its normals
by the square root of the covariance and subtracts its mean from the offsets. -/
theorem isEquipartition_multivariateGaussian_iff_sqrt
    (c : E d) (S : Matrix (Fin d) (Fin d) ℝ) (u v : E d) (a b : ℝ) :
    IsEquipartition (multivariateGaussian c S) u a v b ↔
      IsEquipartition (stdGaussian (E d))
        (sqrtCovariance S u) (a - inner ℝ u c)
        (sqrtCovariance S v) (b - inner ℝ v c) := by
  unfold IsEquipartition
  apply forall_congr'
  intro s
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  have hms : Measurable (fun x : E d => (s : ℝ) * (inner ℝ u x - a)) := by fun_prop
  have hmt : Measurable (fun x : E d => (t : ℝ) * (inner ℝ v x - b)) := by fun_prop
  have hm : MeasurableSet
      {x : E d | 0 < (s : ℝ) * (inner ℝ u x - a) ∧
        0 < (t : ℝ) * (inner ℝ v x - b)} :=
    (measurableSet_lt measurable_const hms).inter
      (measurableSet_lt measurable_const hmt)
  rw [multivariateGaussian, Measure.map_apply (by fun_prop) hm]
  have hset : (fun x : E d => c + sqrtCovariance S x) ⁻¹'
      {x | 0 < (s : ℝ) * (inner ℝ u x - a) ∧
        0 < (t : ℝ) * (inner ℝ v x - b)} =
      {x | 0 < (s : ℝ) * (inner ℝ (sqrtCovariance S u) x - (a - inner ℝ u c)) ∧
        0 < (t : ℝ) * (inner ℝ (sqrtCovariance S v) x - (b - inner ℝ v c))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, inner_add_right]
    rw [← inner_sqrtCovariance_left, ← inner_sqrtCovariance_left]
    rw [show inner ℝ u c + inner ℝ (sqrtCovariance S u) x - a =
        inner ℝ (sqrtCovariance S u) x - (a - inner ℝ u c) by ring,
      show inner ℝ v c + inner ℝ (sqrtCovariance S v) x - b =
        inner ℝ (sqrtCovariance S v) x - (b - inner ℝ v c) by ring]
  dsimp only [sqrtCovariance] at hset ⊢
  rw [hset]

/-- **Gaussian equipartition criterion.** Two affine hyperplanes equipartition a
nondegenerate Gaussian exactly when both pass through its mean and their normals have
zero covariance pairing. -/
theorem isEquipartition_multivariateGaussian_iff
    {c : E d} {S : Matrix (Fin d) (Fin d) ℝ} {u v : E d} {a b : ℝ}
    (hS : S.PosDef) (hu : u ≠ 0) (hv : v ≠ 0) :
    IsEquipartition (multivariateGaussian c S) u a v b ↔
      a = inner ℝ u c ∧ b = inner ℝ v c ∧ u.ofLp ⬝ᵥ S *ᵥ v.ofLp = 0 := by
  rw [isEquipartition_multivariateGaussian_iff_sqrt,
    isEquipartition_stdGaussian_iff (sqrtCovariance_ne_zero hS hu) (sqrtCovariance_ne_zero hS hv),
    sub_eq_zero, sub_eq_zero, inner_sqrtCovariance hS.posSemidef]

/-- The same criterion including the necessary nonzero-normal conditions. -/
theorem isEquipartition_multivariateGaussian_iff_nonzero
    {c : E d} {S : Matrix (Fin d) (Fin d) ℝ} {u v : E d} {a b : ℝ}
    (hS : S.PosDef) :
    IsEquipartition (multivariateGaussian c S) u a v b ↔
      u ≠ 0 ∧ v ≠ 0 ∧ a = inner ℝ u c ∧ b = inner ℝ v c ∧
        u.ofLp ⬝ᵥ S *ᵥ v.ofLp = 0 := by
  constructor
  · intro h
    exact ⟨h.normal_left_ne_zero, h.normal_right_ne_zero,
      (isEquipartition_multivariateGaussian_iff hS h.normal_left_ne_zero
        h.normal_right_ne_zero).mp h⟩
  · rintro ⟨hu, hv, h⟩
    exact (isEquipartition_multivariateGaussian_iff hS hu hv).mpr h

end TopComb.MassPartition
