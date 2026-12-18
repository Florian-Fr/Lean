module

public import TopComb.Riemannian.Jung.Rauch

import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

@[expose] public section

/-!
# Sectional curvature on compact Riemannian manifolds

The curvature tensor of the Levi-Civita connection is uniformly bounded on a compact
manifold. An orthonormal basis of a tangent two-plane expresses its sectional curvature
as a curvature tensor value paired with a unit vector.
-/

noncomputable section

open Bundle CovariantDerivative TopComb
open scoped ContDiff InnerProductSpace Manifold

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A compact Riemannian manifold has a positive upper bound on sectional curvature. -/
theorem exists_pos_sectionalCurvatureLE_of_compactSpace :
    ∃ κ : ℝ, 0 < κ ∧ SectionalCurvatureLE I M κ := by
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection (M := M) I
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨C, hC⟩ := exists_norm_curvatureTensor_le_of_isCompact (F := E)
    (V := fun x : M ↦ TangentSpace I x) cov
    (isCompact_univ : IsCompact (Set.univ : Set M))
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x u v huv
  let a : ℝ := -⟪u, v⟫_ℝ / ‖u‖ ^ 2
  let w := v + a • u
  have hu : u ≠ 0 := by simpa using huv.ne_zero 0
  have hw : w ≠ 0 := by
    intro h
    apply (LinearIndependent.pair_iff' hu).mp huv (-a)
    calc
      (-a) • u = -(a • u) := neg_smul _ _
      _ = v := (eq_neg_of_add_eq_zero_left h).symm
  have huNorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hwNorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have huOrth : ⟪u, w⟫_ℝ = 0 := by
    rw [show w = v + a • u from rfl, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    dsimp [a]
    field_simp
    ring
  let p := ‖u‖⁻¹ • u
  let q := ‖w‖⁻¹ • w
  have hp : ‖p‖ = 1 := by
    simp [p, norm_smul, inv_mul_cancel₀ huNorm]
  have hq : ‖q‖ = 1 := by
    simp [q, norm_smul, inv_mul_cancel₀ hwNorm]
  have hpq : ⟪p, q⟫_ℝ = 0 := by
    simp [p, q, real_inner_smul_left, real_inner_smul_right, huOrth]
  have hon : Orthonormal ℝ ![p, q] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hp]
    · simp [hpq]
    · exact (real_inner_comm _ _).trans hpq
    · simp [hq]
  change cov.sectionalCurvature hcov x u v ≤ _
  calc
    cov.sectionalCurvature hcov x u v = cov.sectionalCurvature hcov x u w :=
      (cov.sectionalCurvature_add_smul_right hcov x u v a).symm
    _ = cov.sectionalCurvature hcov x p q :=
      (cov.sectionalCurvature_smul_smul hcov x u w _ _
        (inv_ne_zero huNorm) (inv_ne_zero hwNorm)).symm
    _ = ⟪cov.curvatureTensor x p q q, p⟫_ℝ :=
      cov.sectionalCurvature_eq_of_orthonormal hcov x p q hon
    _ ≤ ‖cov.curvatureTensor x p q q‖ * ‖p‖ := real_inner_le_norm _ _
    _ ≤ C := by simpa [hp, hq] using hC x (Set.mem_univ x) p q q
    _ ≤ max 1 C := le_max_right _ _

end MetricReconstruction
