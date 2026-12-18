module

public import QuantifyingDiscontinuity.CriticalScale
public import TopComb.Index.GIndexExtension
public import TopComb.Spaces.StaircaseAction

@[expose] public section

/-!
# Equivariant maps into connected metric thickenings

Coordinate permutations give a continuous group action on the metric thickening of the angular
sphere. The equivariant extension theorem applies to the free staircase triangulation of the
deleted product when the thickening has the required connectivity.
-/

noncomputable section

open TopComb TopComb.Discontinuity

namespace QuantifyingDiscontinuity

theorem thickeningPerm_mul {r d : ℕ} {ρ : ℝ} (π σ : Equiv.Perm (Fin r))
    (μ : MetricThickening (AngSphere (SumZero r d)) ρ) :
    thickeningPerm (π * σ) μ = thickeningPerm π (thickeningPerm σ μ) := by
  have hcomp : AngSphere.map (SumZero.isometry (π * σ)).toLinearIsometry =
      (AngSphere.map (SumZero.isometry π).toLinearIsometry :
        AngSphere (SumZero r d) → AngSphere (SumZero r d)) ∘
        AngSphere.map (SumZero.isometry σ).toLinearIsometry := by
    funext x
    apply AngSphere.ext
    apply Subtype.ext
    ext ij
    rcases ij with ⟨i, j⟩
    rfl
  apply MetricThickening.ext
  simp only [thickeningPerm, MetricThickening.weights_map, hcomp, Finsupp.mapDomain_comp]

/-- The permutation action by pushforward of finite laws on the angular sphere. -/
abbrev thickeningAction (r d : ℕ) (ρ : ℝ) :
    MulAction (Equiv.Perm (Fin r)) (MetricThickening (AngSphere (SumZero r d)) ρ) where
  smul := thickeningPerm
  one_smul := thickeningPerm_one
  mul_smul := thickeningPerm_mul

/-- Each permutation of the angular sphere induces an isometry on the metric thickening. -/
theorem thickeningIsometricAction (r d : ℕ) (ρ : ℝ) :
    @IsIsometricSMul (Equiv.Perm (Fin r)) (MetricThickening (AngSphere (SumZero r d)) ρ)
      _ (thickeningAction r d ρ).toSMul := by
  let := thickeningAction r d ρ
  exact ⟨fun π => isometry_thickeningPerm π⟩

/-- A sufficiently connected thickening admits an equivariant map from the deleted product. -/
theorem exists_equivariant_thickening_of_isConnBelow {r N d : ℕ} {ρ : ℝ} (hr : 0 < r)
    (hY : TopologicalSpace.IsConnBelow (N + 1 - r)
      (MetricThickening (AngSphere (SumZero r d)) ρ)) :
    ∃ g : C(X r N N, MetricThickening (AngSphere (SumZero r d)) ρ),
      ∀ π x, g (deletedPerm π x) = thickeningPerm π (g x) := by
  let := thickeningAction r d ρ
  let := thickeningIsometricAction r d ρ
  obtain ⟨f⟩ := GIndex.nonempty_equivariantMap_of_isConnBelow (G := Equiv.Perm (Fin r))
    (Staircase.complex r N) (Staircase.isFreeAction_complex_realization r N)
    (Staircase.complex_dimension_le r N) hY
  let θ : C(X r N N, (Staircase.complex r N).Realization) :=
    ⟨Staircase.thetaRealization hr, Staircase.continuous_thetaRealization hr⟩
  refine ⟨f.toContinuousMap.comp θ, fun π x => ?_⟩
  have hθ : θ (deletedPerm π x) = π • θ x := Staircase.thetaRealization_tupAct hr π x
  change f (θ (deletedPerm π x)) = π • f (θ x)
  rw [hθ, f.map_smul]

/-- Every nonnegative scale satisfying the connectivity bound belongs to `equivariantScales`. -/
theorem mem_equivariantScales_of_isConnBelow {r N d : ℕ} {ρ : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hY : TopologicalSpace.IsConnBelow (N + 1 - r)
      (MetricThickening (AngSphere (SumZero r d)) ρ)) : ρ ∈ equivariantScales r N d :=
  ⟨hρ, exists_equivariant_thickening_of_isConnBelow hr hY⟩

end QuantifyingDiscontinuity
