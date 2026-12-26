module

public import TopComb.HeisenbergGroup.RiemannianComparison
public import TopComb.PointedConvergence.Cones

/-!
# The tangent cone and the asymptotic cone of the Heisenberg group

The dilations are homotheties of the Carnot–Carathéodory distance of the Heisenberg group, so the
group with this distance is a cone: it is isometric to all its rescalings. It is its own tangent
cone and its own asymptotic cone (`isTangentCone_heis`, `isAsymptoticCone_heis`). Since the left
invariant Riemannian distance differs from the Carnot–Carathéodory distance at most by a constant,
**the asymptotic cone of the Heisenberg group with the Riemannian distance is the group with the
Carnot–Carathéodory distance** (`isAsymptoticCone_nil`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Filter TauCeti TopComb.MetricConvergence TopComb.PointedConvergence
open scoped Topology Manifold

namespace TopComb.HeisenbergGroup

namespace Heis

/-- The dilation by `c` as an isometry of the space with the distance multiplied by `c`. -/
noncomputable def scaledIsometryEquiv {c : ℝ} (hc : 0 < c) : ScaledSpace c Heis ≃ᵢ Heis where
  toFun x := dilation c ((toScaled c).symm x)
  invFun p := toScaled c (dilation c⁻¹ p)
  left_inv x := by
    change toScaled c (dilation c⁻¹ (dilation c ((toScaled c).symm x))) = x
    rw [dilation_dilation, inv_mul_cancel₀ hc.ne', dilation_one, Equiv.apply_symm_apply]
  right_inv p := by
    change dilation c ((toScaled c).symm (toScaled c (dilation c⁻¹ p))) = p
    rw [Equiv.symm_apply_apply, dilation_dilation, mul_inv_cancel₀ hc.ne', dilation_one]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    obtain ⟨p, rfl⟩ := (toScaled c).surjective x
    obtain ⟨q, rfl⟩ := (toScaled c).surjective y
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, dist_dilation, dist_toScaled]

/-- **The group with the Carnot–Carathéodory distance is a cone**: it is isometric to all its
rescalings, by the dilations. -/
theorem isScaleInvariant_heis : IsScaleInvariant (1 : Heis) := fun c hc =>
  ⟨scaledIsometryEquiv hc, by
    change dilation c ((toScaled c).symm (toScaled c 1)) = 1
    rw [Equiv.symm_apply_apply, map_one]⟩

/-- The left translations move every point to every other one. -/
theorem pointedIsometric (p q : Heis) : PointedIsometric p q :=
  ⟨IsometryEquiv.constSMul (q * p⁻¹), inv_mul_cancel_right q p⟩

/-- **The tangent cone** of the Heisenberg group with the Carnot–Carathéodory distance at any point
is the group itself. -/
theorem isTangentCone_heis (p : Heis) : IsTangentCone p (1 : Heis) :=
  TendstoPointed.congr isScaleInvariant_heis.isTangentCone
    (.of_forall fun c => (pointedIsometric p 1).scaled c)

/-- **The asymptotic cone** of the Heisenberg group with the Carnot–Carathéodory distance is the
group itself. -/
theorem isAsymptoticCone_heis (p : Heis) : IsAsymptoticCone p (1 : Heis) :=
  (isAsymptoticCone_iff_base p 1).2 isScaleInvariant_heis.isAsymptoticCone

instance : T3Space Nil :=
  Nil.toProdDiffeomorph.toHomeomorph.isEmbedding.t3Space

/-- **The asymptotic cone of the Heisenberg group with the left invariant Riemannian metric**
`dx² + dy² + (dz - x dy)²` is the group with the Carnot–Carathéodory distance (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.4.3). -/
theorem isAsymptoticCone_nil (p : Nil) :
    letI : MetricSpace Nil := MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) Nil
    IsAsymptoticCone p (1 : Heis) := by
  let : MetricSpace Nil := MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) Nil
  refine (isAsymptoticCone_heis 1).of_isApproxIsometry (f := ofNil) (ε := 4 * Real.pi) ⟨?_, ?_⟩ p
  · intro x y
    have h : riemannianDist (ofNil x) (ofNil y) = dist x y := rfl
    rw [← h, abs_sub_comm]
    exact abs_riemannianDist_sub_dist_le _ _
  · intro y
    refine ⟨ofNil.symm y, ?_⟩
    rw [MulEquiv.apply_symm_apply, dist_self]
    positivity

end Heis

end TopComb.HeisenbergGroup
