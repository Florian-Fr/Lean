module

public import MetricReconstruction.Theorem54General
public import TopComb.CellAction.GIndex
public import TopComb.Connectivity.SpaceJoin
public import TauCeti.Topology.Algebra.OrthogonalGroup

@[expose] public section

/-! # Connectivity at the critical geodesic scale -/

noncomputable section

open TopComb TopComb.Discontinuity TopologicalSpace

namespace MetricReconstruction

open RegularFrame

/-- The critical geodesic thickening of `Sⁿ` is `(n + 1)`-connected. The sphere is
`(n - 1)`-connected and the rotation quotient is path connected, so Theorem 5.4 and
the connectivity of a topological join give the result. -/
theorem isConnBelow_criticalGeodesicThickening (n : ℕ) :
    IsConnBelow (n + 2)
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))) := by
  have hquot : IsConnBelow 1 (SimplexRotationQuotient n) := by
    refine (isConnBelow_one_iff _).2 ⟨inferInstance, ?_⟩
    have hmk := QuotientGroup.isQuotientMap_mk (simplexRotationGroup n)
    exact hmk.surjective.pathConnectedSpace hmk.continuous
  exact (IsConnBelow.homotopyEquiv_iff (theorem_5_4_geodesic n) _).2
    (isConnBelow_quotientJoin (Examples.isConnBelow_sphere n) hquot)

end MetricReconstruction
