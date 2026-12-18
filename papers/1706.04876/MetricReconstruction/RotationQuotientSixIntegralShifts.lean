module

public import MetricReconstruction.RotationQuotientSecondSix

public section

/-! # The shifted second integral homology of the six-sphere rotation quotient -/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Real TauCeti TopComb
  TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- The critical geodesic six-sphere thickening has zero ninth integral homology. -/
theorem isZero_criticalGeodesicSixSphereHomology_nine :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 6))
        (arccos (-1 / ((6 : ℝ) + 1))))))).homology 9) :=
  isZero_rotationQuotientSixSecondHomology.of_iso (criticalGeodesicSphereHomologySuccIso 6 1)

/-- The critical chordal six-sphere thickening has zero ninth integral homology. -/
theorem isZero_criticalChordalSixSphereHomology_nine :
    IsZero (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere 6)
        (√(2 + 2 / ((6 : ℝ) + 1))))))).homology 9) :=
  isZero_rotationQuotientSixSecondHomology.of_iso (criticalChordalSphereHomologySuccIso 6 1)

end MetricReconstruction
