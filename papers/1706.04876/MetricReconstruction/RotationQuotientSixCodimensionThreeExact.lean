module

public import MetricReconstruction.RotationQuotientSecondSix
public import MetricReconstruction.RotationQuotientCodimensionThreeExtended

public section

/-! # Integral codimension-three homology for the six-sphere -/

noncomputable section

open AlgebraicTopology CategoryTheory Real TauCeti TopComb TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- The six-sphere rotation quotient has infinite cyclic integral homology in degree 18. -/
theorem rotationQuotientSixHomology_eighteen_equiv_int :
    Nonempty (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 18 ≃+ ℤ) :=
  rotationQuotientCodimensionThreeHomology_equiv_int_of_isZero_secondHomology 6 (by decide)
    isZero_rotationQuotientSixSecondHomology

/-- The critical geodesic six-sphere thickening has infinite cyclic integral homology
in degree 25. -/
theorem criticalGeodesicSixSphereHomology_twentyFive_equiv_int :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 6))
        (arccos (-1 / ((6 : ℝ) + 1))))))).homology 25 ≃+ ℤ) := by
  obtain ⟨e⟩ := rotationQuotientSixHomology_eighteen_equiv_int
  exact ⟨(criticalGeodesicSphereHomologySuccIso 6 17).toLinearEquiv.toAddEquiv.trans e⟩

/-- The critical chordal six-sphere thickening has infinite cyclic integral homology
in degree 25. -/
theorem criticalChordalSixSphereHomology_twentyFive_equiv_int :
    Nonempty (((singularChains ℤ).obj (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere 6)
        (√(2 + 2 / ((6 : ℝ) + 1))))))).homology 25 ≃+ ℤ) := by
  obtain ⟨e⟩ := rotationQuotientSixHomology_eighteen_equiv_int
  exact ⟨(criticalChordalSphereHomologySuccIso 6 17).toLinearEquiv.toAddEquiv.trans e⟩

end MetricReconstruction
