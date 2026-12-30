module

public import TopComb.MetricThickening.CriticalSphere.TetrahedralHomology
public import MetricReconstruction.JoinSphereHomology

@[expose] public section

/-!
# Integral homology of the tetrahedral space form

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/TetrahedralHomology.lean`), where they are also used
for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The third integral homology of the binary tetrahedral space form is `ℤ`. -/
@[reducible] alias binaryTetrahedralThirdHomologyLinearEquiv :=
  TopComb.CriticalSphere.binaryTetrahedralThirdHomologyLinearEquiv
/-- The integral homology of the binary tetrahedral space form vanishes above degree three. -/
alias isZero_binaryTetrahedralHomology_of_three_lt :=
  TopComb.CriticalSphere.isZero_binaryTetrahedralHomology_of_three_lt
/-- The second integral homology of the binary tetrahedral space form vanishes. -/
alias isZero_binaryTetrahedralSecondHomology :=
  TopComb.CriticalSphere.isZero_binaryTetrahedralSecondHomology
/-- The sixth integral homology of the geodesic critical two-sphere thickening is `ℤ`. -/
@[reducible] alias criticalGeodesicTwoSphereSixthHomologyLinearEquiv :=
  TopComb.CriticalSphere.criticalGeodesicTwoSphereSixthHomologyLinearEquiv
/-- The sixth integral homology of the chordal critical two-sphere thickening is `ℤ`. -/
@[reducible] alias criticalChordalTwoSphereSixthHomologyLinearEquiv :=
  TopComb.CriticalSphere.criticalChordalTwoSphereSixthHomologyLinearEquiv
/-- The fifth integral homology of the geodesic critical two-sphere thickening vanishes. -/
alias isZero_criticalGeodesicTwoSphereFifthHomology :=
  TopComb.CriticalSphere.isZero_criticalGeodesicTwoSphereFifthHomology
/-- The fifth integral homology of the chordal critical two-sphere thickening vanishes. -/
alias isZero_criticalChordalTwoSphereFifthHomology :=
  TopComb.CriticalSphere.isZero_criticalChordalTwoSphereFifthHomology
/-- Above degree six the integral homology of the geodesic critical two-sphere thickening
vanishes. -/
alias isZero_criticalGeodesicTwoSphereHomology_of_six_lt :=
  TopComb.CriticalSphere.isZero_criticalGeodesicTwoSphereHomology_of_six_lt
/-- Above degree six the integral homology of the chordal critical two-sphere thickening
vanishes. -/
alias isZero_criticalChordalTwoSphereHomology_of_six_lt :=
  TopComb.CriticalSphere.isZero_criticalChordalTwoSphereHomology_of_six_lt

end MetricReconstruction
