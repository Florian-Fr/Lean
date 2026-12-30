module

public import TopComb.MetricThickening.CriticalSphere.JoinSphereHomology
public import MetricReconstruction.CriticalConnectivity
public import MetricReconstruction.TetrahedralQuotient

@[expose] public section

/-!
# Homology of the critical join in Remark 5.6

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/JoinSphereHomology.lean`), where they are also used
for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Joining a nonempty compact Hausdorff space with the `n`-sphere shifts each positive
integral homology degree by `n + 1`. -/
@[reducible] alias sphereJoinHomologySuccIso := TopComb.CriticalSphere.sphereJoinHomologySuccIso
/-- The homology shift of Remark 5.6 in positive degrees of the rotation quotient, for the
geodesic critical thickening. -/
@[reducible] alias criticalGeodesicSphereHomologySuccIso :=
  TopComb.CriticalSphere.criticalGeodesicSphereHomologySuccIso
/-- The homology shift of Remark 5.6 in positive degrees of the rotation quotient, for the
chordal critical thickening. -/
@[reducible] alias criticalChordalSphereHomologySuccIso :=
  TopComb.CriticalSphere.criticalChordalSphereHomologySuccIso
/-- The reduced homology of the critical geodesic thickening vanishes through degree `n + 1`. -/
alias isZero_criticalGeodesicSphereReducedHomology :=
  TopComb.CriticalSphere.isZero_criticalGeodesicSphereReducedHomology
/-- The reduced homology of the critical chordal thickening vanishes through degree `n + 1`. -/
alias isZero_criticalChordalSphereReducedHomology :=
  TopComb.CriticalSphere.isZero_criticalChordalSphereReducedHomology
/-- Remark 5.6 for the geodesic metric. The reduced homology of the critical thickening
is the reduced homology of the rotation quotient shifted by `n + 1`. -/
@[reducible] alias criticalGeodesicSphereReducedHomologyShiftIso :=
  TopComb.CriticalSphere.criticalGeodesicSphereReducedHomologyShiftIso
/-- Remark 5.6 for the chordal metric. The reduced homology of the critical thickening
is the reduced homology of the rotation quotient shifted by `n + 1`. -/
@[reducible] alias criticalChordalSphereReducedHomologyShiftIso :=
  TopComb.CriticalSphere.criticalChordalSphereReducedHomologyShiftIso
/-- The fourth integral homology of the geodesic critical two-sphere thickening is `ℤ/3`. -/
@[reducible] alias criticalGeodesicTwoSphereFourthHomologyAddEquiv :=
  TopComb.CriticalSphere.criticalGeodesicTwoSphereFourthHomologyAddEquiv
/-- The fourth integral homology of the chordal critical two-sphere thickening is `ℤ/3`. -/
@[reducible] alias criticalChordalTwoSphereFourthHomologyAddEquiv :=
  TopComb.CriticalSphere.criticalChordalTwoSphereFourthHomologyAddEquiv

end MetricReconstruction
