module

public import TopComb.MetricThickening.CriticalSphere.TetrahedralQuotient
public import MetricReconstruction.Theorem54General
public import MetricReconstruction.TetrahedralFirstHomology

@[expose] public section

/-!
# The tetrahedral rotation quotient in Remark 5.6

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/TetrahedralQuotient.lean`), where they are also used
for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The space form of the binary tetrahedral group is homeomorphic to the rotation quotient
in Theorem 5.4 for `n = 2`. -/
@[reducible] alias tetrahedralSpaceHomeomorph := TopComb.CriticalSphere.tetrahedralSpaceHomeomorph
/-- The paper's tetrahedral rotation quotient has first integral homology `ℤ/3`. -/
@[reducible] alias tetrahedralRotationQuotientFirstHomologyAddEquiv :=
  TopComb.CriticalSphere.tetrahedralRotationQuotientFirstHomologyAddEquiv
/-- The geodesic critical thickening of the two-sphere is the join with the binary tetrahedral
spherical space form, up to homotopy. -/
@[reducible] alias criticalGeodesicTwoSphereBinaryTetrahedralJoin :=
  TopComb.CriticalSphere.criticalGeodesicTwoSphereBinaryTetrahedralJoin
/-- The chordal critical thickening of the two-sphere is the join with the binary tetrahedral
spherical space form, up to homotopy. -/
@[reducible] alias criticalChordalTwoSphereBinaryTetrahedralJoin :=
  TopComb.CriticalSphere.criticalChordalTwoSphereBinaryTetrahedralJoin

end MetricReconstruction
