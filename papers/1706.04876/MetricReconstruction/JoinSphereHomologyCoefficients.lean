module

public import TopComb.MetricThickening.CriticalSphere.JoinSphereHomologyCoefficients
public import MetricReconstruction.JoinSphereHomology

@[expose] public section

/-!
# The critical join homology shift with abelian coefficients

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/JoinSphereHomologyCoefficients.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Joining a nonempty compact Hausdorff space with the `n`-sphere shifts each positive
homology degree with abelian coefficients by `n + 1`. -/
@[reducible] alias sphereJoinHomologySuccIsoCoefficients :=
  TopComb.CriticalSphere.sphereJoinHomologySuccIsoCoefficients
/-- The homology shift with arbitrary abelian coefficients in positive degrees, for the
geodesic critical thickening. -/
@[reducible] alias criticalGeodesicSphereHomologySuccIsoCoefficients :=
  TopComb.CriticalSphere.criticalGeodesicSphereHomologySuccIsoCoefficients
/-- The homology shift with arbitrary abelian coefficients in positive degrees, for the
chordal critical thickening. -/
@[reducible] alias criticalChordalSphereHomologySuccIsoCoefficients :=
  TopComb.CriticalSphere.criticalChordalSphereHomologySuccIsoCoefficients

end MetricReconstruction
