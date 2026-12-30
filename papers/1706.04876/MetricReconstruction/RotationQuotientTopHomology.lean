module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientTopHomology
public import MetricReconstruction.RotationQuotientHomology
public import MetricReconstruction.RotationQuotientFirstHomology
public import MetricReconstruction.TetrahedralHomology
public import MetricReconstruction.Theorem54

@[expose] public section

/-!
# Top integral homology of simplex rotation quotients

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientTopHomology.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- For `n ≥ 3`, the integral orientation obtained by extending one local orientation by
transport. The first homology vanishes, so transport around any loop is trivial. -/
@[reducible] alias rotationQuotientOrientation := TopComb.CriticalSphere.rotationQuotientOrientation
/-- The top integral homology of `SO(n+1)/A_{n+2}` is infinite cyclic. -/
@[reducible] alias rotationQuotientTopHomologyLinearEquiv :=
  TopComb.CriticalSphere.rotationQuotientTopHomologyLinearEquiv
/-- The top integral homology of the critical geodesic thickening is infinite cyclic
for every `n ≥ 1`. -/
@[reducible] alias criticalGeodesicSphereTopHomologyLinearEquiv :=
  TopComb.CriticalSphere.criticalGeodesicSphereTopHomologyLinearEquiv
/-- The top integral homology of the critical chordal thickening is infinite cyclic
for every `n ≥ 1`. -/
@[reducible] alias criticalChordalSphereTopHomologyLinearEquiv :=
  TopComb.CriticalSphere.criticalChordalSphereTopHomologyLinearEquiv

end MetricReconstruction
