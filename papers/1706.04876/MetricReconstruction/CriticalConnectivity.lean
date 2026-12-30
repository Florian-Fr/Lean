module

public import TopComb.MetricThickening.CriticalSphere.CriticalConnectivity
public import MetricReconstruction.Theorem54General

@[expose] public section

/-!
# Connectivity at the critical geodesic scale

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/CriticalConnectivity.lean`), where they are also used
for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The critical geodesic thickening of `Sⁿ` is `(n + 1)`-connected. The sphere is
`(n - 1)`-connected and the rotation quotient is path connected, so Theorem 5.4 and
the connectivity of a topological join give the result. -/
alias isConnBelow_criticalGeodesicThickening :=
  TopComb.CriticalSphere.isConnBelow_criticalGeodesicThickening

end MetricReconstruction
