module

public import TopComb.MetricThickening.CriticalSphere.Theorem54General
public import MetricReconstruction.SimplexModuli

@[expose] public section

/-!
# Theorem 5.4 of arXiv:1706.04876

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/Theorem54General.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Theorem 5.4 for the geodesic metric. The join with `Sⁿ` represents the
`(n + 1)`-fold suspension. -/
@[reducible] alias theorem_5_4_geodesic := TopComb.CriticalSphere.theorem_5_4_geodesic
/-- Theorem 5.4 for the chordal metric, with critical diameter
`sqrt (2 + 2 / (n + 1))`. -/
@[reducible] alias theorem_5_4_chordal := TopComb.CriticalSphere.theorem_5_4_chordal

end MetricReconstruction
