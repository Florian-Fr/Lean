module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalSeven
public import MetricReconstruction.RotationQuotientRationalSix

@[expose] public section

/-!
# Rational homology of the seven-sphere rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientRationalSeven.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- For the spin orbit fibration over `Sⁿ`, the fiber is `Spin(n)`. The homology
of the total space relative to the fiber is that of `Spin(n)` shifted by `n`. -/
alias exists_spinOrbitPair := TopComb.CriticalSphere.exists_spinOrbitPair
/-- When the connecting maps vanish, the finite-dimensional homology of a
pair adds the dimensions of the subspace and relative homology. -/
alias finite_finrank_fieldHomology_pair_of_zero_delta :=
  TopComb.CriticalSphere.finite_finrank_fieldHomology_pair_of_zero_delta
/-- Every rational homology group of `Spin(8)` is finite-dimensional. -/
alias finite_spinEight := TopComb.CriticalSphere.finite_spinEight
/-- The rational Betti numbers of `Spin(8)` are the sums of the fiber and
relative Betti numbers in its orbit fibration. -/
alias finrank_spinEightRationalHomology := TopComb.CriticalSphere.finrank_spinEightRationalHomology
/-- The exact rational Betti numbers of the rotation quotient for the seven-sphere. -/
alias finrank_rotationQuotientSevenRationalHomology :=
  TopComb.CriticalSphere.finrank_rotationQuotientSevenRationalHomology
/-- The exact rational Betti numbers of the critical geodesic thickening of the seven-sphere. -/
alias finrank_criticalGeodesicSevenSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalGeodesicSevenSphereRationalHomology
/-- The exact rational Betti numbers of the critical chordal thickening of the seven-sphere. -/
alias finrank_criticalChordalSevenSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalChordalSevenSphereRationalHomology

end MetricReconstruction
