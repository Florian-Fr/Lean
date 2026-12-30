module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientSecondHomology
public import MetricReconstruction.RotationQuotientHomology

@[expose] public section

/-!
# Second homology of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientSecondHomology.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The Spin cover of the rotation group is two-connected in dimensions at least three. -/
alias isTwoConnected_rotationSpin := TopComb.CriticalSphere.isTwoConnected_rotationSpin
/-- The order of the binary simplex rotation group annihilates the second integral homology. -/
alias factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero :=
  TopComb.CriticalSphere.factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero
/-- Multiplication by `(n + 2)!` is zero on the geodesic thickening's integral `H_(n+3)`. -/
alias factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero :=
  TopComb.CriticalSphere.factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero
/-- Multiplication by `(n + 2)!` is zero on the chordal thickening's integral `H_(n+3)`. -/
alias factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero :=
  TopComb.CriticalSphere.factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero
/-- The second rational homology of the simplex rotation quotient vanishes. -/
alias isZero_rotationQuotientSecondRationalHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientSecondRationalHomology
/-- The geodesic critical thickening has vanishing rational homology in degree `n + 3`. -/
alias isZero_criticalGeodesicSphereRationalHomology_add_three :=
  TopComb.CriticalSphere.isZero_criticalGeodesicSphereRationalHomology_add_three
/-- The chordal critical thickening has vanishing rational homology in degree `n + 3`. -/
alias isZero_criticalChordalSphereRationalHomology_add_three :=
  TopComb.CriticalSphere.isZero_criticalChordalSphereRationalHomology_add_three

end MetricReconstruction
