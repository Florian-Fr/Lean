module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalFive
public import MetricReconstruction.RotationQuotientRationalFour

@[expose] public section

/-!
# Rational homology of the five-sphere rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientRationalFive.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The rational homology of Spin(6) can occur only in the support of the
fiber and its five-degree shift. -/
alias isZero_spinSixRationalHomology_of_notMem :=
  TopComb.CriticalSphere.isZero_spinSixRationalHomology_of_notMem
/-- The rotation quotient for the five-sphere has rational homology only in
degrees zero, three, five, seven, eight, ten, twelve, and fifteen. -/
alias isZero_rotationQuotientFiveRationalHomology_of_notMem :=
  TopComb.CriticalSphere.isZero_rotationQuotientFiveRationalHomology_of_notMem
/-- The rational Betti number of the simplex rotation quotient for the five-sphere
is one in degrees zero, three, five, seven, eight, ten, twelve, and fifteen. -/
alias finrank_rotationQuotientFiveRationalHomology :=
  TopComb.CriticalSphere.finrank_rotationQuotientFiveRationalHomology
/-- Every simplex rotation quotient with sphere dimension at least four has
vanishing fourth rational homology. -/
alias isZero_rotationQuotientFourthRationalHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientFourthRationalHomology
/-- The critical geodesic thickening of the five-sphere has rational Betti number one in
degrees zero, nine, eleven, thirteen, fourteen, sixteen, eighteen, and twenty-one. -/
alias finrank_criticalGeodesicFiveSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalGeodesicFiveSphereRationalHomology
/-- The critical chordal thickening of the five-sphere has the same rational Betti numbers
as its geodesic counterpart. -/
alias finrank_criticalChordalFiveSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalChordalFiveSphereRationalHomology

end MetricReconstruction
