module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalSix
public import MetricReconstruction.RotationQuotientRationalFive

@[expose] public section

/-!
# Low-degree rational homology of the six-sphere rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientRationalSix.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Every rational homology group of `Spin(7)` is finite-dimensional. -/
alias finite_spinSeven := TopComb.CriticalSphere.finite_spinSeven
/-- The fifth rational homology of a simplex rotation quotient vanishes in all sphere
dimensions at least six. -/
alias isZero_rotationQuotientFifthRationalHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientFifthRationalHomology
/-- The sixth rational homology of a simplex rotation quotient vanishes in all sphere
dimensions at least six. -/
alias isZero_rotationQuotientSixthRationalHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientSixthRationalHomology
/-- The rational Betti numbers of the simplex rotation quotient for the six-sphere are one
in degrees zero, three, seven, ten, eleven, fourteen, eighteen, and twenty-one. -/
alias finrank_rotationQuotientSixRationalHomology :=
  TopComb.CriticalSphere.finrank_rotationQuotientSixRationalHomology
/-- The critical geodesic thickening of the six-sphere has rational Betti number one in
degrees zero, ten, fourteen, seventeen, eighteen, twenty-one, twenty-five, and twenty-eight. -/
alias finrank_criticalGeodesicSixSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalGeodesicSixSphereRationalHomology
/-- The critical chordal thickening of the six-sphere has the same rational Betti numbers
as its geodesic counterpart. -/
alias finrank_criticalChordalSixSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalChordalSixSphereRationalHomology

end MetricReconstruction
