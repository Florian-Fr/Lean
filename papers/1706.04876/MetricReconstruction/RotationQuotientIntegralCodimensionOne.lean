module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralCodimensionOne
public import MetricReconstruction.RotationQuotientSecondHomology
public import MetricReconstruction.RotationQuotientTopHomology

@[expose] public section

/-!
# Integral homology in codimension one of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientIntegralCodimensionOne.lean`), where
they are also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Multiplication by `p` followed by reduction modulo `p` on integral coefficients. -/
alias modCoefficients := TopComb.CriticalSphere.modCoefficients
/-- The integral coefficient sequence for reduction modulo a nonzero natural number is short exact.
-/
alias modCoefficients_shortExact := TopComb.CriticalSphere.modCoefficients_shortExact
/-- Prime multiplication is injective one degree below the top of a compact connected
manifold whose top integral homology is infinite cyclic. -/
alias codimensionOne_mul_prime_injective :=
  TopComb.CriticalSphere.codimensionOne_mul_prime_injective
/-- The integral homology in codimension one of the simplex rotation quotient is torsion-free. -/
alias rotationQuotientCodimensionOne_nsmul_injective :=
  TopComb.CriticalSphere.rotationQuotientCodimensionOne_nsmul_injective
/-- Rational homology in codimension one vanishes for the simplex rotation quotient when `n ≥ 2`. -/
alias isZero_rotationQuotientCodimensionOneRationalHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientCodimensionOneRationalHomology
/-- Integral homology in codimension one vanishes for the simplex rotation quotient when `n ≥ 2`. -/
alias isZero_rotationQuotientCodimensionOneHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientCodimensionOneHomology
/-- The integral codimension-one homology of the critical geodesic thickening vanishes. -/
alias isZero_criticalGeodesicSphereCodimensionOneHomology :=
  TopComb.CriticalSphere.isZero_criticalGeodesicSphereCodimensionOneHomology
/-- The integral codimension-one homology of the critical chordal thickening vanishes. -/
alias isZero_criticalChordalSphereCodimensionOneHomology :=
  TopComb.CriticalSphere.isZero_criticalChordalSphereCodimensionOneHomology

end MetricReconstruction
