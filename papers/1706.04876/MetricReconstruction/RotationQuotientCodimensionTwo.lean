module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientCodimensionTwo
public import MetricReconstruction.RotationQuotientIntegralCodimensionOne

@[expose] public section

/-!
# Homology in codimension two of simplex rotation quotients

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientCodimensionTwo.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The product of unit quaternion groups, with its product topology, models compact `Spin(4)`. -/
@[reducible] alias spinFourQuaternionUnitaryEquiv :=
  TopComb.CriticalSphere.spinFourQuaternionUnitaryEquiv
/-- Over a field, the homology of the compact Spin group in dimension four is supported
in degrees zero, three, and six. -/
alias isZero_spinFour_fieldHomology := TopComb.CriticalSphere.isZero_spinFour_fieldHomology
/-- The two stereographic charts of the Spin orbit sphere give an open cover by spaces
homotopy equivalent to the fiber. Their intersection is homotopy equivalent to the
product of the equator and the fiber. -/
alias exists_spinOrbitHomotopyCover := TopComb.CriticalSphere.exists_spinOrbitHomotopyCover
/-- The field homology of the next Spin group vanishes if the fiber vanishes in the
chosen degree and its homology with the equator vanishes in the preceding degree.
The two possible equator contributions use fiber degrees `b` and `b - n`. -/
alias isZero_spinFieldHomology_sphereStep :=
  TopComb.CriticalSphere.isZero_spinFieldHomology_sphereStep
/-- With field coefficients, homology of the compact Spin group in the two degrees below the
top and in every degree above the top vanishes. -/
alias isZero_spinFieldHomology_high := TopComb.CriticalSphere.isZero_spinFieldHomology_high
/-- Singular homology over `ZMod p`, restricted to integral scalars, computes singular homology
formed in integral modules with coefficients `ZMod p`. -/
@[reducible] alias singularHomologyRestrictModPrimeIso :=
  TopComb.CriticalSphere.singularHomologyRestrictModPrimeIso
/-- If next-degree homology vanishes over every prime field, multiplication by any positive
integer is injective on the given integral homology group. -/
alias injective_nsmul_singularHomology_of_isZero_modPrime :=
  TopComb.CriticalSphere.injective_nsmul_singularHomology_of_isZero_modPrime
/-- Torsion-free integral homology vanishes in any degree in which rational homology vanishes. -/
alias isZero_singularHomology_int_of_rational_and_nsmul_injective :=
  TopComb.CriticalSphere.isZero_singularHomology_int_of_rational_and_nsmul_injective
/-- The compact Spin group has zero integral homology two degrees below the top. -/
alias isZero_spinCodimensionTwoHomology := TopComb.CriticalSphere.isZero_spinCodimensionTwoHomology
/-- The order of the binary simplex rotation group annihilates the integral homology
of the rotation quotient two degrees below the top. -/
alias factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero :=
  TopComb.CriticalSphere.factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero
/-- The rational homology of the simplex rotation quotient vanishes two degrees below the top. -/
alias isZero_rotationQuotientCodimensionTwoRationalHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientCodimensionTwoRationalHomology
/-- The order of the binary simplex rotation group annihilates integral homology
two degrees below the top for the critical geodesic thickening. -/
alias factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero :=
  TopComb.CriticalSphere.factorial_nsmul_id_criticalGeodesicSphereCodimensionTwoHomology_eq_zero
/-- The order of the binary simplex rotation group annihilates integral homology
two degrees below the top for the critical chordal thickening. -/
alias factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero :=
  TopComb.CriticalSphere.factorial_nsmul_id_criticalChordalSphereCodimensionTwoHomology_eq_zero
/-- Rational homology two degrees below the top vanishes for the critical geodesic thickening. -/
alias isZero_criticalGeodesicSphereCodimensionTwoRationalHomology :=
  TopComb.CriticalSphere.isZero_criticalGeodesicSphereCodimensionTwoRationalHomology
/-- Rational homology two degrees below the top vanishes for the critical chordal thickening. -/
alias isZero_criticalChordalSphereCodimensionTwoRationalHomology :=
  TopComb.CriticalSphere.isZero_criticalChordalSphereCodimensionTwoRationalHomology
/-- The double cover by the compact Spin group induces an isomorphism on rational homology. -/
@[reducible] alias spinRationalHomologyIsoRotation :=
  TopComb.CriticalSphere.spinRationalHomologyIsoRotation
/-- Compact `Spin(4)` is homeomorphic to a product of two three-spheres. -/
@[reducible] alias spinFourSphereHomeomorph := TopComb.CriticalSphere.spinFourSphereHomeomorph
/-- For `n = 3`, the simplex rotation quotient has degree-three rational homology
of dimension two. -/
alias finrank_rotationQuotientThreeRationalHomology_three :=
  TopComb.CriticalSphere.finrank_rotationQuotientThreeRationalHomology_three
/-- Extending coefficients from the integers to the rationals preserves a homology
isomorphism, including one between different degrees. -/
@[reducible] alias rationalHomologyIsoOfIntegralIso :=
  TopComb.CriticalSphere.rationalHomologyIsoOfIntegralIso
/-- The critical geodesic thickening of the three-sphere has degree-seven rational homology
of dimension two. -/
alias finrank_criticalGeodesicThreeSphereRationalHomology_seven :=
  TopComb.CriticalSphere.finrank_criticalGeodesicThreeSphereRationalHomology_seven
/-- The critical chordal thickening of the three-sphere has degree-seven rational homology
of dimension two. -/
alias finrank_criticalChordalThreeSphereRationalHomology_seven :=
  TopComb.CriticalSphere.finrank_criticalChordalThreeSphereRationalHomology_seven

end MetricReconstruction
