module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalFour
public import MetricReconstruction.RotationQuotientCodimensionTwo

@[expose] public section

/-!
# Rational homology of the simplex rotation quotient for the four-sphere

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientRationalFour.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The homology of compact `Spin(5)` over a field is supported only in the
degrees allowed by the Mayer–Vietoris sequence of its orbit bundle. -/
alias isZero_spinFive_fieldHomology_of_notMem :=
  TopComb.CriticalSphere.isZero_spinFive_fieldHomology_of_notMem
/-- The simplex rotation quotient for `n = 4` has rational homology only in
degrees zero, three, four, six, seven, and ten. -/
alias isZero_rotationQuotientFourRationalHomology_of_notMem :=
  TopComb.CriticalSphere.isZero_rotationQuotientFourRationalHomology_of_notMem
/-- The positive-degree rational homology of the critical geodesic thickening
of the four-sphere is supported in degrees eight, nine, eleven, twelve, and fifteen. -/
alias isZero_criticalGeodesicFourSphereRationalHomology_of_notMem :=
  TopComb.CriticalSphere.isZero_criticalGeodesicFourSphereRationalHomology_of_notMem
/-- The positive-degree rational homology of the critical chordal thickening
of the four-sphere is supported in degrees eight, nine, eleven, twelve, and fifteen. -/
alias isZero_criticalChordalFourSphereRationalHomology_of_notMem :=
  TopComb.CriticalSphere.isZero_criticalChordalFourSphereRationalHomology_of_notMem
/-- Singular homology over a field with coefficients in that field. -/
alias fieldHomology := TopComb.CriticalSphere.fieldHomology
/-- The field Künneth formula for the finite-dimensional homology of a product. -/
alias finite_finrank_fieldHomology_prod := TopComb.CriticalSphere.finite_finrank_fieldHomology_prod
/-- For the simplex rotation quotient for the four-sphere, the third rational
Betti number exceeds the fourth by one. -/
alias finrank_rotationQuotientFourRationalHomology_three_eq :=
  TopComb.CriticalSphere.finrank_rotationQuotientFourRationalHomology_three_eq
/-- For the simplex rotation quotient for the four-sphere, the seventh rational
Betti number exceeds the sixth by one. -/
alias finrank_rotationQuotientFourRationalHomology_seven_eq :=
  TopComb.CriticalSphere.finrank_rotationQuotientFourRationalHomology_seven_eq
/-- Homology below degree `n` agrees for the adjacent compact spin groups
`Spin(n + 1)` and `Spin(n + 2)`. -/
alias nonempty_spinHomology_succIso := TopComb.CriticalSphere.nonempty_spinHomology_succIso
/-- In degree three the rational homology of the simplex rotation quotients
stabilizes once the sphere dimension is at least four. -/
alias nonempty_rotationQuotientRationalHomology_threeIso :=
  TopComb.CriticalSphere.nonempty_rotationQuotientRationalHomology_threeIso
/-- In every sphere dimension at least four the simplex rotation quotient
has a nonzero degree-three rational homology group. -/
alias finrank_rotationQuotientRationalHomology_three_pos :=
  TopComb.CriticalSphere.finrank_rotationQuotientRationalHomology_three_pos
/-- The critical geodesic thickening has a nonzero rational homology group in
degree `n + 4` for every `n ≥ 4`. -/
alias finrank_criticalGeodesicSphereRationalHomology_add_four_pos :=
  TopComb.CriticalSphere.finrank_criticalGeodesicSphereRationalHomology_add_four_pos
/-- The critical chordal thickening has a nonzero rational homology group in
degree `n + 4` for every `n ≥ 4`. -/
alias finrank_criticalChordalSphereRationalHomology_add_four_pos :=
  TopComb.CriticalSphere.finrank_criticalChordalSphereRationalHomology_add_four_pos
/-- Rational singular cohomology with coefficients in the field of rationals. -/
alias ratCoh := TopComb.CriticalSphere.ratCoh
/-- Pullback in rational singular cohomology. -/
alias pull := TopComb.CriticalSphere.pull
/-- The rational singular cup product. -/
alias cup := TopComb.CriticalSphere.cup
/-- Rational cup products commute with pullback. -/
alias cup_natural := TopComb.CriticalSphere.cup_natural
/-- Pullback along the first projection of a square. -/
alias leftPull := TopComb.CriticalSphere.leftPull
/-- Pullback along the second projection of a square. -/
alias rightPull := TopComb.CriticalSphere.rightPull
/-- Pullback along a unital multiplication splits into the two projection classes
and a class vanishing on both factor inclusions when the dimensions agree. -/
alias exists_pull_mul_decomposition := TopComb.CriticalSphere.exists_pull_mul_decomposition
/-- The compact group `Spin(5)` has zero degree-four rational homology. -/
alias isZero_spinFiveRationalHomology_four :=
  TopComb.CriticalSphere.isZero_spinFiveRationalHomology_four
/-- The four-dimensional simplex rotation quotient has zero degree-four rational homology. -/
alias isZero_rotationQuotientFourRationalHomology_four :=
  TopComb.CriticalSphere.isZero_rotationQuotientFourRationalHomology_four
/-- The third rational Betti number of the four-dimensional simplex rotation quotient is one. -/
alias finrank_rotationQuotientFourRationalHomology_three :=
  TopComb.CriticalSphere.finrank_rotationQuotientFourRationalHomology_three
/-- The compact group `Spin(5)` has zero degree-six rational homology. -/
alias isZero_spinFiveRationalHomology_six :=
  TopComb.CriticalSphere.isZero_spinFiveRationalHomology_six
/-- The four-dimensional simplex rotation quotient has zero degree-six rational homology. -/
alias isZero_rotationQuotientFourRationalHomology_six :=
  TopComb.CriticalSphere.isZero_rotationQuotientFourRationalHomology_six
/-- The seventh rational Betti number of the four-dimensional simplex rotation quotient is one. -/
alias finrank_rotationQuotientFourRationalHomology_seven :=
  TopComb.CriticalSphere.finrank_rotationQuotientFourRationalHomology_seven
/-- The rational Betti numbers of the four-dimensional simplex rotation quotient are one
in degrees zero, three, seven, and ten, and zero in every other degree. -/
alias finrank_rotationQuotientFourRationalHomology :=
  TopComb.CriticalSphere.finrank_rotationQuotientFourRationalHomology
/-- The degree-three rational Betti number of the simplex rotation quotient is one
whenever the sphere dimension is at least four. -/
alias finrank_rotationQuotientRationalHomology_three :=
  TopComb.CriticalSphere.finrank_rotationQuotientRationalHomology_three
/-- The critical geodesic thickening of the four-sphere has rational Betti number one in
degrees zero, eight, twelve, and fifteen, and zero in every other degree. -/
alias finrank_criticalGeodesicFourSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalGeodesicFourSphereRationalHomology
/-- The critical chordal thickening of the four-sphere has rational Betti number one in
degrees zero, eight, twelve, and fifteen, and zero in every other degree. -/
alias finrank_criticalChordalFourSphereRationalHomology :=
  TopComb.CriticalSphere.finrank_criticalChordalFourSphereRationalHomology

-- Definitions that other modules of this package unfold are not redefined: their names here refer
-- to the library definitions.
export TopComb.CriticalSphere (leftInclusion rightInclusion)

end MetricReconstruction
