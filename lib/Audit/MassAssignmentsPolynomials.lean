import TopComb.MassAssignments.PolynomialBundle
import TopComb.MassAssignments.PolynomialComponents

/-!
# Audit: partitions of measures and partitions by homogeneous polynomials

P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
no. 1, 41–104, arXiv:2303.01085, Section 9.1.
-/

open TopComb.MassAssignments

#check @TopComb.MassAssignments.exists_isCompact_pullRing_ne_zero
/-- info: 'TopComb.MassAssignments.exists_isCompact_pullRing_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_isCompact_pullRing_ne_zero

#check @TopComb.MassAssignments.IsContinuousFamily
/-- info: 'TopComb.MassAssignments.IsContinuousFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.IsContinuousFamily

#check @TopComb.MassAssignments.isContinuousFamily_of_compactSpace
/-- info: 'TopComb.MassAssignments.isContinuousFamily_of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isContinuousFamily_of_compactSpace

#check @TopComb.MassAssignments.isContinuousFamily_const
/-- info: 'TopComb.MassAssignments.isContinuousFamily_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isContinuousFamily_const

#check @TopComb.MassAssignments.exists_measure_orthant_le
/-- info: 'TopComb.MassAssignments.exists_measure_orthant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_measure_orthant_le

#check @TopComb.MassAssignments.exists_measure_region_le
/-- info: 'TopComb.MassAssignments.exists_measure_region_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_measure_region_le

#check @TopComb.MassAssignments.exists_measure_region_le_of_notMem
/-- info: 'TopComb.MassAssignments.exists_measure_region_le_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_measure_region_le_of_notMem

#check @TopComb.MassAssignments.measure_orthant_eq_of_le
/-- info: 'TopComb.MassAssignments.measure_orthant_eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.measure_orthant_eq_of_le

#check @TopComb.MassAssignments.homPoly
/-- info: 'TopComb.MassAssignments.homPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.homPoly

#check @TopComb.MassAssignments.homPolyEquiv
/-- info: 'TopComb.MassAssignments.homPolyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.homPolyEquiv

#check @TopComb.MassAssignments.finrank_homPoly
/-- info: 'TopComb.MassAssignments.finrank_homPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.finrank_homPoly

#check @TopComb.MassAssignments.toSphere_homPoly_eq_zero
/-- info: 'TopComb.MassAssignments.toSphere_homPoly_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.toSphere_homPoly_eq_zero

#check @TopComb.MassAssignments.PolynomialEmbedding
/-- info: 'TopComb.MassAssignments.PolynomialEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.PolynomialEmbedding

#check @TopComb.MassAssignments.exists_polynomial_regionIntegral_eq
/-- info: 'TopComb.MassAssignments.exists_polynomial_regionIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_polynomial_regionIntegral_eq

#check @TopComb.MassAssignments.exists_polynomial_regionIntegral_eq_of_notMem
/-- info: 'TopComb.MassAssignments.exists_polynomial_regionIntegral_eq_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_polynomial_regionIntegral_eq_of_notMem

#check @TopComb.MassAssignments.exists_polynomial_measure_le
/-- info: 'TopComb.MassAssignments.exists_polynomial_measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_polynomial_measure_le

#check @TopComb.MassAssignments.exists_polynomial_measure_le_of_notMem
/-- info: 'TopComb.MassAssignments.exists_polynomial_measure_le_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_polynomial_measure_le_of_notMem

#check @TopComb.MassAssignments.exists_homPoly_measure_le
/-- info: 'TopComb.MassAssignments.exists_homPoly_measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_homPoly_measure_le

#check @TopComb.MassAssignments.exists_homPoly_integral_eq
/-- info: 'TopComb.MassAssignments.exists_homPoly_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_homPoly_integral_eq

#check @TopComb.MassAssignments.exists_mvPolynomial_measure_le
/-- info: 'TopComb.MassAssignments.exists_mvPolynomial_measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_mvPolynomial_measure_le

#check @TopComb.MassAssignments.exists_mvPolynomial_integral_eq
/-- info: 'TopComb.MassAssignments.exists_mvPolynomial_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_mvPolynomial_integral_eq

#check @TopComb.MassAssignments.componentConst
/-- info: 'TopComb.MassAssignments.componentConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.componentConst

#check @TopComb.MassAssignments.exists_degrees
/-- info: 'TopComb.MassAssignments.exists_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_degrees

#check @TopComb.MassAssignments.exists_mvPolynomial_component_lt
/-- info: 'TopComb.MassAssignments.exists_mvPolynomial_component_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_mvPolynomial_component_lt

#check @TopComb.MassAssignments.exists_homPoly_component_lt
/-- info: 'TopComb.MassAssignments.exists_homPoly_component_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_homPoly_component_lt

#check @TopComb.MassAssignments.exists_mvPolynomial_component_lt_affine
/-- info: 'TopComb.MassAssignments.exists_mvPolynomial_component_lt_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_mvPolynomial_component_lt_affine

#check @TopComb.MassAssignments.polyBundle
/-- info: 'TopComb.MassAssignments.polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.polyBundle

#check @TopComb.MassAssignments.polyBundleFiberEquiv
/-- info: 'TopComb.MassAssignments.polyBundleFiberEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.polyBundleFiberEquiv

#check @TopComb.MassAssignments.hasRank_polyBundle
/-- info: 'TopComb.MassAssignments.hasRank_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.hasRank_polyBundle

#check @TopComb.MassAssignments.polyBundleEmbedding
/-- info: 'TopComb.MassAssignments.polyBundleEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.polyBundleEmbedding

#check @TopComb.MassAssignments.exists_regionIntegral_eq_of_le_polyBundle
/-- info: 'TopComb.MassAssignments.exists_regionIntegral_eq_of_le_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_regionIntegral_eq_of_le_polyBundle

#check @TopComb.MassAssignments.exists_measure_le_of_le_polyBundle
/-- info: 'TopComb.MassAssignments.exists_measure_le_of_le_polyBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_measure_le_of_le_polyBundle
