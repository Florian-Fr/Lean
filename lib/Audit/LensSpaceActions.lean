module

import TopComb.CechBorel.LensSpaceActions.LensActions
import TopComb.CechBorel.LensSpaceActions.SphereProductInvolutions

/-!
# Axiom audit: actions on cohomology lens spaces and involutions on `S³ × S⁵`

Run with `lake env lean -DwarningAsError=true Audit/LensSpaceActions.lean`.
-/

#check TopComb.Cech.bockstein_naturality
/-- info: 'TopComb.Cech.bockstein_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bockstein_naturality

#check TopComb.Cech.modBockstein
/-- info: 'TopComb.Cech.modBockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modBockstein

#check TopComb.Cech.reduceHom_cohomologyMap
/-- info: 'TopComb.Cech.reduceHom_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.reduceHom_cohomologyMap

#check TopComb.Cech.modBockstein_cohomologyMap
/-- info: 'TopComb.Cech.modBockstein_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.modBockstein_cohomologyMap

#check TopComb.CechBorel.exists_toCech_eq_modBockstein
/-- info: 'TopComb.CechBorel.exists_toCech_eq_modBockstein' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_toCech_eq_modBockstein

#check TopComb.Cech.lensMonomial
/-- info: 'TopComb.Cech.lensMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lensMonomial

#check TopComb.Cech.exists_of_eq_pow
/-- info: 'TopComb.Cech.exists_of_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_of_eq_pow

#check TopComb.Cech.exists_of_eq_lensMonomial
/-- info: 'TopComb.Cech.exists_of_eq_lensMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_of_eq_lensMonomial

#check TopComb.Cech.degreePart_lensMonomial
/-- info: 'TopComb.Cech.degreePart_lensMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.degreePart_lensMonomial

#check TopComb.Cech.IsLensPair
/-- info: 'TopComb.Cech.IsLensPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair

#check TopComb.Cech.IsLensPair.finrank_eq
/-- info: 'TopComb.Cech.IsLensPair.finrank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair.finrank_eq

#check TopComb.Cech.IsLensPair.finrank_even
/-- info: 'TopComb.Cech.IsLensPair.finrank_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair.finrank_even

#check TopComb.Cech.IsLensPair.finrank_odd
/-- info: 'TopComb.Cech.IsLensPair.finrank_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair.finrank_odd

#check TopComb.Cech.IsLensPair.sum_finrank_even
/-- info: 'TopComb.Cech.IsLensPair.sum_finrank_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair.sum_finrank_even

#check TopComb.Cech.IsLensPair.sum_finrank_odd
/-- info: 'TopComb.Cech.IsLensPair.sum_finrank_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair.sum_finrank_odd

#check TopComb.Cech.IsLensPair.subsingleton
/-- info: 'TopComb.Cech.IsLensPair.subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLensPair.subsingleton

#check TopComb.Cech.exists_isLensPair
/-- info: 'TopComb.Cech.exists_isLensPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isLensPair

#check TopComb.sum_finrank_le_card
/-- info: 'TopComb.sum_finrank_le_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_finrank_le_card

#check TopComb.Cech.finrank_degree_eq_sum_componentSet
/-- info: 'TopComb.Cech.finrank_degree_eq_sum_componentSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_degree_eq_sum_componentSet

#check TopComb.Cech.nontrivial_cohomologyRing
/-- info: 'TopComb.Cech.nontrivial_cohomologyRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nontrivial_cohomologyRing

#check TopComb.Cech.evalAt_of_eq_zero
/-- info: 'TopComb.Cech.evalAt_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.evalAt_of_eq_zero

#check TopComb.Cech.finite_connectedComponents_of_values
/-- info: 'TopComb.Cech.finite_connectedComponents_of_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finite_connectedComponents_of_values

#check TopComb.Cech.exists_lens_components
/-- info: 'TopComb.Cech.exists_lens_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_lens_components

#check TopComb.CechBorel.exists_lift_degree_one
/-- info: 'TopComb.CechBorel.exists_lift_degree_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_degree_one

#check TopComb.CechBorel.exists_lift_lensMonomial
/-- info: 'TopComb.CechBorel.exists_lift_lensMonomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_lensMonomial

#check TopComb.CechBorel.totallyNonhomologous_of_isLensPair
/-- info: 'TopComb.CechBorel.totallyNonhomologous_of_isLensPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.totallyNonhomologous_of_isLensPair

#check TopComb.CechBorel.exists_span_fixedPoints
/-- info: 'TopComb.CechBorel.exists_span_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_span_fixedPoints

#check TopComb.CechBorel.gradedEulerChar_of_isLensPair
/-- info: 'TopComb.CechBorel.gradedEulerChar_of_isLensPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.gradedEulerChar_of_isLensPair

#check TopComb.CechBorel.IsLensRing
/-- info: 'TopComb.CechBorel.IsLensRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsLensRing

#check TopComb.CechBorel.exists_lens_fixedPoints
/-- info: 'TopComb.CechBorel.exists_lens_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lens_fixedPoints

#check TopComb.CechBorel.nonempty_fixedPoints_of_isLensRing
/-- info: 'TopComb.CechBorel.nonempty_fixedPoints_of_isLensRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.nonempty_fixedPoints_of_isLensRing

#check TopComb.CechBorel.IsCohomologyLensSpace
/-- info: 'TopComb.CechBorel.IsCohomologyLensSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.IsCohomologyLensSpace

#check TopComb.CechBorel.isCohomologyLensSpace_odd_iff
/-- info: 'TopComb.CechBorel.isCohomologyLensSpace_odd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyLensSpace_odd_iff

#check TopComb.CechBorel.isCohomologyLensSpace_even_iff
/-- info: 'TopComb.CechBorel.isCohomologyLensSpace_even_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyLensSpace_even_iff

#check TopComb.CechBorel.lens_fixedPoints_odd
/-- info: 'TopComb.CechBorel.lens_fixedPoints_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.lens_fixedPoints_odd

#check TopComb.CechBorel.lens_fixedPoints_even
/-- info: 'TopComb.CechBorel.lens_fixedPoints_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.lens_fixedPoints_even

#check TopComb.Cech.subsingleton_cohomology_spheres
/-- info: 'TopComb.Cech.subsingleton_cohomology_spheres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_spheres

#check TopComb.Cech.sq_spheres_eq_zero
/-- info: 'TopComb.Cech.sq_spheres_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_spheres_eq_zero

#check TopComb.Cech.subsingleton_cohomology_four_int
/-- info: 'TopComb.Cech.subsingleton_cohomology_four_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_four_int

#check TopComb.CechBorel.evalComp
/-- info: 'TopComb.CechBorel.evalComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalComp

#check TopComb.CechBorel.evalComp_apply
/-- info: 'TopComb.CechBorel.evalComp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalComp_apply

#check TopComb.CechBorel.evalComp_sq
/-- info: 'TopComb.CechBorel.evalComp_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.evalComp_sq

#check TopComb.CechBorel.exists_lift_evalComp_zero
/-- info: 'TopComb.CechBorel.exists_lift_evalComp_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_evalComp_zero

#check TopComb.CechBorel.exists_lift_sq_one_eq
/-- info: 'TopComb.CechBorel.exists_lift_sq_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lift_sq_one_eq

#check TopComb.CechBorel.exists_smul_ne_of_fixedPoints_projective
/-- info: 'TopComb.CechBorel.exists_smul_ne_of_fixedPoints_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_smul_ne_of_fixedPoints_projective

#check TopComb.CechBorel.involution_sphereProduct_projective
/-- info: 'TopComb.CechBorel.involution_sphereProduct_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereProduct_projective
