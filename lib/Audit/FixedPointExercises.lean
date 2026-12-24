module

import TopComb.CechBorel.FixedPointExercises.CayleyPlanes
import TopComb.CechBorel.FixedPointExercises.CollapsedProducts
import TopComb.CechBorel.FixedPointExercises.ComplexProjectiveCohomology
import TopComb.CechBorel.FixedPointExercises.FreeInvolutionForms
import TopComb.CechBorel.FixedPointExercises.PermutedMonomials
import TopComb.CechBorel.FixedPointExercises.PowerEquation
import TopComb.CechBorel.FixedPointExercises.QuaternionicPlanes
import TopComb.CechBorel.FixedPointExercises.RealProjectiveCohomology
import TopComb.CechBorel.FixedPointExercises.SemifreeProjectiveActions
import TopComb.CechBorel.FixedPointExercises.SphereProductProjective
import TopComb.CechBorel.FixedPointExercises.SquareRestrictions
import TopComb.CechBorel.FixedPointExercises.SwappedSphereProducts
import TopComb.CechBorel.FixedPointExercises.TwoCellExamples

/-! # Axiom audit of the library: fixed point theorems for the exercises on projective spaces

Prints the results of `TopComb/CechBorel/FixedPointExercises/` and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/FixedPointExercises.lean`. -/

#check TopComb.CechBorel.rankENat_of_projective
/--
info: 'TopComb.CechBorel.rankENat_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rankENat_of_projective

#check TopComb.CechBorel.isModCohomologyDisk_of_projective
/--
info: 'TopComb.CechBorel.isModCohomologyDisk_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isModCohomologyDisk_of_projective

#check TopComb.CechBorel.isModCohomologySphere_of_projective
/--
info: 'TopComb.CechBorel.isModCohomologySphere_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isModCohomologySphere_of_projective

#check TopComb.CechBorel.fixedPoints_cayleyPlane_three
/--
info: 'TopComb.CechBorel.fixedPoints_cayleyPlane_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_cayleyPlane_three

#check TopComb.CechBorel.fact_prime_five
/--
info: 'TopComb.CechBorel.fact_prime_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fact_prime_five

#check TopComb.CechBorel.card_components_cayleyPlane_five
/--
info: 'TopComb.CechBorel.card_components_cayleyPlane_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_components_cayleyPlane_five

#check TopComb.Cech.subsingleton_cohomology_of_contractibleSpace
/--
info: 'TopComb.Cech.subsingleton_cohomology_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_contractibleSpace

#check TopComb.Cech.surjective_cohomologyRestriction_of_retract
/--
info: 'TopComb.Cech.surjective_cohomologyRestriction_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_cohomologyRestriction_of_retract

#check TopComb.Cech.bijective_restrictMap_of_retract
/--
info: 'TopComb.Cech.bijective_restrictMap_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_restrictMap_of_retract

#check TopComb.Cech.collapseMap
/--
info: 'TopComb.Cech.collapseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.collapseMap

#check TopComb.Cech.continuous_collapseMap
/--
info: 'TopComb.Cech.continuous_collapseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_collapseMap

#check TopComb.Cech.CollapsedProduct
/--
info: 'TopComb.Cech.CollapsedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct

#check TopComb.Cech.CollapsedProduct.mk
/--
info: 'TopComb.Cech.CollapsedProduct.mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.mk

#check TopComb.Cech.CollapsedProduct.continuous_mk
/--
info: 'TopComb.Cech.CollapsedProduct.continuous_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.continuous_mk

#check TopComb.Cech.CollapsedProduct.surjective_mk
/--
info: 'TopComb.Cech.CollapsedProduct.surjective_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.surjective_mk

#check TopComb.Cech.CollapsedProduct.proj
/--
info: 'TopComb.Cech.CollapsedProduct.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.proj

#check TopComb.Cech.CollapsedProduct.continuous_proj
/--
info: 'TopComb.Cech.CollapsedProduct.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.continuous_proj

#check TopComb.Cech.CollapsedProduct.proj_mk
/--
info: 'TopComb.Cech.CollapsedProduct.proj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.proj_mk

#check TopComb.Cech.CollapsedProduct.mk_eq_mk_iff
/--
info: 'TopComb.Cech.CollapsedProduct.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.mk_eq_mk_iff

#check TopComb.Cech.CollapsedProduct.isClosedMap_mk
/--
info: 'TopComb.Cech.CollapsedProduct.isClosedMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.isClosedMap_mk

#check TopComb.Cech.CollapsedProduct.sectionMap
/--
info: 'TopComb.Cech.CollapsedProduct.sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.sectionMap

#check TopComb.Cech.CollapsedProduct.continuous_sectionMap
/--
info: 'TopComb.Cech.CollapsedProduct.continuous_sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.continuous_sectionMap

#check TopComb.Cech.CollapsedProduct.isClosed_range_sectionMap
/--
info: 'TopComb.Cech.CollapsedProduct.isClosed_range_sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.isClosed_range_sectionMap

#check TopComb.Cech.CollapsedProduct.mk_preimage_range_sectionMap
/--
info: 'TopComb.Cech.CollapsedProduct.mk_preimage_range_sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.mk_preimage_range_sectionMap

#check TopComb.Cech.CollapsedProduct.relEquiv
/--
info: 'TopComb.Cech.CollapsedProduct.relEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.relEquiv

#check TopComb.Cech.CollapsedProduct.proj_sectionMap
/--
info: 'TopComb.Cech.CollapsedProduct.proj_sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.proj_sectionMap

#check TopComb.Cech.CollapsedProduct.contractibleSpace_range_sectionMap
/--
info: 'TopComb.Cech.CollapsedProduct.contractibleSpace_range_sectionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.contractibleSpace_range_sectionMap

#check TopComb.Cech.CollapsedProduct.cohomologyEquiv
/--
info: 'TopComb.Cech.CollapsedProduct.cohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.cohomologyEquiv

#check TopComb.Cech.CollapsedProduct.connectedSpace
/--
info: 'TopComb.Cech.CollapsedProduct.connectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.connectedSpace

#check TopComb.Cech.CollapsedProduct.mulAction
/--
info: 'TopComb.Cech.CollapsedProduct.mulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.mulAction

#check TopComb.Cech.CollapsedProduct.proj_smul
/--
info: 'TopComb.Cech.CollapsedProduct.proj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.proj_smul

#check TopComb.Cech.CollapsedProduct.smul_eq_iff
/--
info: 'TopComb.Cech.CollapsedProduct.smul_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.smul_eq_iff

#check TopComb.Cech.CollapsedProduct.continuousSMul
/--
info: 'TopComb.Cech.CollapsedProduct.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.continuousSMul

#check TopComb.Cech.CollapsedProduct.continuousConstSMul
/--
info: 'TopComb.Cech.CollapsedProduct.continuousConstSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.continuousConstSMul

#check TopComb.Cech.CollapsedProduct.nonempty_fixedPoints_homeomorph
/--
info: 'TopComb.Cech.CollapsedProduct.nonempty_fixedPoints_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.nonempty_fixedPoints_homeomorph

#check TopComb.Cech.CollapsedProduct.segGap
/--
info: 'TopComb.Cech.CollapsedProduct.segGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.segGap

#check TopComb.Cech.CollapsedProduct.diskGap
/--
info: 'TopComb.Cech.CollapsedProduct.diskGap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.diskGap

#check TopComb.Cech.CollapsedProduct.segGap_rel
/--
info: 'TopComb.Cech.CollapsedProduct.segGap_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.segGap_rel

#check TopComb.Cech.CollapsedProduct.diskGap_rel
/--
info: 'TopComb.Cech.CollapsedProduct.diskGap_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.diskGap_rel

#check TopComb.Cech.CollapsedProduct.suspension_cohomology
/--
info: 'TopComb.Cech.CollapsedProduct.suspension_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.suspension_cohomology

#check TopComb.Cech.CollapsedProduct.join_cohomology
/--
info: 'TopComb.Cech.CollapsedProduct.join_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CollapsedProduct.join_cohomology

#check TopComb.Cech.nonempty_cohomology_zero_equiv
/--
info: 'TopComb.Cech.nonempty_cohomology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_cohomology_zero_equiv

#check TopComb.Cech.subsingleton_cohomology_sphere
/--
info: 'TopComb.Cech.subsingleton_cohomology_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_sphere

#check TopComb.Cech.HopfSphere
/--
info: 'TopComb.Cech.HopfSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HopfSphere

#check TopComb.Cech.hopfOrbitHomeomorph
/--
info: 'TopComb.Cech.hopfOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfOrbitHomeomorph

#check TopComb.Cech.hopfSphere_free
/--
info: 'TopComb.Cech.hopfSphere_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hopfSphere_free

#check TopComb.Cech.isLocallyEuclidean_complexProjectiveSpace
/--
info: 'TopComb.Cech.isLocallyEuclidean_complexProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isLocallyEuclidean_complexProjectiveSpace

#check TopComb.Cech.subsingleton_cohomology_hopfSphere
/--
info: 'TopComb.Cech.subsingleton_cohomology_hopfSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_hopfSphere

#check TopComb.Cech.orbitCohomologyEquiv
/--
info: 'TopComb.Cech.orbitCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.orbitCohomologyEquiv

#check TopComb.Cech.finitistic_orbit
/--
info: 'TopComb.Cech.finitistic_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finitistic_orbit

#check TopComb.Cech.injective_gysinCup
/--
info: 'TopComb.Cech.injective_gysinCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_gysinCup

#check TopComb.Cech.surjective_gysinCup
/--
info: 'TopComb.Cech.surjective_gysinCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_gysinCup

#check TopComb.Cech.cohomology_complexProjectiveSpace
/--
info: 'TopComb.Cech.cohomology_complexProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomology_complexProjectiveSpace

#check TopComb.Cech.sq_two_complexProjectiveSpace_ne_zero
/--
info: 'TopComb.Cech.sq_two_complexProjectiveSpace_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.sq_two_complexProjectiveSpace_ne_zero

#check TopComb.CechBorel.ringCup_comm_of_even
/--
info: 'TopComb.CechBorel.ringCup_comm_of_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.ringCup_comm_of_even

#check TopComb.CechBorel.involutionForm
/--
info: 'TopComb.CechBorel.involutionForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involutionForm

#check TopComb.CechBorel.involutionForm_add_left
/--
info: 'TopComb.CechBorel.involutionForm_add_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involutionForm_add_left

#check TopComb.CechBorel.involutionForm_add_right
/--
info: 'TopComb.CechBorel.involutionForm_add_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involutionForm_add_right

#check TopComb.CechBorel.involutionForm_comm
/--
info: 'TopComb.CechBorel.involutionForm_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involutionForm_comm

#check TopComb.CechBorel.exists_cup_eq_add_of_free
/--
info: 'TopComb.CechBorel.exists_cup_eq_add_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_cup_eq_add_of_free

#check TopComb.CechBorel.even_involutionForm_self
/--
info: 'TopComb.CechBorel.even_involutionForm_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.even_involutionForm_self

#check TopComb.exists_involution_basis
/--
info: 'TopComb.exists_involution_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_involution_basis

#check TopComb.mem_span_fixed_of_permutation
/--
info: 'TopComb.mem_span_fixed_of_permutation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_span_fixed_of_permutation

#check TopComb.exteriorMap_extBasis_eq_prod
/--
info: 'TopComb.exteriorMap_extBasis_eq_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exteriorMap_extBasis_eq_prod

#check TopComb.mem_span_of_involution
/--
info: 'TopComb.mem_span_of_involution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_span_of_involution

#check TopComb.prod_mul_ne_zero_of_involution
/--
info: 'TopComb.prod_mul_ne_zero_of_involution' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prod_mul_ne_zero_of_involution

#check TopComb.bijective_exteriorMap_of_linearIndependent
/--
info: 'TopComb.bijective_exteriorMap_of_linearIndependent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_exteriorMap_of_linearIndependent

#check TopComb.exists_of_eq_list_prod
/--
info: 'TopComb.exists_of_eq_list_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_eq_list_prod

#check TopComb.exists_exteriorMap_extBasis
/--
info: 'TopComb.exists_exteriorMap_extBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_exteriorMap_extBasis

#check TopComb.of_mem_span_extBasis
/--
info: 'TopComb.of_mem_span_extBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_mem_span_extBasis

#check TopComb.subsingleton_of_exteriorMap
/--
info: 'TopComb.subsingleton_of_exteriorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_exteriorMap

#check TopComb.span_eq_top_of_exteriorMap
/--
info: 'TopComb.span_eq_top_of_exteriorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.span_eq_top_of_exteriorMap

#check TopComb.finrank_top_of_exteriorMap
/--
info: 'TopComb.finrank_top_of_exteriorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_top_of_exteriorMap

#check TopComb.finrank_quotient_range_le
/--
info: 'TopComb.finrank_quotient_range_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_quotient_range_le

#check TopComb.CechBorel.exists_power_equation
/--
info: 'TopComb.CechBorel.exists_power_equation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_power_equation

#check TopComb.CechBorel.degreePart_ringPower_one_eq_zero
/--
info: 'TopComb.CechBorel.degreePart_ringPower_one_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.degreePart_ringPower_one_eq_zero

#check TopComb.CechBorel.eval_eq_half_mul
/--
info: 'TopComb.CechBorel.eval_eq_half_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.eval_eq_half_mul

#check TopComb.CechBorel.derivative_eval_eq_half
/--
info: 'TopComb.CechBorel.derivative_eval_eq_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.derivative_eval_eq_half

#check TopComb.CechBorel.exists_component_equations
/--
info: 'TopComb.CechBorel.exists_component_equations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_component_equations

#check TopComb.CechBorel.groupMap_four_eq_zero_of_ringPower_eq_zero
/--
info: 'TopComb.CechBorel.groupMap_four_eq_zero_of_ringPower_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.groupMap_four_eq_zero_of_ringPower_eq_zero

#check TopComb.CechBorel.card_ne_of_derivative_eval_eq_one
/--
info: 'TopComb.CechBorel.card_ne_of_derivative_eval_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.card_ne_of_derivative_eval_eq_one

#check TopComb.CechBorel.exists_quaternionic_component
/--
info: 'TopComb.CechBorel.exists_quaternionic_component' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_quaternionic_component

#check TopComb.CechBorel.orbitMk_smul
/--
info: 'TopComb.CechBorel.orbitMk_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitMk_smul

#check TopComb.CechBorel.orbitRingMap
/--
info: 'TopComb.CechBorel.orbitRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitRingMap

#check TopComb.CechBorel.bijective_orbitRingMap
/--
info: 'TopComb.CechBorel.bijective_orbitRingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_orbitRingMap

#check TopComb.CechBorel.orbitRingEquiv
/--
info: 'TopComb.CechBorel.orbitRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitRingEquiv

#check TopComb.CechBorel.orbitRingEquiv_cup
/--
info: 'TopComb.CechBorel.orbitRingEquiv_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitRingEquiv_cup

#check TopComb.CechBorel.orbitRingEquiv_one
/--
info: 'TopComb.CechBorel.orbitRingEquiv_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.orbitRingEquiv_one

#check TopComb.CechBorel.bijective_sum_of_generators
/--
info: 'TopComb.CechBorel.bijective_sum_of_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_sum_of_generators

#check TopComb.CechBorel.isCohomologyProjectiveSpace_orbits
/--
info: 'TopComb.CechBorel.isCohomologyProjectiveSpace_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyProjectiveSpace_orbits

#check TopComb.CechBorel.antipodal_free
/--
info: 'TopComb.CechBorel.antipodal_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.antipodal_free

#check TopComb.CechBorel.antipodalOrbitHomeomorph
/--
info: 'TopComb.CechBorel.antipodalOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.antipodalOrbitHomeomorph

#check TopComb.CechBorel.isLocallyEuclidean_realProjectiveSpace
/--
info: 'TopComb.CechBorel.isLocallyEuclidean_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isLocallyEuclidean_realProjectiveSpace

#check TopComb.CechBorel.isCohomologyProjectiveSpace_realProjectiveSpace
/--
info: 'TopComb.CechBorel.isCohomologyProjectiveSpace_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isCohomologyProjectiveSpace_realProjectiveSpace

#check TopComb.CechBorel.fixedPoints_eq_univ_of_preconnected
/--
info: 'TopComb.CechBorel.fixedPoints_eq_univ_of_preconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_eq_univ_of_preconnected

#check TopComb.CechBorel.preconnectedSpace_fixedPoints_three
/--
info: 'TopComb.CechBorel.preconnectedSpace_fixedPoints_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.preconnectedSpace_fixedPoints_three

#check TopComb.CechBorel.cohomology_three_realProjectiveSpace
/--
info: 'TopComb.CechBorel.cohomology_three_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.cohomology_three_realProjectiveSpace

#check TopComb.CechBorel.fixedPoints_circleRoots_of_semifree
/--
info: 'TopComb.CechBorel.fixedPoints_circleRoots_of_semifree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_circleRoots_of_semifree

#check TopComb.CechBorel.fixedPoints_realProjectiveSpace_eq_univ
/--
info: 'TopComb.CechBorel.fixedPoints_realProjectiveSpace_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.fixedPoints_realProjectiveSpace_eq_univ

#check TopComb.CechBorel.exists_circle_sphere
/--
info: 'TopComb.CechBorel.exists_circle_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_circle_sphere

#check TopComb.CechBorel.exists_free_circle_action_realProjectiveSpace
/--
info: 'TopComb.CechBorel.exists_free_circle_action_realProjectiveSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_free_circle_action_realProjectiveSpace

#check TopComb.CechBorel.degrees_of_sq_fixed_ne_zero
/--
info: 'TopComb.CechBorel.degrees_of_sq_fixed_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.degrees_of_sq_fixed_ne_zero

#check TopComb.CechBorel.sq_projective_ne_zero
/--
info: 'TopComb.CechBorel.sq_projective_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_projective_ne_zero

#check TopComb.CechBorel.sq_sphereProduct_eq_zero
/--
info: 'TopComb.CechBorel.sq_sphereProduct_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_sphereProduct_eq_zero

#check TopComb.CechBorel.degrees_of_fixedPoints_projective_three
/--
info: 'TopComb.CechBorel.degrees_of_fixedPoints_projective_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.degrees_of_fixedPoints_projective_three

#check TopComb.CechBorel.exists_eq_wAct_of_toCech_eq_zero
/--
info: 'TopComb.CechBorel.exists_eq_wAct_of_toCech_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_eq_wAct_of_toCech_eq_zero

#check TopComb.CechBorel.exists_lower_class
/--
info: 'TopComb.CechBorel.exists_lower_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_lower_class

#check TopComb.CechBorel.sq_fixed_pair_eq_zero_of_lt
/--
info: 'TopComb.CechBorel.sq_fixed_pair_eq_zero_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_fixed_pair_eq_zero_of_lt

#check TopComb.CechBorel.sq_fixed_pair_eq_zero_iff
/--
info: 'TopComb.CechBorel.sq_fixed_pair_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_fixed_pair_eq_zero_iff

#check TopComb.CechBorel.rank_pair_singleton
/--
info: 'TopComb.CechBorel.rank_pair_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rank_pair_singleton

#check TopComb.CechBorel.sq_singleton_eq_zero_iff
/--
info: 'TopComb.CechBorel.sq_singleton_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_singleton_eq_zero_iff

#check TopComb.CechBorel.exists_fixed_pair_ranks
/--
info: 'TopComb.CechBorel.exists_fixed_pair_ranks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_fixed_pair_ranks

#check TopComb.CechBorel.sq_fixed_eq_zero_of_lt
/--
info: 'TopComb.CechBorel.sq_fixed_eq_zero_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_fixed_eq_zero_of_lt

#check TopComb.CechBorel.sq_fixed_eq_zero_iff
/--
info: 'TopComb.CechBorel.sq_fixed_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sq_fixed_eq_zero_iff

#check TopComb.CechBorel.rank_cylinder_of_two_le
/--
info: 'TopComb.CechBorel.rank_cylinder_of_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.rank_cylinder_of_two_le

#check TopComb.CechBorel.involution_cylinder_pair_eq
/--
info: 'TopComb.CechBorel.involution_cylinder_pair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_cylinder_pair_eq

#check TopComb.CechBorel.involution_sphereMap_eq
/--
info: 'TopComb.CechBorel.involution_sphereMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.involution_sphereMap_eq

#check TopComb.IsAnticommuting.map
/--
info: 'TopComb.IsAnticommuting.map' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAnticommuting.map

#check TopComb.CechBorel.pullRing
/--
info: 'TopComb.CechBorel.pullRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullRing

#check TopComb.CechBorel.pullRing_of
/--
info: 'TopComb.CechBorel.pullRing_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullRing_of

#check TopComb.CechBorel.pullRing_apply
/--
info: 'TopComb.CechBorel.pullRing_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.pullRing_apply

#check TopComb.CechBorel.exists_swapped_generators
/--
info: 'TopComb.CechBorel.exists_swapped_generators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_swapped_generators

#check TopComb.CechBorel.finrank_HG_le_of_swapped
/--
info: 'TopComb.CechBorel.finrank_HG_le_of_swapped' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finrank_HG_le_of_swapped

#check TopComb.CechBorel.isSphereProduct_fixedPoints_of_finrank_invariants
/--
info: 'TopComb.CechBorel.isSphereProduct_fixedPoints_of_finrank_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.isSphereProduct_fixedPoints_of_finrank_invariants

#check TopComb.CechBorel.iInf_eqLocus_eq_ker
/--
info: 'TopComb.CechBorel.iInf_eqLocus_eq_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.iInf_eqLocus_eq_ker

#check TopComb.Cech.IsIntCohomologyWedge
/--
info: 'TopComb.Cech.IsIntCohomologyWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyWedge

#check TopComb.Cech.IsIntCohomologyWedge.of_groups
/--
info: 'TopComb.Cech.IsIntCohomologyWedge.of_groups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyWedge.of_groups

#check TopComb.Cech.IsIntCohomologyWedge.of_degrees
/--
info: 'TopComb.Cech.IsIntCohomologyWedge.of_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyWedge.of_degrees

#check TopComb.Cech.IsIntCohomologyWedge.rankENat_mod
/--
info: 'TopComb.Cech.IsIntCohomologyWedge.rankENat_mod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyWedge.rankENat_mod

#check TopComb.CechBorel.diskAction
/--
info: 'TopComb.CechBorel.diskAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.diskAction

#check TopComb.CechBorel.exists_circle_wedge_four_six
/--
info: 'TopComb.CechBorel.exists_circle_wedge_four_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_circle_wedge_four_six

#check TopComb.CechBorel.exists_involution_wedge_three_five
/--
info: 'TopComb.CechBorel.exists_involution_wedge_three_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.exists_involution_wedge_three_five

#check TopComb.PointedWedge
/--
info: 'TopComb.PointedWedge' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedWedge

#check TopComb.sq_pointedWedge_eq_zero
/--
info: 'TopComb.sq_pointedWedge_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sq_pointedWedge_eq_zero

#check TopComb.CechBorel.sphereBase
/--
info: 'TopComb.CechBorel.sphereBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphereBase

#check TopComb.CechBorel.SphereWedge
/--
info: 'TopComb.CechBorel.SphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.SphereWedge

#check TopComb.CechBorel.not_homotopyEquiv_wedge_three_five
/--
info: 'TopComb.CechBorel.not_homotopyEquiv_wedge_three_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.not_homotopyEquiv_wedge_three_five
