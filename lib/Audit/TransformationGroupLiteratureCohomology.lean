module

import TopComb.Cech.FixedSphereParity
import TopComb.Cech.FreeInvolutionSpheres
import TopComb.Cech.FreeSphereSubgroups
import TopComb.Cech.NewmanDiameter
import TopComb.Cech.PeriodicCover
import TopComb.Cech.PeriodicHomeomorphism
import TopComb.Cech.PrimeSphere
import TopComb.Cech.RelativePeriodicCover
import TopComb.Cech.Transfer
import TopComb.Cech.TransferInvariants
import TopComb.CechBorel.ProjectiveFixedComponents

/-! # Transformation group literature · Cohomology -/

#check @TopComb.Cech.SignedSphere
/--
info: 'TopComb.Cech.SignedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SignedSphere

#check @TopComb.Cech.exists_signed_fixed_sphere
/--
info: 'TopComb.Cech.exists_signed_fixed_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_signed_fixed_sphere

#check @TopComb.Cech.fixedPoints_zpowers_homeomorph
/--
info: 'TopComb.Cech.fixedPoints_zpowers_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fixedPoints_zpowers_homeomorph

#check @TopComb.Cech.prime_homeomorph_sphere
/--
info: 'TopComb.Cech.prime_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prime_homeomorph_sphere

#check @TopComb.Cech.standardSphere_mod_cohomology
/--
info: 'TopComb.Cech.standardSphere_mod_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.standardSphere_mod_cohomology

#check @TopComb.Cech.unique_involution_of_free_sphere
/--
info: 'TopComb.Cech.unique_involution_of_free_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.unique_involution_of_free_sphere

#check @TopComb.Cech.cyclic_two_mul_prime_of_free_sphere
/--
info: 'TopComb.Cech.cyclic_two_mul_prime_of_free_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cyclic_two_mul_prime_of_free_sphere

#check @TopComb.Cech.periodic_finite_cover
/--
info: 'TopComb.Cech.periodic_finite_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_finite_cover

#check @TopComb.Cech.periodic_finite_cover_manifold
/--
info: 'TopComb.Cech.periodic_finite_cover_manifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_finite_cover_manifold

#check @TopComb.Cech.IsASSphere
/--
info: 'TopComb.Cech.IsASSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsASSphere

#check @TopComb.Cech.isASSphere_iff
/--
info: 'TopComb.Cech.isASSphere_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isASSphere_iff

#check @TopComb.Cech.prime_homeomorph_alexanderSpanier
/--
info: 'TopComb.Cech.prime_homeomorph_alexanderSpanier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prime_homeomorph_alexanderSpanier

#check @TopComb.Cech.prime_periodic_orbit_escapes
/--
info: 'TopComb.Cech.prime_periodic_orbit_escapes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.prime_periodic_orbit_escapes

#check @TopComb.Cech.invariantPullback
/--
info: 'TopComb.Cech.invariantPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invariantPullback

#check @TopComb.Cech.invariantTransfer
/--
info: 'TopComb.Cech.invariantTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invariantTransfer

#check @TopComb.Cech.card_smul_ker_invariantPullback
/--
info: 'TopComb.Cech.card_smul_ker_invariantPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_smul_ker_invariantPullback

#check @TopComb.Cech.card_smul_coker_invariantPullback
/--
info: 'TopComb.Cech.card_smul_coker_invariantPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.card_smul_coker_invariantPullback

#check @TopComb.Cech.invariantPullbackEquiv
/--
info: 'TopComb.Cech.invariantPullbackEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invariantPullbackEquiv

#check @TopComb.Cech.invariantPullbackEquiv_symm_apply
/--
info: 'TopComb.Cech.invariantPullbackEquiv_symm_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.invariantPullbackEquiv_symm_apply

#check @TopComb.CechBorel.real_projective_fixed
/--
info: 'TopComb.CechBorel.real_projective_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.real_projective_fixed

#check @TopComb.CechBorel.complex_projective_fixed
/--
info: 'TopComb.CechBorel.complex_projective_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.complex_projective_fixed

/-! ## Results reused from the library -/

#check @TopComb.Cech.mul_comm_of_free_sphere
/--
info: 'TopComb.Cech.mul_comm_of_free_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mul_comm_of_free_sphere

#check @TopComb.Cech.periodic_fixed_isNowhereDense
/--
info: 'TopComb.Cech.periodic_fixed_isNowhereDense' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_fixed_isNowhereDense

#check @TopComb.Cech.periodic_orbit_diameter
/--
info: 'TopComb.Cech.periodic_orbit_diameter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_orbit_diameter

#check @TopComb.Cech.periodic_orbit_diameter_unbounded
/--
info: 'TopComb.Cech.periodic_orbit_diameter_unbounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.periodic_orbit_diameter_unbounded

#check @TopComb.Cech.false_of_forall_orbit_subset
/--
info: 'TopComb.Cech.false_of_forall_orbit_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_orbit_subset

#check @TopComb.Cech.false_of_forall_orbit_subset_int
/--
info: 'TopComb.Cech.false_of_forall_orbit_subset_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.false_of_forall_orbit_subset_int

#check @TopComb.Cech.quotientProjCohomologyMap_comp_transferCohomology
/--
info: 'TopComb.Cech.quotientProjCohomologyMap_comp_transferCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.quotientProjCohomologyMap_comp_transferCohomology

#check @TopComb.Cech.transferCohomology_comp_quotientProjCohomologyMap
/--
info: 'TopComb.Cech.transferCohomology_comp_quotientProjCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.transferCohomology_comp_quotientProjCohomologyMap
