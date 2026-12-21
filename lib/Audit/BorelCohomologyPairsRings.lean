module

import TopComb.Cohomology.BorelPairs
import TopComb.Cohomology.BorelTrivialAction
import TopComb.Cohomology.CyclicCohomologyRing
import TopComb.Cohomology.QuaternionSphere
import TopComb.Cohomology.RotationCircle
import TopComb.Cohomology.LocalizationColimit

/-!
# Axiom audit for Borel cohomology of pairs, `H*(Bℤ/p; 𝔽_p)`, `Q(4k) ⊂ S³` and localization

`Cohomology/BorelPairs.lean`, `Cohomology/BorelTrivialAction.lean`,
`Cohomology/CyclicCohomologyRing.lean`, `Cohomology/QuaternionSphere.lean`,
`Cohomology/RotationCircle.lean` and `Cohomology/LocalizationColimit.lean` (tom Dieck,
*Transformation Groups*, III.(1.4), III.1 p. 180, III.(2.5), III.(2.6), III.(3.1)(iii),
III.(4.5), III.(4.19)). Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check TopComb.isOpenQuotientMap_borelMk
/--
info: 'TopComb.isOpenQuotientMap_borelMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_borelMk

#check TopComb.isEmbedding_borelMap_subMulActionIncl
/--
info: 'TopComb.isEmbedding_borelMap_subMulActionIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_borelMap_subMulActionIncl

#check TopComb.borelPair
/--
info: 'TopComb.borelPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPair

#check TopComb.borelConnecting_comp_borelRelToAbs
/--
info: 'TopComb.borelConnecting_comp_borelRelToAbs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelConnecting_comp_borelRelToAbs

#check TopComb.borelPair_exact_space
/--
info: 'TopComb.borelPair_exact_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPair_exact_space

#check TopComb.borelPair_exact_subspace
/--
info: 'TopComb.borelPair_exact_subspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPair_exact_subspace

#check TopComb.borelPair_exact_relative
/--
info: 'TopComb.borelPair_exact_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelPair_exact_relative

#check TopComb.borelTrivialKunneth
/--
info: 'TopComb.borelTrivialKunneth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.borelTrivialKunneth

#check TopComb.bijective_borelTrivialKunneth
/--
info: 'TopComb.bijective_borelTrivialKunneth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_borelTrivialKunneth

#check TopComb.finrank_borelCohomology_trivial_zmod
/--
info: 'TopComb.finrank_borelCohomology_trivial_zmod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_borelCohomology_trivial_zmod

#check TopComb.CyclicCohomologyRing.one_cup
/--
info: 'TopComb.CyclicCohomologyRing.one_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.one_cup

#check TopComb.CyclicCohomologyRing.cup_one
/--
info: 'TopComb.CyclicCohomologyRing.cup_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.cup_one

#check TopComb.CyclicCohomologyRing.cup_comm
/--
info: 'TopComb.CyclicCohomologyRing.cup_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.cup_comm

#check TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_two
/--
info: 'TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_two

#check TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_one
/--
info: 'TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.bijective_cup_of_ne_zero_one

#check TopComb.CyclicCohomologyRing.exists_smul_tPow
/--
info: 'TopComb.CyclicCohomologyRing.exists_smul_tPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.exists_smul_tPow

#check TopComb.CyclicCohomologyRing.exists_smul_tPow_cup
/--
info: 'TopComb.CyclicCohomologyRing.exists_smul_tPow_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.exists_smul_tPow_cup

#check TopComb.CyclicCohomologyRing.cup_self_eq_zero_of_odd
/--
info: 'TopComb.CyclicCohomologyRing.cup_self_eq_zero_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.cup_self_eq_zero_of_odd

#check TopComb.CyclicCohomologyRing.exists_smul_sPow
/--
info: 'TopComb.CyclicCohomologyRing.exists_smul_sPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicCohomologyRing.exists_smul_sPow

#check TopComb.QuaternionSphere.toQuaternion
/--
info: 'TopComb.QuaternionSphere.toQuaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionSphere.toQuaternion

#check TopComb.QuaternionSphere.toQuaternion_a_one
/--
info: 'TopComb.QuaternionSphere.toQuaternion_a_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionSphere.toQuaternion_a_one

#check TopComb.QuaternionSphere.toQuaternion_injective
/--
info: 'TopComb.QuaternionSphere.toQuaternion_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionSphere.toQuaternion_injective

#check TopComb.QuaternionSphere.toUnitary_injective
/--
info: 'TopComb.QuaternionSphere.toUnitary_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionSphere.toUnitary_injective

#check TopComb.QuaternionSphere.toUnitary_mul_eq_self
/--
info: 'TopComb.QuaternionSphere.toUnitary_mul_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.QuaternionSphere.toUnitary_mul_eq_self

#check TopComb.RotationCircle.eq_one_of_smul_eq
/--
info: 'TopComb.RotationCircle.eq_one_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCircle.eq_one_of_smul_eq

#check TopComb.RotationCircle.isQuotientCoveringMap_prod
/--
info: 'TopComb.RotationCircle.isQuotientCoveringMap_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCircle.isQuotientCoveringMap_prod

#check TopComb.RotationCircle.bijective_borelCohomology_prod
/--
info: 'TopComb.RotationCircle.bijective_borelCohomology_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RotationCircle.bijective_borelCohomology_prod

#check TopComb.localizedMap_mk
/--
info: 'TopComb.localizedMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedMap_mk

#check TopComb.localizedModuleDirectLimitMap_of_mk
/--
info: 'TopComb.localizedModuleDirectLimitMap_of_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.localizedModuleDirectLimitMap_of_mk

#check TopComb.bijective_localizedModuleDirectLimitMap
/--
info: 'TopComb.bijective_localizedModuleDirectLimitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_localizedModuleDirectLimitMap
