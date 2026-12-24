module

import TopComb.Cohomology.CirclePairRestriction.IsotropyFamilies
import TopComb.Cohomology.CirclePairRestriction.SemidirectPairGrading

/-! # Axiom audit of restriction theorems in the Borel cohomology of pairs

Prints the definitions and results of `Cohomology/CirclePairRestriction/` (restriction to the points
with singular isotropy groups for circle pairs, the family of isotropy groups with invertible order,
and the specialization of the Borel cohomology of pairs for semidirect products, after T. tom Dieck,
*Transformation Groups*, Section III.4) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/CirclePairRestriction.lean`.
-/

#check @TopComb.RelativeDouble.map_fromTotal
/--
info: 'TopComb.RelativeDouble.map_fromTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.map_fromTotal

#check @TopComb.RelativeDouble.fromTotal_retraction
/--
info: 'TopComb.RelativeDouble.fromTotal_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromTotal_retraction

#check @TopComb.RelativeDouble.fromTotal_apply_eq_zero
/--
info: 'TopComb.RelativeDouble.fromTotal_apply_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeDouble.fromTotal_apply_eq_zero

#check @TopComb.CyclicPairs.fixedSpecialization_borelPull
/--
info: 'TopComb.CyclicPairs.fixedSpecialization_borelPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedSpecialization_borelPull

#check @TopComb.CyclicPairs.pairEvaluation_fromTotal
/--
info: 'TopComb.CyclicPairs.pairEvaluation_fromTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairEvaluation_fromTotal

#check @TopComb.CyclicPairs.fixedDouble
/--
info: 'TopComb.CyclicPairs.fixedDouble' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedDouble

#check @TopComb.CyclicPairs.fixedDoubleHomeomorph
/--
info: 'TopComb.CyclicPairs.fixedDoubleHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedDoubleHomeomorph

#check @TopComb.CyclicPairs.fixedDoublePull
/--
info: 'TopComb.CyclicPairs.fixedDoublePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedDoublePull

#check @TopComb.CyclicPairs.bijective_fixedDoublePull
/--
info: 'TopComb.CyclicPairs.bijective_fixedDoublePull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.bijective_fixedDoublePull

#check @TopComb.CyclicPairs.pairSpecialization_fromTotal
/--
info: 'TopComb.CyclicPairs.pairSpecialization_fromTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.pairSpecialization_fromTotal

#check @TopComb.CyclicPairs.etaRelations
/--
info: 'TopComb.CyclicPairs.etaRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.etaRelations

#check @TopComb.CyclicPairs.balancing_le_etaRelations
/--
info: 'TopComb.CyclicPairs.balancing_le_etaRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.balancing_le_etaRelations

#check @TopComb.CyclicPairs.fixedDoublePull_toTotal
/--
info: 'TopComb.CyclicPairs.fixedDoublePull_toTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedDoublePull_toTotal

#check @TopComb.CyclicPairs.fixedDoublePull_fold
/--
info: 'TopComb.CyclicPairs.fixedDoublePull_fold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.fixedDoublePull_fold

#check @TopComb.CyclicPairs.double_decomposition
/--
info: 'TopComb.CyclicPairs.double_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.double_decomposition

#check @TopComb.CyclicPairs.surjective_fixedSpecialization_double
/--
info: 'TopComb.CyclicPairs.surjective_fixedSpecialization_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.surjective_fixedSpecialization_double

#check @TopComb.CyclicPairs.mem_etaRelations_double
/--
info: 'TopComb.CyclicPairs.mem_etaRelations_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPairs.mem_etaRelations_double

#check @TopComb.CirclePairRestriction.eq_one_of_forall_norm_lt
/--
info: 'TopComb.CirclePairRestriction.eq_one_of_forall_norm_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.eq_one_of_forall_norm_lt

#check @TopComb.CirclePairRestriction.infinite_circle
/--
info: 'TopComb.CirclePairRestriction.infinite_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.infinite_circle

#check @TopComb.CirclePairRestriction.mem_iff_pow_card
/--
info: 'TopComb.CirclePairRestriction.mem_iff_pow_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.mem_iff_pow_card

#check @TopComb.CirclePairRestriction.eventually_stabilizer_le
/--
info: 'TopComb.CirclePairRestriction.eventually_stabilizer_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.eventually_stabilizer_le

#check @TopComb.CirclePairRestriction.IsInvertibleOn
/--
info: 'TopComb.CirclePairRestriction.IsInvertibleOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.IsInvertibleOn

#check @TopComb.CirclePairRestriction.isInvertibleOn_iff_of_infinite
/--
info: 'TopComb.CirclePairRestriction.isInvertibleOn_iff_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isInvertibleOn_iff_of_infinite

#check @TopComb.CirclePairRestriction.IsFiniteInvertibleType
/--
info: 'TopComb.CirclePairRestriction.IsFiniteInvertibleType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.IsFiniteInvertibleType

#check @TopComb.CirclePairRestriction.singularIsotropy
/--
info: 'TopComb.CirclePairRestriction.singularIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.singularIsotropy

#check @TopComb.CirclePairRestriction.IsInvertibleOn.mono
/--
info: 'TopComb.CirclePairRestriction.IsInvertibleOn.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.IsInvertibleOn.mono

#check @TopComb.CirclePairRestriction.isClosed_singularIsotropy
/--
info: 'TopComb.CirclePairRestriction.isClosed_singularIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isClosed_singularIsotropy

#check @TopComb.CirclePairRestriction.cohomologyMap_borelInclusion_baseChern
/--
info: 'TopComb.CirclePairRestriction.cohomologyMap_borelInclusion_baseChern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.cohomologyMap_borelInclusion_baseChern

#check @TopComb.CirclePairRestriction.orbitCharacter
/--
info: 'TopComb.CirclePairRestriction.orbitCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.orbitCharacter

#check @TopComb.CirclePairRestriction.orbitCharacter_smul
/--
info: 'TopComb.CirclePairRestriction.orbitCharacter_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.orbitCharacter_smul

#check @TopComb.CirclePairRestriction.nsmul_baseChern_eq_zero_of_orbit
/--
info: 'TopComb.CirclePairRestriction.nsmul_baseChern_eq_zero_of_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.nsmul_baseChern_eq_zero_of_orbit

#check @TopComb.CirclePairRestriction.exists_classPower_eq_zero
/--
info: 'TopComb.CirclePairRestriction.exists_classPower_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.exists_classPower_eq_zero

#check @TopComb.CirclePairRestriction.circle_restriction
/--
info: 'TopComb.CirclePairRestriction.circle_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.circle_restriction

#check @TopComb.CirclePairRestriction.circle_restriction_of_vanishing
/--
info: 'TopComb.CirclePairRestriction.circle_restriction_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.circle_restriction_of_vanishing

#check @TopComb.CirclePairRestriction.isInvertibleOn_iff_of_prime
/--
info: 'TopComb.CirclePairRestriction.isInvertibleOn_iff_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isInvertibleOn_iff_of_prime

#check @TopComb.CirclePairRestriction.isInvertibleOn_iff_of_rational
/--
info: 'TopComb.CirclePairRestriction.isInvertibleOn_iff_of_rational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isInvertibleOn_iff_of_rational

#check @TopComb.CirclePairRestriction.isClosed_stabilizer_circle
/--
info: 'TopComb.CirclePairRestriction.isClosed_stabilizer_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isClosed_stabilizer_circle

#check @TopComb.CirclePairRestriction.mem_of_dvd_card
/--
info: 'TopComb.CirclePairRestriction.mem_of_dvd_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.mem_of_dvd_card

#check @TopComb.CirclePairRestriction.circle_restriction_prime
/--
info: 'TopComb.CirclePairRestriction.circle_restriction_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.circle_restriction_prime

#check @TopComb.CirclePairRestriction.injective_mulT_of_trivial
/--
info: 'TopComb.CirclePairRestriction.injective_mulT_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.injective_mulT_of_trivial

#check @TopComb.CirclePairRestriction.coe_singularIsotropy_of_rational
/--
info: 'TopComb.CirclePairRestriction.coe_singularIsotropy_of_rational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.coe_singularIsotropy_of_rational

#check @TopComb.CirclePairRestriction.circle_restriction_rational
/--
info: 'TopComb.CirclePairRestriction.circle_restriction_rational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.circle_restriction_rational

#check @TopComb.PeriodicExtensions.isInvertibleOn_iff_classifyingSpace
/--
info: 'TopComb.PeriodicExtensions.isInvertibleOn_iff_classifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isInvertibleOn_iff_classifyingSpace

#check @TopComb.CirclePairRestriction.isInvertibleOn_iff_classifyingSpace
/--
info: 'TopComb.CirclePairRestriction.isInvertibleOn_iff_classifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isInvertibleOn_iff_classifyingSpace

#check @TopComb.CirclePairRestriction.subsingleton_base_iff
/--
info: 'TopComb.CirclePairRestriction.subsingleton_base_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.subsingleton_base_iff

#check @TopComb.CirclePairRestriction.isInvertibleOn_top_iff_base
/--
info: 'TopComb.CirclePairRestriction.isInvertibleOn_top_iff_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.isInvertibleOn_top_iff_base

#check @TopComb.PeriodicExtensions.mem_gradedPart_iff_exists_of_surjective
/--
info: 'TopComb.PeriodicExtensions.mem_gradedPart_iff_exists_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.mem_gradedPart_iff_exists_of_surjective

#check @TopComb.PeriodicExtensions.mapsTo_fixedTranslate
/--
info: 'TopComb.PeriodicExtensions.mapsTo_fixedTranslate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.mapsTo_fixedTranslate

#check @TopComb.PeriodicExtensions.pairTranslate
/--
info: 'TopComb.PeriodicExtensions.pairTranslate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.pairTranslate

#check @TopComb.PeriodicExtensions.IsPairGraded
/--
info: 'TopComb.PeriodicExtensions.IsPairGraded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsPairGraded

#check @TopComb.PeriodicExtensions.isPairGraded_iff_double
/--
info: 'TopComb.PeriodicExtensions.isPairGraded_iff_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isPairGraded_iff_double

#check @TopComb.PeriodicExtensions.isPairGraded_iff_exists
/--
info: 'TopComb.PeriodicExtensions.isPairGraded_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isPairGraded_iff_exists

#check @TopComb.PeriodicExtensions.normalPart
/--
info: 'TopComb.PeriodicExtensions.normalPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.normalPart

#check @TopComb.PeriodicExtensions.normalPairMap
/--
info: 'TopComb.PeriodicExtensions.normalPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.normalPairMap

#check @TopComb.PeriodicExtensions.normalPairPull
/--
info: 'TopComb.PeriodicExtensions.normalPairPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.normalPairPull

#check @TopComb.PeriodicExtensions.normalPairMap_double
/--
info: 'TopComb.PeriodicExtensions.normalPairMap_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.normalPairMap_double

#check @TopComb.PeriodicExtensions.normalPairPull_fromTotal
/--
info: 'TopComb.PeriodicExtensions.normalPairPull_fromTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.normalPairPull_fromTotal

#check @TopComb.PeriodicExtensions.borelDoubleMap_normalPairPull
/--
info: 'TopComb.PeriodicExtensions.borelDoubleMap_normalPairPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.borelDoubleMap_normalPairPull

#check @TopComb.PeriodicExtensions.NormalFixedTotal
/--
info: 'TopComb.PeriodicExtensions.NormalFixedTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.NormalFixedTotal

#check @TopComb.PeriodicExtensions.semidirectPairSpecialization
/--
info: 'TopComb.PeriodicExtensions.semidirectPairSpecialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairSpecialization

#check @TopComb.PeriodicExtensions.semidirectPairSpecialization_product
/--
info: 'TopComb.PeriodicExtensions.semidirectPairSpecialization_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairSpecialization_product

#check @TopComb.PeriodicExtensions.semidirectPairSpecialization_parity
/--
info: 'TopComb.PeriodicExtensions.semidirectPairSpecialization_parity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairSpecialization_parity

#check @TopComb.PeriodicExtensions.semidirectAction
/--
info: 'TopComb.PeriodicExtensions.semidirectAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectAction

#check @TopComb.PeriodicExtensions.semidirectPairRelations
/--
info: 'TopComb.PeriodicExtensions.semidirectPairRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairRelations

#check @TopComb.PeriodicExtensions.semidirectPairSpecialization_action
/--
info: 'TopComb.PeriodicExtensions.semidirectPairSpecialization_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairSpecialization_action

#check @TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_of_mem
/--
info: 'TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_of_mem

#check @TopComb.PeriodicExtensions.surjective_normal_double
/--
info: 'TopComb.PeriodicExtensions.surjective_normal_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.surjective_normal_double

#check @TopComb.PeriodicExtensions.ker_normal_double
/--
info: 'TopComb.PeriodicExtensions.ker_normal_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.ker_normal_double

#check @TopComb.PeriodicExtensions.surjective_semidirectSpecialization_double
/--
info: 'TopComb.PeriodicExtensions.surjective_semidirectSpecialization_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.surjective_semidirectSpecialization_double

#check @TopComb.PeriodicExtensions.surjective_semidirectPairSpecialization
/--
info: 'TopComb.PeriodicExtensions.surjective_semidirectPairSpecialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.surjective_semidirectPairSpecialization

#check @TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_iff
/--
info: 'TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairSpecialization_eq_zero_iff

#check @TopComb.PeriodicExtensions.semidirectPairEquiv
/--
info: 'TopComb.PeriodicExtensions.semidirectPairEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairEquiv

#check @TopComb.PeriodicExtensions.semidirectPairEquiv_mk
/--
info: 'TopComb.PeriodicExtensions.semidirectPairEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectPairEquiv_mk
