module

import TopComb.CechBorel.FixedPointModules.BorelDoubleCover
import TopComb.CechBorel.FixedPointModules.CentralCover
import TopComb.CechBorel.FixedPointModules.CentralEvaluation
import TopComb.CechBorel.FixedPointModules.EvaluationDegrees
import TopComb.CechBorel.FixedPointModules.FibreLift
import TopComb.CechBorel.FixedPointModules.FixedSubpair
import TopComb.CechBorel.FixedPointModules.HighDegreeQuotient
import TopComb.CechBorel.FixedPointModules.HighDegrees
import TopComb.CechBorel.FixedPointModules.InducedPairs
import TopComb.CechBorel.FixedPointModules.InvariantClasses
import TopComb.CechBorel.FixedPointModules.InvariantSpecialization
import TopComb.CechBorel.FixedPointModules.OrderTwoEvaluation
import TopComb.CechBorel.FixedPointModules.PairDoubleCover
import TopComb.CechBorel.FixedPointModules.PairLocalization
import TopComb.CechBorel.FixedPointModules.PeriodicQuotient
import TopComb.CechBorel.FixedPointModules.PointRestriction
import TopComb.CechBorel.FixedPointModules.QuaternionCentre
import TopComb.CechBorel.FixedPointModules.QuaternionHighDegrees
import TopComb.CechBorel.FixedPointModules.QuaternionInvariants
import TopComb.CechBorel.FixedPointModules.RegularCover
import TopComb.CechBorel.FixedPointModules.ScalarQuotient
import TopComb.CechBorel.FixedPointModules.SignCover
import TopComb.CechBorel.FixedPointModules.SignTransfer
import TopComb.CechBorel.FixedPointModules.TorusExample
import TopComb.CechBorel.FixedPointModules.TraceOne
import TopComb.CechBorel.FixedPointModules.TransferPeriodicity

/-! The extension of scalars `H_G^*(X, A) ⊗_{H^*(BG)} K_η` of the Borel cohomology of a pair, the
restriction to the fixed points of a central subgroup of prime order and the evaluation in the
cohomology of the fixed point set, regular covers of pairs and invariant classes, the transfer
sequence of a character of order two, and periodicity in high degrees and the extension of scalars
for generalized quaternion groups with coefficients in `𝔽₂`; tom Dieck, *Transformation Groups*,
III.(4.34), pp. 204–205. Each `#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.FixedPointModules.borelInvolution_mk
/--
info: 'TopComb.FixedPointModules.borelInvolution_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.borelInvolution_mk

#check @TopComb.FixedPointModules.isQuotientCoveringMap_borelMap
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_borelMap

#check @TopComb.FixedPointModules.isQuotientCoveringMap_signUniversal
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_signUniversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_signUniversal

#check @TopComb.FixedPointModules.pointInclusion_mk
/--
info: 'TopComb.FixedPointModules.pointInclusion_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pointInclusion_mk

#check @TopComb.FixedPointModules.exists_pointRestriction_ne_zero
/--
info: 'TopComb.FixedPointModules.exists_pointRestriction_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_pointRestriction_ne_zero

#check @TopComb.FixedPointModules.centralBaseMk_surjective
/--
info: 'TopComb.FixedPointModules.centralBaseMk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralBaseMk_surjective

#check @TopComb.FixedPointModules.centralBaseMk_eq_iff
/--
info: 'TopComb.FixedPointModules.centralBaseMk_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralBaseMk_eq_iff

#check @TopComb.FixedPointModules.isQuotientCoveringMap_centralBaseMk
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_centralBaseMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_centralBaseMk

#check @TopComb.FixedPointModules.isQuotientCoveringMap_product
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_product

#check @TopComb.FixedPointModules.translateBase_mk
/--
info: 'TopComb.FixedPointModules.translateBase_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.translateBase_mk

#check @TopComb.FixedPointModules.baseCompare_mk
/--
info: 'TopComb.FixedPointModules.baseCompare_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.baseCompare_mk

#check @TopComb.FixedPointModules.toBorel_mk
/--
info: 'TopComb.FixedPointModules.toBorel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.toBorel_mk

#check @TopComb.FixedPointModules.fromCyclic_mk
/--
info: 'TopComb.FixedPointModules.fromCyclic_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fromCyclic_mk

#check @TopComb.FixedPointModules.bijective_fromCyclic
/--
info: 'TopComb.FixedPointModules.bijective_fromCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_fromCyclic

#check @TopComb.FixedPointModules.bijective_pairMap_of_bijective
/--
info: 'TopComb.FixedPointModules.bijective_pairMap_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_pairMap_of_bijective

#check @TopComb.FixedPointModules.fromCyclicPair_comp_toBorelPair
/--
info: 'TopComb.FixedPointModules.fromCyclicPair_comp_toBorelPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fromCyclicPair_comp_toBorelPair

#check @TopComb.FixedPointModules.bijective_fromCyclicPair
/--
info: 'TopComb.FixedPointModules.bijective_fromCyclicPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_fromCyclicPair

#check @TopComb.FixedPointModules.coverProj_surjective
/--
info: 'TopComb.FixedPointModules.coverProj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverProj_surjective

#check @TopComb.FixedPointModules.translate_coverProj
/--
info: 'TopComb.FixedPointModules.translate_coverProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.translate_coverProj

#check @TopComb.FixedPointModules.exists_translate
/--
info: 'TopComb.FixedPointModules.exists_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_translate

#check @TopComb.FixedPointModules.mem_range_of_translate_eq
/--
info: 'TopComb.FixedPointModules.mem_range_of_translate_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mem_range_of_translate_eq

#check @TopComb.FixedPointModules.along_smul
/--
info: 'TopComb.FixedPointModules.along_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.along_smul

#check @TopComb.FixedPointModules.alongBorel_mk
/--
info: 'TopComb.FixedPointModules.alongBorel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.alongBorel_mk

#check @TopComb.FixedPointModules.alongRing_base
/--
info: 'TopComb.FixedPointModules.alongRing_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.alongRing_base

#check @TopComb.FixedPointModules.alongRing_natural
/--
info: 'TopComb.FixedPointModules.alongRing_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.alongRing_natural

#check @TopComb.FixedPointModules.cyclicEta_of
/--
info: 'TopComb.FixedPointModules.cyclicEta_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cyclicEta_of

#check @TopComb.FixedPointModules.centralEta_of
/--
info: 'TopComb.FixedPointModules.centralEta_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralEta_of

#check @TopComb.FixedPointModules.centralEvaluation_apply
/--
info: 'TopComb.FixedPointModules.centralEvaluation_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralEvaluation_apply

#check @TopComb.FixedPointModules.evaluation_baseMap
/--
info: 'TopComb.FixedPointModules.evaluation_baseMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluation_baseMap

#check @TopComb.FixedPointModules.centralEvaluation_base
/--
info: 'TopComb.FixedPointModules.centralEvaluation_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralEvaluation_base

#check @TopComb.FixedPointModules.centralEvaluation_natural
/--
info: 'TopComb.FixedPointModules.centralEvaluation_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralEvaluation_natural

#check @TopComb.FixedPointModules.alongPairMap_double
/--
info: 'TopComb.FixedPointModules.alongPairMap_double' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.alongPairMap_double

#check @TopComb.FixedPointModules.borelDoubleMap_alongPair
/--
info: 'TopComb.FixedPointModules.borelDoubleMap_alongPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.borelDoubleMap_alongPair

#check @TopComb.FixedPointModules.alongPair_smul
/--
info: 'TopComb.FixedPointModules.alongPair_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.alongPair_smul

#check @TopComb.FixedPointModules.alongPair_natural
/--
info: 'TopComb.FixedPointModules.alongPair_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.alongPair_natural

#check @TopComb.FixedPointModules.toTotal_centralPairEvaluation
/--
info: 'TopComb.FixedPointModules.toTotal_centralPairEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.toTotal_centralPairEvaluation

#check @TopComb.FixedPointModules.centralPairEvaluation_smul
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_smul

#check @TopComb.FixedPointModules.centralPairEvaluation_pairAction
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_pairAction

#check @TopComb.FixedPointModules.centralPairEvaluation_natural
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_natural

#check @TopComb.FixedPointModules.forget_centralPairEvaluation
/--
info: 'TopComb.FixedPointModules.forget_centralPairEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.forget_centralPairEvaluation

#check @TopComb.FixedPointModules.centralPairEvaluation_delta
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_delta

#check @TopComb.FixedPointModules.centralPairEvaluation_relative_product
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_relative_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_relative_product

#check @TopComb.FixedPointModules.specializedEvaluation_mk
/--
info: 'TopComb.FixedPointModules.specializedEvaluation_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedEvaluation_mk

#check @TopComb.FixedPointModules.evaluation_product_apply
/--
info: 'TopComb.FixedPointModules.evaluation_product_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluation_product_apply

#check @TopComb.FixedPointModules.trivial_ext_ring
/--
info: 'TopComb.FixedPointModules.trivial_ext_ring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.trivial_ext_ring

#check @TopComb.FixedPointModules.evaluation_apply_of_lt
/--
info: 'TopComb.FixedPointModules.evaluation_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluation_apply_of_lt

#check @TopComb.FixedPointModules.cohomologyMap_const
/--
info: 'TopComb.FixedPointModules.cohomologyMap_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyMap_const

#check @TopComb.FixedPointModules.evaluation_apply_self
/--
info: 'TopComb.FixedPointModules.evaluation_apply_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluation_apply_self

#check @TopComb.FixedPointModules.centralEvaluation_apply_of_lt
/--
info: 'TopComb.FixedPointModules.centralEvaluation_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralEvaluation_apply_of_lt

#check @TopComb.FixedPointModules.centralEvaluation_apply_self
/--
info: 'TopComb.FixedPointModules.centralEvaluation_apply_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralEvaluation_apply_self

#check @TopComb.FixedPointModules.centralPairEvaluation_apply_of_lt
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_apply_of_lt

#check @TopComb.FixedPointModules.centralPairEvaluation_apply_self
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_apply_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_apply_self

#check @TopComb.FixedPointModules.bijective_centralPairEvaluation_liftClasses
/--
info: 'TopComb.FixedPointModules.bijective_centralPairEvaluation_liftClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_centralPairEvaluation_liftClasses

#check @TopComb.FixedPointModules.bijective_liftSpecialized
/--
info: 'TopComb.FixedPointModules.bijective_liftSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_liftSpecialized

#check @TopComb.FixedPointModules.bijective_specializedEvaluation_of_lift
/--
info: 'TopComb.FixedPointModules.bijective_specializedEvaluation_of_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_specializedEvaluation_of_lift

#check @TopComb.FixedPointModules.bijective_specializedEvaluation
/--
info: 'TopComb.FixedPointModules.bijective_specializedEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_specializedEvaluation

#check @TopComb.FixedPointModules.trivialProjection_mk
/--
info: 'TopComb.FixedPointModules.trivialProjection_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.trivialProjection_mk

#check @TopComb.FixedPointModules.fibreRestriction_trivialLift
/--
info: 'TopComb.FixedPointModules.fibreRestriction_trivialLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fibreRestriction_trivialLift

#check @TopComb.FixedPointModules.centralPairEvaluation_trivialLift
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_trivialLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_trivialLift

#check @TopComb.FixedPointModules.bijective_specializedEvaluation_of_trivial
/--
info: 'TopComb.FixedPointModules.bijective_specializedEvaluation_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_specializedEvaluation_of_trivial

#check @TopComb.FixedPointModules.specializedEvaluation_part_of_trivial
/--
info: 'TopComb.FixedPointModules.specializedEvaluation_part_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedEvaluation_part_of_trivial

#check @TopComb.FixedPointModules.bijective_of_triangular
/--
info: 'TopComb.FixedPointModules.bijective_of_triangular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_of_triangular

#check @TopComb.FixedPointModules.pullbackCup_eq_cup
/--
info: 'TopComb.FixedPointModules.pullbackCup_eq_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pullbackCup_eq_cup

#check @TopComb.FixedPointModules.liftClasses_of
/--
info: 'TopComb.FixedPointModules.liftClasses_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.liftClasses_of

#check @TopComb.FixedPointModules.mk_mem_map_liftClasses
/--
info: 'TopComb.FixedPointModules.mk_mem_map_liftClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mk_mem_map_liftClasses

#check @TopComb.FixedPointModules.surjective_liftSpecialized
/--
info: 'TopComb.FixedPointModules.surjective_liftSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.surjective_liftSpecialized

#check @TopComb.FixedPointModules.map_liftSpecialized
/--
info: 'TopComb.FixedPointModules.map_liftSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.map_liftSpecialized

#check @TopComb.FixedPointModules.map_eq_of_isInternal
/--
info: 'TopComb.FixedPointModules.map_eq_of_isInternal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.map_eq_of_isInternal

#check @TopComb.FixedPointModules.PairSpecialized.map_part_eq
/--
info: 'TopComb.FixedPointModules.PairSpecialized.map_part_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairSpecialized.map_part_eq

#check @TopComb.FixedPointModules.smul_subspace
/--
info: 'TopComb.FixedPointModules.smul_subspace' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.smul_subspace

#check @TopComb.FixedPointModules.fixedPairEvaluation_pairAction
/--
info: 'TopComb.FixedPointModules.fixedPairEvaluation_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fixedPairEvaluation_pairAction

#check @TopComb.FixedPointModules.restrictPair_smul
/--
info: 'TopComb.FixedPointModules.restrictPair_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.restrictPair_smul

#check @TopComb.FixedPointModules.fixedPairEvaluation_smul
/--
info: 'TopComb.FixedPointModules.fixedPairEvaluation_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fixedPairEvaluation_smul

#check @TopComb.FixedPointModules.forget_fixedPairEvaluation
/--
info: 'TopComb.FixedPointModules.forget_fixedPairEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.forget_fixedPairEvaluation

#check @TopComb.FixedPointModules.fixedPairEvaluation_relative_product
/--
info: 'TopComb.FixedPointModules.fixedPairEvaluation_relative_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fixedPairEvaluation_relative_product

#check @TopComb.FixedPointModules.fixedPairEvaluation_delta
/--
info: 'TopComb.FixedPointModules.fixedPairEvaluation_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fixedPairEvaluation_delta

#check @TopComb.FixedPointModules.fixedPairEvaluation_natural
/--
info: 'TopComb.FixedPointModules.fixedPairEvaluation_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fixedPairEvaluation_natural

#check @TopComb.FixedPointModules.specializedFixed_mk
/--
info: 'TopComb.FixedPointModules.specializedFixed_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedFixed_mk

#check @TopComb.FixedPointModules.bijective_specializedFixed
/--
info: 'TopComb.FixedPointModules.bijective_specializedFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_specializedFixed

#check @TopComb.FixedPointModules.exists_gradedEquiv_of_surjective
/--
info: 'TopComb.FixedPointModules.exists_gradedEquiv_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_gradedEquiv_of_surjective

#check @TopComb.FixedPointModules.bijective_specializedFixed_of_trivial
/--
info: 'TopComb.FixedPointModules.bijective_specializedFixed_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_specializedFixed_of_trivial

#check @TopComb.FixedPointModules.specializedFixed_part_of_trivial
/--
info: 'TopComb.FixedPointModules.specializedFixed_part_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedFixed_part_of_trivial

#check @TopComb.FixedPointModules.fourCup_baseCup
/--
info: 'TopComb.FixedPointModules.fourCup_baseCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fourCup_baseCup

#check @TopComb.FixedPointModules.fourCup_baseCup_mul
/--
info: 'TopComb.FixedPointModules.fourCup_baseCup_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fourCup_baseCup_mul

#check @TopComb.FixedPointModules.fourCup_mem_offProducts
/--
info: 'TopComb.FixedPointModules.fourCup_mem_offProducts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fourCup_mem_offProducts

#check @TopComb.FixedPointModules.offProducts_le_map
/--
info: 'TopComb.FixedPointModules.offProducts_le_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.offProducts_le_map

#check @TopComb.FixedPointModules.mem_offProducts_of_fourCup
/--
info: 'TopComb.FixedPointModules.mem_offProducts_of_fourCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mem_offProducts_of_fourCup

#check @TopComb.FixedPointModules.scalarRelations_eq_periodicRelations
/--
info: 'TopComb.FixedPointModules.scalarRelations_eq_periodicRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.scalarRelations_eq_periodicRelations

#check @TopComb.FixedPointModules.bijective_cup_of_eq_one
/--
info: 'TopComb.FixedPointModules.bijective_cup_of_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_cup_of_eq_one

#check @TopComb.FixedPointModules.resCenter_ne_zero_of_eq_one
/--
info: 'TopComb.FixedPointModules.resCenter_ne_zero_of_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.resCenter_ne_zero_of_eq_one

#check @TopComb.FixedPointModules.bijective_baseCup_central
/--
info: 'TopComb.FixedPointModules.bijective_baseCup_central' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_baseCup_central

#check @TopComb.FixedPointModules.exists_highDegreeEquiv
/--
info: 'TopComb.FixedPointModules.exists_highDegreeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_highDegreeEquiv

#check @TopComb.FixedPointModules.InducedSpace.bijective_baseCup
/--
info: 'TopComb.FixedPointModules.InducedSpace.bijective_baseCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.InducedSpace.bijective_baseCup

#check @TopComb.FixedPointModules.bijective_baseCup_orderTwo
/--
info: 'TopComb.FixedPointModules.bijective_baseCup_orderTwo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_baseCup_orderTwo

#check @TopComb.FixedPointModules.highPeriodic_of_bijective
/--
info: 'TopComb.FixedPointModules.highPeriodic_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.highPeriodic_of_bijective

#check @TopComb.FixedPointModules.isKilled_of_pow
/--
info: 'TopComb.FixedPointModules.isKilled_of_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isKilled_of_pow

#check @TopComb.FixedPointModules.HighPeriodic.of_ker
/--
info: 'TopComb.FixedPointModules.HighPeriodic.of_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.HighPeriodic.of_ker

#check @TopComb.FixedPointModules.bijective_rel_of_bijective_map
/--
info: 'TopComb.FixedPointModules.bijective_rel_of_bijective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_rel_of_bijective_map

#check @TopComb.FixedPointModules.InducedSpace.isQuotientCoveringMap_totalProj
/--
info: 'TopComb.FixedPointModules.InducedSpace.isQuotientCoveringMap_totalProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.InducedSpace.isQuotientCoveringMap_totalProj

#check @TopComb.FixedPointModules.InducedSpace.borel_mk
/--
info: 'TopComb.FixedPointModules.InducedSpace.borel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.InducedSpace.borel_mk

#check @TopComb.FixedPointModules.InducedSpace.bijective_borel
/--
info: 'TopComb.FixedPointModules.InducedSpace.bijective_borel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.InducedSpace.bijective_borel

#check @TopComb.FixedPointModules.InducedSpace.bijective_rel
/--
info: 'TopComb.FixedPointModules.InducedSpace.bijective_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.InducedSpace.bijective_rel

#check @TopComb.FixedPointModules.InducedSpace.rel_baseCup
/--
info: 'TopComb.FixedPointModules.InducedSpace.rel_baseCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.InducedSpace.rel_baseCup

#check @TopComb.FixedPointModules.pairCohomology_map_apply
/--
info: 'TopComb.FixedPointModules.pairCohomology_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairCohomology_map_apply

#check @TopComb.FixedPointModules.mem_plainInvariants_iff
/--
info: 'TopComb.FixedPointModules.mem_plainInvariants_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mem_plainInvariants_iff

#check @TopComb.FixedPointModules.cohomologyRingMap_square
/--
info: 'TopComb.FixedPointModules.cohomologyRingMap_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyRingMap_square

#check @TopComb.FixedPointModules.coverEvaluation_toBorelPair
/--
info: 'TopComb.FixedPointModules.coverEvaluation_toBorelPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_toBorelPair

#check @TopComb.FixedPointModules.coverEvaluation_coverFibre
/--
info: 'TopComb.FixedPointModules.coverEvaluation_coverFibre' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_coverFibre

#check @TopComb.FixedPointModules.translate_coverAction
/--
info: 'TopComb.FixedPointModules.translate_coverAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.translate_coverAction

#check @TopComb.FixedPointModules.fromCyclicPair_coverAction
/--
info: 'TopComb.FixedPointModules.fromCyclicPair_coverAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.fromCyclicPair_coverAction

#check @TopComb.FixedPointModules.coverEvaluation_coverAction
/--
info: 'TopComb.FixedPointModules.coverEvaluation_coverAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_coverAction

#check @TopComb.FixedPointModules.bijective_baseCompare
/--
info: 'TopComb.FixedPointModules.bijective_baseCompare' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_baseCompare

#check @TopComb.FixedPointModules.baseEta_translate
/--
info: 'TopComb.FixedPointModules.baseEta_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.baseEta_translate

#check @TopComb.FixedPointModules.coverEvaluation_translate_eq_zero
/--
info: 'TopComb.FixedPointModules.coverEvaluation_translate_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_translate_eq_zero

#check @TopComb.FixedPointModules.coverEvaluation_translate
/--
info: 'TopComb.FixedPointModules.coverEvaluation_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_translate

#check @TopComb.FixedPointModules.centralPairEvaluation_mem_invariants
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_mem_invariants

#check @TopComb.FixedPointModules.hasTraceOne_productRep
/--
info: 'TopComb.FixedPointModules.hasTraceOne_productRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.hasTraceOne_productRep

#check @TopComb.FixedPointModules.bijective_rel_fromCyclicPair
/--
info: 'TopComb.FixedPointModules.bijective_rel_fromCyclicPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_rel_fromCyclicPair

#check @TopComb.FixedPointModules.coverEvaluation_injective_degree
/--
info: 'TopComb.FixedPointModules.coverEvaluation_injective_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_injective_degree

#check @TopComb.FixedPointModules.exists_coverEvaluation_eq
/--
info: 'TopComb.FixedPointModules.exists_coverEvaluation_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_coverEvaluation_eq

#check @TopComb.FixedPointModules.coverEvaluation_apply_of_lt
/--
info: 'TopComb.FixedPointModules.coverEvaluation_apply_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.coverEvaluation_apply_of_lt

#check @TopComb.FixedPointModules.bijective_evaluationComponents
/--
info: 'TopComb.FixedPointModules.bijective_evaluationComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_evaluationComponents

#check @TopComb.FixedPointModules.centralPairCover_rep
/--
info: 'TopComb.FixedPointModules.centralPairCover_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairCover_rep

#check @TopComb.FixedPointModules.evaluationComponents_rep
/--
info: 'TopComb.FixedPointModules.evaluationComponents_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluationComponents_rep

#check @TopComb.FixedPointModules.hasTraceOne_cover
/--
info: 'TopComb.FixedPointModules.hasTraceOne_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.hasTraceOne_cover

#check @TopComb.FixedPointModules.centralPairEvaluation_injective_degree
/--
info: 'TopComb.FixedPointModules.centralPairEvaluation_injective_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralPairEvaluation_injective_degree

#check @TopComb.FixedPointModules.exists_centralPairEvaluation_eq
/--
info: 'TopComb.FixedPointModules.exists_centralPairEvaluation_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_centralPairEvaluation_eq

#check @TopComb.FixedPointModules.exists_homogeneous_representative
/--
info: 'TopComb.FixedPointModules.exists_homogeneous_representative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_homogeneous_representative

#check @TopComb.FixedPointModules.specializedEvaluation_mem_invariants
/--
info: 'TopComb.FixedPointModules.specializedEvaluation_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedEvaluation_mem_invariants

#check @TopComb.FixedPointModules.plainRep_eq_one_of_surjective
/--
info: 'TopComb.FixedPointModules.plainRep_eq_one_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.plainRep_eq_one_of_surjective

#check @TopComb.FixedPointModules.specializedEvaluation_injective_part
/--
info: 'TopComb.FixedPointModules.specializedEvaluation_injective_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedEvaluation_injective_part

#check @TopComb.FixedPointModules.map_specializedEvaluation_part
/--
info: 'TopComb.FixedPointModules.map_specializedEvaluation_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.map_specializedEvaluation_part

#check @TopComb.FixedPointModules.exists_eta_two_eq_one
/--
info: 'TopComb.FixedPointModules.exists_eta_two_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_eta_two_eq_one

#check @TopComb.FixedPointModules.eta_unitClass
/--
info: 'TopComb.FixedPointModules.eta_unitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.eta_unitClass

#check @TopComb.FixedPointModules.eq_smul_unitClass
/--
info: 'TopComb.FixedPointModules.eq_smul_unitClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.eq_smul_unitClass

#check @TopComb.FixedPointModules.homogenize_evaluation
/--
info: 'TopComb.FixedPointModules.homogenize_evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.homogenize_evaluation

#check @TopComb.FixedPointModules.evaluation_injective_degree
/--
info: 'TopComb.FixedPointModules.evaluation_injective_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluation_injective_degree

#check @TopComb.FixedPointModules.pairEvaluation_injective_degree
/--
info: 'TopComb.FixedPointModules.pairEvaluation_injective_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairEvaluation_injective_degree

#check @TopComb.FixedPointModules.exists_pairEvaluation_eq
/--
info: 'TopComb.FixedPointModules.exists_pairEvaluation_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_pairEvaluation_eq

#check @TopComb.FixedPointModules.DoubleLabel.eq_or_eq_flip
/--
info: 'TopComb.FixedPointModules.DoubleLabel.eq_or_eq_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.eq_or_eq_flip

#check @TopComb.FixedPointModules.DoubleLabel.flip_flip
/--
info: 'TopComb.FixedPointModules.DoubleLabel.flip_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.flip_flip

#check @TopComb.FixedPointModules.DoubleLabel.proj_flip
/--
info: 'TopComb.FixedPointModules.DoubleLabel.proj_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.proj_flip

#check @TopComb.FixedPointModules.DoubleLabel.firstLabel_flip
/--
info: 'TopComb.FixedPointModules.DoubleLabel.firstLabel_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.firstLabel_flip

#check @TopComb.FixedPointModules.DoubleLabel.simplexCobd_two
/--
info: 'TopComb.FixedPointModules.DoubleLabel.simplexCobd_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.simplexCobd_two

#check @TopComb.FixedPointModules.DoubleLabel.transferValues_proj
/--
info: 'TopComb.FixedPointModules.DoubleLabel.transferValues_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.transferValues_proj

#check @TopComb.FixedPointModules.DoubleLabel.ext_proj
/--
info: 'TopComb.FixedPointModules.DoubleLabel.ext_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.ext_proj

#check @TopComb.FixedPointModules.DoubleLabel.simplexCobd_transferValues
/--
info: 'TopComb.FixedPointModules.DoubleLabel.simplexCobd_transferValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.simplexCobd_transferValues

#check @TopComb.FixedPointModules.DoubleLabel.transferValues_comp_proj
/--
info: 'TopComb.FixedPointModules.DoubleLabel.transferValues_comp_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.transferValues_comp_proj

#check @TopComb.FixedPointModules.DoubleLabel.exists_comp_proj_eq
/--
info: 'TopComb.FixedPointModules.DoubleLabel.exists_comp_proj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.exists_comp_proj_eq

#check @TopComb.FixedPointModules.DoubleLabel.vanishesOn_of_comp_proj
/--
info: 'TopComb.FixedPointModules.DoubleLabel.vanishesOn_of_comp_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.vanishesOn_of_comp_proj

#check @TopComb.FixedPointModules.DoubleLabel.proj_mem
/--
info: 'TopComb.FixedPointModules.DoubleLabel.proj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.proj_mem

#check @TopComb.FixedPointModules.DoubleLabel.vanishesOn_transferValues
/--
info: 'TopComb.FixedPointModules.DoubleLabel.vanishesOn_transferValues' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.vanishesOn_transferValues

#check @TopComb.FixedPointModules.DoubleLabel.transferValues_labelProduct
/--
info: 'TopComb.FixedPointModules.DoubleLabel.transferValues_labelProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.transferValues_labelProduct

#check @TopComb.FixedPointModules.DoubleLabel.vanishesOn_labelProduct
/--
info: 'TopComb.FixedPointModules.DoubleLabel.vanishesOn_labelProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.vanishesOn_labelProduct

#check @TopComb.FixedPointModules.DoubleLabel.vanishesOn_edgeProduct
/--
info: 'TopComb.FixedPointModules.DoubleLabel.vanishesOn_edgeProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.vanishesOn_edgeProduct

#check @TopComb.FixedPointModules.DoubleLabel.simplexCobd_labelProduct
/--
info: 'TopComb.FixedPointModules.DoubleLabel.simplexCobd_labelProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.simplexCobd_labelProduct

#check @TopComb.FixedPointModules.DoubleLabel.descend_relClass
/--
info: 'TopComb.FixedPointModules.DoubleLabel.descend_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.descend_relClass

#check @TopComb.FixedPointModules.DoubleLabel.transfer_relClass
/--
info: 'TopComb.FixedPointModules.DoubleLabel.transfer_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.transfer_relClass

#check @TopComb.FixedPointModules.DoubleLabel.edgeProduct_mem_relCocycles
/--
info: 'TopComb.FixedPointModules.DoubleLabel.edgeProduct_mem_relCocycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.edgeProduct_mem_relCocycles

#check @TopComb.FixedPointModules.DoubleLabel.simplexCobd_labelProduct_of_cocycle
/--
info: 'TopComb.FixedPointModules.DoubleLabel.simplexCobd_labelProduct_of_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.simplexCobd_labelProduct_of_cocycle

#check @TopComb.FixedPointModules.DoubleLabel.exists_transfer_eq
/--
info: 'TopComb.FixedPointModules.DoubleLabel.exists_transfer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.exists_transfer_eq

#check @TopComb.FixedPointModules.DoubleLabel.transfer_pull
/--
info: 'TopComb.FixedPointModules.DoubleLabel.transfer_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.transfer_pull

#check @TopComb.FixedPointModules.DoubleLabel.pull_edgeProduct
/--
info: 'TopComb.FixedPointModules.DoubleLabel.pull_edgeProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.pull_edgeProduct

#check @TopComb.FixedPointModules.DoubleLabel.exists_product_eq
/--
info: 'TopComb.FixedPointModules.DoubleLabel.exists_product_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.exists_product_eq

#check @TopComb.FixedPointModules.DoubleLabel.exists_pull_eq
/--
info: 'TopComb.FixedPointModules.DoubleLabel.exists_pull_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.DoubleLabel.exists_pull_eq

#check @TopComb.FixedPointModules.inducedPairMap_comp
/--
info: 'TopComb.FixedPointModules.inducedPairMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.inducedPairMap_comp

#check @TopComb.FixedPointModules.pairPullback_comp
/--
info: 'TopComb.FixedPointModules.pairPullback_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairPullback_comp

#check @TopComb.FixedPointModules.pairAction_apply
/--
info: 'TopComb.FixedPointModules.pairAction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairAction_apply

#check @TopComb.FixedPointModules.pairAction_add
/--
info: 'TopComb.FixedPointModules.pairAction_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairAction_add

#check @TopComb.FixedPointModules.pairAction_of_eq
/--
info: 'TopComb.FixedPointModules.pairAction_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairAction_of_eq

#check @TopComb.FixedPointModules.pairAction_of
/--
info: 'TopComb.FixedPointModules.pairAction_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairAction_of

#check @TopComb.FixedPointModules.commute_pairAction
/--
info: 'TopComb.FixedPointModules.commute_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.commute_pairAction

#check @TopComb.FixedPointModules.ambientBase_naturality
/--
info: 'TopComb.FixedPointModules.ambientBase_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ambientBase_naturality

#check @TopComb.FixedPointModules.pairPullback_pairAction
/--
info: 'TopComb.FixedPointModules.pairPullback_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pairPullback_pairAction

#check @TopComb.FixedPointModules.PairSpecialized.map_mk
/--
info: 'TopComb.FixedPointModules.PairSpecialized.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairSpecialized.map_mk

#check @TopComb.FixedPointModules.PairSpecialized.map_mem_part
/--
info: 'TopComb.FixedPointModules.PairSpecialized.map_mem_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairSpecialized.map_mem_part

#check @TopComb.FixedPointModules.PairSpecialized.isInternal
/--
info: 'TopComb.FixedPointModules.PairSpecialized.isInternal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairSpecialized.isInternal

#check @TopComb.FixedPointModules.exists_eq_pow_of_powers
/--
info: 'TopComb.FixedPointModules.exists_eq_pow_of_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_eq_pow_of_powers

#check @TopComb.FixedPointModules.borelMap_spaceAction
/--
info: 'TopComb.FixedPointModules.borelMap_spaceAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.borelMap_spaceAction

#check @TopComb.FixedPointModules.endLocalIso_of_powers
/--
info: 'TopComb.FixedPointModules.endLocalIso_of_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.endLocalIso_of_powers

#check @TopComb.FixedPointModules.endLocalIso_partIn
/--
info: 'TopComb.FixedPointModules.endLocalIso_partIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.endLocalIso_partIn

#check @TopComb.FixedPointModules.PairSpecialized.bijective_map_of_local
/--
info: 'TopComb.FixedPointModules.PairSpecialized.bijective_map_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairSpecialized.bijective_map_of_local

#check @TopComb.FixedPointModules.exists_of_mem_periodicRelations
/--
info: 'TopComb.FixedPointModules.exists_of_mem_periodicRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_of_mem_periodicRelations

#check @TopComb.FixedPointModules.mem_of_lof_mem_periodicRelations
/--
info: 'TopComb.FixedPointModules.mem_of_lof_mem_periodicRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mem_of_lof_mem_periodicRelations

#check @TopComb.FixedPointModules.mk_lof_operator
/--
info: 'TopComb.FixedPointModules.mk_lof_operator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mk_lof_operator

#check @TopComb.FixedPointModules.range_mk_lof
/--
info: 'TopComb.FixedPointModules.range_mk_lof' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.range_mk_lof

#check @TopComb.FixedPointModules.ker_mk_lof
/--
info: 'TopComb.FixedPointModules.ker_mk_lof' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ker_mk_lof

#check @TopComb.FixedPointModules.residuePartEquiv_mk
/--
info: 'TopComb.FixedPointModules.residuePartEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residuePartEquiv_mk

#check @TopComb.FixedPointModules.borelBaseProj_pointInclusion
/--
info: 'TopComb.FixedPointModules.borelBaseProj_pointInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.borelBaseProj_pointInclusion

#check @TopComb.FixedPointModules.pointRestriction_action
/--
info: 'TopComb.FixedPointModules.pointRestriction_action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.pointRestriction_action

#check @TopComb.FixedPointModules.exists_pointRestriction_ne_zero_degree
/--
info: 'TopComb.FixedPointModules.exists_pointRestriction_ne_zero_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_pointRestriction_ne_zero_degree

#check @TopComb.FixedPointModules.specializedGrade_ne_zero
/--
info: 'TopComb.FixedPointModules.specializedGrade_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedGrade_ne_zero

#check @TopComb.FixedPointModules.exists_coh_ne_zero
/--
info: 'TopComb.FixedPointModules.exists_coh_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_coh_ne_zero

#check @TopComb.FixedPointModules.orderTwoT_ne
/--
info: 'TopComb.FixedPointModules.orderTwoT_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.orderTwoT_ne

#check @TopComb.FixedPointModules.orderTwoS_ne
/--
info: 'TopComb.FixedPointModules.orderTwoS_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.orderTwoS_ne

#check @TopComb.FixedPointModules.eta_two_injective
/--
info: 'TopComb.FixedPointModules.eta_two_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.eta_two_injective

#check @TopComb.FixedPointModules.IsPeriodicCharacter.exists_evaluation
/--
info: 'TopComb.FixedPointModules.IsPeriodicCharacter.exists_evaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.IsPeriodicCharacter.exists_evaluation

#check @TopComb.FixedPointModules.quaternionEta_off
/--
info: 'TopComb.FixedPointModules.quaternionEta_off' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.quaternionEta_off

#check @TopComb.FixedPointModules.evaluation_eq_quaternionEta
/--
info: 'TopComb.FixedPointModules.evaluation_eq_quaternionEta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.evaluation_eq_quaternionEta

#check @TopComb.FixedPointModules.IsPeriodicCharacter.toLinearMap_eq
/--
info: 'TopComb.FixedPointModules.IsPeriodicCharacter.toLinearMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.IsPeriodicCharacter.toLinearMap_eq

#check @TopComb.FixedPointModules.existsUnique_isPeriodicCharacter
/--
info: 'TopComb.FixedPointModules.existsUnique_isPeriodicCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.existsUnique_isPeriodicCharacter

#check @TopComb.FixedPointModules.exists_quaternionEta_eq_one
/--
info: 'TopComb.FixedPointModules.exists_quaternionEta_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_quaternionEta_eq_one

#check @TopComb.FixedPointModules.centralHom_smul
/--
info: 'TopComb.FixedPointModules.centralHom_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralHom_smul

#check @TopComb.FixedPointModules.quaternionEvaluation_pairAction
/--
info: 'TopComb.FixedPointModules.quaternionEvaluation_pairAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.quaternionEvaluation_pairAction

#check @TopComb.FixedPointModules.lift_eq_specializedFixed
/--
info: 'TopComb.FixedPointModules.lift_eq_specializedFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.lift_eq_specializedFixed

#check @TopComb.FixedPointModules.bijective_restrictCentral
/--
info: 'TopComb.FixedPointModules.bijective_restrictCentral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_restrictCentral

#check @TopComb.FixedPointModules.restrictCentral_part
/--
info: 'TopComb.FixedPointModules.restrictCentral_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.restrictCentral_part

#check @TopComb.FixedPointModules.bijective_quaternionSpecialized
/--
info: 'TopComb.FixedPointModules.bijective_quaternionSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_quaternionSpecialized

#check @TopComb.FixedPointModules.quaternionEta_restrict_bijective
/--
info: 'TopComb.FixedPointModules.quaternionEta_restrict_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.quaternionEta_restrict_bijective

#check @TopComb.FixedPointModules.exists_quaternionGradedEquiv
/--
info: 'TopComb.FixedPointModules.exists_quaternionGradedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_quaternionGradedEquiv

#check @TopComb.FixedPointModules.bijective_quaternionSpecialized_of_trivial
/--
info: 'TopComb.FixedPointModules.bijective_quaternionSpecialized_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.bijective_quaternionSpecialized_of_trivial

#check @TopComb.FixedPointModules.quaternionSpecialized_part_of_trivial
/--
info: 'TopComb.FixedPointModules.quaternionSpecialized_part_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.quaternionSpecialized_part_of_trivial

#check @TopComb.FixedPointModules.signClass_comp
/--
info: 'TopComb.FixedPointModules.signClass_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.signClass_comp

#check @TopComb.FixedPointModules.paritySign_add
/--
info: 'TopComb.FixedPointModules.paritySign_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.paritySign_add

#check @TopComb.FixedPointModules.paritySign_sub
/--
info: 'TopComb.FixedPointModules.paritySign_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.paritySign_sub

#check @TopComb.FixedPointModules.paritySign_natCast
/--
info: 'TopComb.FixedPointModules.paritySign_natCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.paritySign_natCast

#check @TopComb.FixedPointModules.paritySign_one
/--
info: 'TopComb.FixedPointModules.paritySign_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.paritySign_one

#check @TopComb.FixedPointModules.exists_pow_eq_zero
/--
info: 'TopComb.FixedPointModules.exists_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_pow_eq_zero

#check @TopComb.FixedPointModules.exists_signClass_pow_eq_zero
/--
info: 'TopComb.FixedPointModules.exists_signClass_pow_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_signClass_pow_eq_zero

#check @TopComb.FixedPointModules.resCenter_ker_ne
/--
info: 'TopComb.FixedPointModules.resCenter_ker_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.resCenter_ker_ne

#check @TopComb.FixedPointModules.highPeriodic_cyclic
/--
info: 'TopComb.FixedPointModules.highPeriodic_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.highPeriodic_cyclic

#check @TopComb.FixedPointModules.highPeriodic_quaternion
/--
info: 'TopComb.FixedPointModules.highPeriodic_quaternion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.highPeriodic_quaternion

#check @TopComb.FixedPointModules.specializedFixed_injective_part
/--
info: 'TopComb.FixedPointModules.specializedFixed_injective_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.specializedFixed_injective_part

#check @TopComb.FixedPointModules.exists_specializedFixed_eq
/--
info: 'TopComb.FixedPointModules.exists_specializedFixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_specializedFixed_eq

#check @TopComb.FixedPointModules.centralHom_mul_comm
/--
info: 'TopComb.FixedPointModules.centralHom_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.centralHom_mul_comm

#check @TopComb.FixedPointModules.quaternionEvaluation_mem_invariants
/--
info: 'TopComb.FixedPointModules.quaternionEvaluation_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.quaternionEvaluation_mem_invariants

#check @TopComb.FixedPointModules.quaternionSpecialized_mem_invariants
/--
info: 'TopComb.FixedPointModules.quaternionSpecialized_mem_invariants' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.quaternionSpecialized_mem_invariants

#check @TopComb.FixedPointModules.plainRep_eq_one_of_quaternionSpecialized
/--
info: 'TopComb.FixedPointModules.plainRep_eq_one_of_quaternionSpecialized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.plainRep_eq_one_of_quaternionSpecialized

#check @TopComb.FixedPointModules.exists_quaternionInvariantEquiv
/--
info: 'TopComb.FixedPointModules.exists_quaternionInvariantEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_quaternionInvariantEquiv

#check @TopComb.FixedPointModules.exists_quaternionInvariantEquiv_of_projective
/--
info: 'TopComb.FixedPointModules.exists_quaternionInvariantEquiv_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_quaternionInvariantEquiv_of_projective

#check @TopComb.FixedPointModules.PairCover.move_one
/--
info: 'TopComb.FixedPointModules.PairCover.move_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.move_one

#check @TopComb.FixedPointModules.PairCover.move_mul
/--
info: 'TopComb.FixedPointModules.PairCover.move_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.move_mul

#check @TopComb.FixedPointModules.PairCover.move_mem
/--
info: 'TopComb.FixedPointModules.PairCover.move_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.move_mem

#check @TopComb.FixedPointModules.PairCover.proj_move
/--
info: 'TopComb.FixedPointModules.PairCover.proj_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.proj_move

#check @TopComb.FixedPointModules.PairCover.cochainRep_apply
/--
info: 'TopComb.FixedPointModules.PairCover.cochainRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.cochainRep_apply

#check @TopComb.FixedPointModules.PairCover.cohomologyRep_apply
/--
info: 'TopComb.FixedPointModules.PairCover.cohomologyRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.cohomologyRep_apply

#check @TopComb.FixedPointModules.PairCover.mem_relCocycles_of_ker
/--
info: 'TopComb.FixedPointModules.PairCover.mem_relCocycles_of_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.mem_relCocycles_of_ker

#check @TopComb.FixedPointModules.PairCover.hasTraceOne_cochainRep
/--
info: 'TopComb.FixedPointModules.PairCover.hasTraceOne_cochainRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.hasTraceOne_cochainRep

#check @TopComb.FixedPointModules.PairCover.exists_descend
/--
info: 'TopComb.FixedPointModules.PairCover.exists_descend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.exists_descend

#check @TopComb.FixedPointModules.PairCover.comp_proj_injective
/--
info: 'TopComb.FixedPointModules.PairCover.comp_proj_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.comp_proj_injective

#check @TopComb.FixedPointModules.PairCover.pull_relClass
/--
info: 'TopComb.FixedPointModules.PairCover.pull_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.pull_relClass

#check @TopComb.FixedPointModules.PairCover.injective
/--
info: 'TopComb.FixedPointModules.PairCover.injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.injective

#check @TopComb.FixedPointModules.PairCover.exists_eq_iff
/--
info: 'TopComb.FixedPointModules.PairCover.exists_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.PairCover.exists_eq_iff

#check @TopComb.FixedPointModules.sub_mem_scalarRelations
/--
info: 'TopComb.FixedPointModules.sub_mem_scalarRelations' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.sub_mem_scalarRelations

#check @TopComb.FixedPointModules.scalarRelations_le_ker
/--
info: 'TopComb.FixedPointModules.scalarRelations_le_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.scalarRelations_le_ker

#check @TopComb.FixedPointModules.map_mem_scalarRelations
/--
info: 'TopComb.FixedPointModules.map_mem_scalarRelations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.map_mem_scalarRelations

#check @TopComb.FixedPointModules.ScalarQuotient.map_mk
/--
info: 'TopComb.FixedPointModules.ScalarQuotient.map_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ScalarQuotient.map_mk

#check @TopComb.FixedPointModules.ScalarQuotient.lift_mk
/--
info: 'TopComb.FixedPointModules.ScalarQuotient.lift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ScalarQuotient.lift_mk

#check @TopComb.FixedPointModules.ScalarQuotient.mk_apply
/--
info: 'TopComb.FixedPointModules.ScalarQuotient.mk_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ScalarQuotient.mk_apply

#check @TopComb.FixedPointModules.ScalarQuotient.mk_pow
/--
info: 'TopComb.FixedPointModules.ScalarQuotient.mk_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ScalarQuotient.mk_pow

#check @TopComb.FixedPointModules.ScalarQuotient.bijective_map
/--
info: 'TopComb.FixedPointModules.ScalarQuotient.bijective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ScalarQuotient.bijective_map

#check @TopComb.FixedPointModules.residueProjection_lof_self
/--
info: 'TopComb.FixedPointModules.residueProjection_lof_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residueProjection_lof_self

#check @TopComb.FixedPointModules.residueProjection_lof_of_ne
/--
info: 'TopComb.FixedPointModules.residueProjection_lof_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residueProjection_lof_of_ne

#check @TopComb.FixedPointModules.residueProjection_apply
/--
info: 'TopComb.FixedPointModules.residueProjection_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residueProjection_apply

#check @TopComb.FixedPointModules.residueProjection_idem
/--
info: 'TopComb.FixedPointModules.residueProjection_idem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residueProjection_idem

#check @TopComb.FixedPointModules.residueProjection_of_ne
/--
info: 'TopComb.FixedPointModules.residueProjection_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residueProjection_of_ne

#check @TopComb.FixedPointModules.sum_residueProjection
/--
info: 'TopComb.FixedPointModules.sum_residueProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.sum_residueProjection

#check @TopComb.FixedPointModules.residueProjection_comm
/--
info: 'TopComb.FixedPointModules.residueProjection_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.residueProjection_comm

#check @TopComb.FixedPointModules.mk_mem_residuePart
/--
info: 'TopComb.FixedPointModules.mk_mem_residuePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mk_mem_residuePart

#check @TopComb.FixedPointModules.isInternal_residuePart
/--
info: 'TopComb.FixedPointModules.isInternal_residuePart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isInternal_residuePart

#check @TopComb.FixedPointModules.smul_units_comm
/--
info: 'TopComb.FixedPointModules.smul_units_comm' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.smul_units_comm

#check @TopComb.FixedPointModules.isQuotientCoveringMap_signProj
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_signProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_signProj

#check @TopComb.FixedPointModules.signPairProj_surjective
/--
info: 'TopComb.FixedPointModules.signPairProj_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.signPairProj_surjective

#check @TopComb.FixedPointModules.exists_signPairMove
/--
info: 'TopComb.FixedPointModules.exists_signPairMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_signPairMove

#check @TopComb.FixedPointModules.eq_one_of_signPairMove
/--
info: 'TopComb.FixedPointModules.eq_one_of_signPairMove' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.eq_one_of_signPairMove

#check @TopComb.FixedPointModules.isQuotientCoveringMap_pointCover
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_pointCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_pointCover

#check @TopComb.FixedPointModules.borelMap_toPointCover
/--
info: 'TopComb.FixedPointModules.borelMap_toPointCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.borelMap_toPointCover

#check @TopComb.FixedPointModules.toPointCover_move
/--
info: 'TopComb.FixedPointModules.toPointCover_move' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.toPointCover_move

#check @TopComb.FixedPointModules.isClassOfValues_pointEdge
/--
info: 'TopComb.FixedPointModules.isClassOfValues_pointEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isClassOfValues_pointEdge

#check @TopComb.FixedPointModules.exists_signClass
/--
info: 'TopComb.FixedPointModules.exists_signClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_signClass

#check @TopComb.FixedPointModules.cohomologyMap_signClass
/--
info: 'TopComb.FixedPointModules.cohomologyMap_signClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyMap_signClass

#check @TopComb.FixedPointModules.baseCup_relClass
/--
info: 'TopComb.FixedPointModules.baseCup_relClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.baseCup_relClass

#check @TopComb.FixedPointModules.simplexCobd_pointEdge
/--
info: 'TopComb.FixedPointModules.simplexCobd_pointEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.simplexCobd_pointEdge

#check @TopComb.FixedPointModules.relClass_edgeProduct
/--
info: 'TopComb.FixedPointModules.relClass_edgeProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.relClass_edgeProduct

#check @TopComb.FixedPointModules.signDoubleLabel_pull
/--
info: 'TopComb.FixedPointModules.signDoubleLabel_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.signDoubleLabel_pull

#check @TopComb.FixedPointModules.signTransfer_baseCup
/--
info: 'TopComb.FixedPointModules.signTransfer_baseCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.signTransfer_baseCup

#check @TopComb.FixedPointModules.rel_signPairProj_baseCup
/--
info: 'TopComb.FixedPointModules.rel_signPairProj_baseCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rel_signPairProj_baseCup

#check @TopComb.FixedPointModules.baseCup_comm
/--
info: 'TopComb.FixedPointModules.baseCup_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.baseCup_comm

#check @TopComb.FixedPointModules.circle_eq_or_neg
/--
info: 'TopComb.FixedPointModules.circle_eq_or_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.circle_eq_or_neg

#check @TopComb.FixedPointModules.exists_mul_self_circle
/--
info: 'TopComb.FixedPointModules.exists_mul_self_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.exists_mul_self_circle

#check @TopComb.FixedPointModules.isSphere_circle
/--
info: 'TopComb.FixedPointModules.isSphere_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isSphere_circle

#check @TopComb.FixedPointModules.finite_cohomology_circle
/--
info: 'TopComb.FixedPointModules.finite_cohomology_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.finite_cohomology_circle

#check @TopComb.FixedPointModules.linearMap_eq_id_of_finrank_eq_one
/--
info: 'TopComb.FixedPointModules.linearMap_eq_id_of_finrank_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.linearMap_eq_id_of_finrank_eq_one

#check @TopComb.FixedPointModules.cohomologyMap_circle
/--
info: 'TopComb.FixedPointModules.cohomologyMap_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyMap_circle

#check @TopComb.FixedPointModules.cohomologyRingMap_circle
/--
info: 'TopComb.FixedPointModules.cohomologyRingMap_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyRingMap_circle

#check @TopComb.FixedPointModules.cohomologyRingMap_circle_prod
/--
info: 'TopComb.FixedPointModules.cohomologyRingMap_circle_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyRingMap_circle_prod

#check @TopComb.FixedPointModules.rootPoint_add
/--
info: 'TopComb.FixedPointModules.rootPoint_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rootPoint_add

#check @TopComb.FixedPointModules.rootPoint_sub
/--
info: 'TopComb.FixedPointModules.rootPoint_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rootPoint_sub

#check @TopComb.FixedPointModules.rootPoint_zero
/--
info: 'TopComb.FixedPointModules.rootPoint_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rootPoint_zero

#check @TopComb.FixedPointModules.rootPoint_injective
/--
info: 'TopComb.FixedPointModules.rootPoint_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rootPoint_injective

#check @TopComb.FixedPointModules.rootPoint_eq_neg_one
/--
info: 'TopComb.FixedPointModules.rootPoint_eq_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rootPoint_eq_neg_one

#check @TopComb.FixedPointModules.rootPoint_half
/--
info: 'TopComb.FixedPointModules.rootPoint_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.rootPoint_half

#check @TopComb.FixedPointModules.signPoint_neg_one
/--
info: 'TopComb.FixedPointModules.signPoint_neg_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.signPoint_neg_one

#check @TopComb.FixedPointModules.neg_one_smul_coverTorus
/--
info: 'TopComb.FixedPointModules.neg_one_smul_coverTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.neg_one_smul_coverTorus

#check @TopComb.FixedPointModules.smul_comm_coverTorus
/--
info: 'TopComb.FixedPointModules.smul_comm_coverTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.smul_comm_coverTorus

#check @TopComb.FixedPointModules.smul_eq_neg_of_orderOf
/--
info: 'TopComb.FixedPointModules.smul_eq_neg_of_orderOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.smul_eq_neg_of_orderOf

#check @TopComb.FixedPointModules.torusCover_surjective
/--
info: 'TopComb.FixedPointModules.torusCover_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.torusCover_surjective

#check @TopComb.FixedPointModules.isQuotientCoveringMap_torusCover
/--
info: 'TopComb.FixedPointModules.isQuotientCoveringMap_torusCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isQuotientCoveringMap_torusCover

#check @TopComb.FixedPointModules.cohomologyRingMap_quaternionTorus
/--
info: 'TopComb.FixedPointModules.cohomologyRingMap_quaternionTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cohomologyRingMap_quaternionTorus

#check @TopComb.FixedPointModules.central_smul_coverTorus
/--
info: 'TopComb.FixedPointModules.central_smul_coverTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.central_smul_coverTorus

#check @TopComb.FixedPointModules.mem_fixedSpace_torus
/--
info: 'TopComb.FixedPointModules.mem_fixedSpace_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.mem_fixedSpace_torus

#check @TopComb.FixedPointModules.subsingleton_cohomology_fixedSpace_torus
/--
info: 'TopComb.FixedPointModules.subsingleton_cohomology_fixedSpace_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.subsingleton_cohomology_fixedSpace_torus

#check @TopComb.FixedPointModules.ordinaryGrade_fixedSpace_torus
/--
info: 'TopComb.FixedPointModules.ordinaryGrade_fixedSpace_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ordinaryGrade_fixedSpace_torus

#check @TopComb.FixedPointModules.isEmpty_gradedEquiv_torus
/--
info: 'TopComb.FixedPointModules.isEmpty_gradedEquiv_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.isEmpty_gradedEquiv_torus

#check @TopComb.FixedPointModules.cosetSum_apply
/--
info: 'TopComb.FixedPointModules.cosetSum_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cosetSum_apply

#check @TopComb.FixedPointModules.apply_eq_of_mk_eq
/--
info: 'TopComb.FixedPointModules.apply_eq_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.apply_eq_of_mk_eq

#check @TopComb.FixedPointModules.apply_inv_eq_of_mk_eq
/--
info: 'TopComb.FixedPointModules.apply_inv_eq_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.apply_inv_eq_of_mk_eq

#check @TopComb.FixedPointModules.cosetSum_equivariant
/--
info: 'TopComb.FixedPointModules.cosetSum_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cosetSum_equivariant

#check @TopComb.FixedPointModules.cosetSum_comp_left
/--
info: 'TopComb.FixedPointModules.cosetSum_comp_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cosetSum_comp_left

#check @TopComb.FixedPointModules.cosetSum_comp_right
/--
info: 'TopComb.FixedPointModules.cosetSum_comp_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.cosetSum_comp_right

#check @TopComb.FixedPointModules.HasTraceOne.of_equiv
/--
info: 'TopComb.FixedPointModules.HasTraceOne.of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.HasTraceOne.of_equiv

#check @TopComb.FixedPointModules.sum_coefficientOne
/--
info: 'TopComb.FixedPointModules.sum_coefficientOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.sum_coefficientOne

#check @TopComb.FixedPointModules.hasTraceOne_of_projective
/--
info: 'TopComb.FixedPointModules.hasTraceOne_of_projective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.hasTraceOne_of_projective

#check @TopComb.FixedPointModules.ComplexData.exists_representatives
/--
info: 'TopComb.FixedPointModules.ComplexData.exists_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ComplexData.exists_representatives

#check @TopComb.FixedPointModules.ComplexData.exists_extension
/--
info: 'TopComb.FixedPointModules.ComplexData.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ComplexData.exists_extension

#check @TopComb.FixedPointModules.ComplexData.exists_primitives
/--
info: 'TopComb.FixedPointModules.ComplexData.exists_primitives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ComplexData.exists_primitives

#check @TopComb.FixedPointModules.ComplexData.exists_projection
/--
info: 'TopComb.FixedPointModules.ComplexData.exists_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ComplexData.exists_projection

#check @TopComb.FixedPointModules.ComplexData.exists_invariant_cocycle
/--
info: 'TopComb.FixedPointModules.ComplexData.exists_invariant_cocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ComplexData.exists_invariant_cocycle

#check @TopComb.FixedPointModules.ComplexData.exists_invariant_primitive
/--
info: 'TopComb.FixedPointModules.ComplexData.exists_invariant_primitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.ComplexData.exists_invariant_primitive

#check @TopComb.FixedPointModules.TransferSequence.exists_u_eq_of_w
/--
info: 'TopComb.FixedPointModules.TransferSequence.exists_u_eq_of_w' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.TransferSequence.exists_u_eq_of_w

#check @TopComb.FixedPointModules.TransferSequence.exists_u_eq
/--
info: 'TopComb.FixedPointModules.TransferSequence.exists_u_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.TransferSequence.exists_u_eq

#check @TopComb.FixedPointModules.TransferSequence.bijective
/--
info: 'TopComb.FixedPointModules.TransferSequence.bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointModules.TransferSequence.bijective
