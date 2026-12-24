module

import TopComb.BurnsideRingLie.Classes
import TopComb.BurnsideRingLie.Components
import TopComb.BurnsideRingLie.Congruences
import TopComb.BurnsideRingLie.FiniteGroups
import TopComb.BurnsideRingLie.GhostBasis
import TopComb.BurnsideRingLie.Idempotents
import TopComb.BurnsideRingLie.IntegralSpectrum
import TopComb.BurnsideRingLie.Marks
import TopComb.BurnsideRingLie.NormalExtensions
import TopComb.BurnsideRingLie.Operations
import TopComb.BurnsideRingLie.Ring
import TopComb.BurnsideRingLie.SolvableChains
import TopComb.TransformationGroups.SubgroupSpaceContinuity.DerivedSubgroups

/-! The Burnside ring of a compact Lie group, and the continuity of the derived subgroup and of the
solvable residual on the space of closed subgroups; tom Dieck, *Transformation Groups*, Sections
IV.2-IV.5 and IV.7. Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.SubgroupSpace.tendsto_iff_inter_nonempty
/--
info: 'TopComb.SubgroupSpace.tendsto_iff_inter_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.tendsto_iff_inter_nonempty

#check @TopComb.SubgroupSpace.closedDerived
/--
info: 'TopComb.SubgroupSpace.closedDerived' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.closedDerived

#check @TopComb.SubgroupSpace.toSubgroup_closedDerived
/--
info: 'TopComb.SubgroupSpace.toSubgroup_closedDerived' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup_closedDerived

#check @TopComb.SubgroupSpace.solvableResidual
/--
info: 'TopComb.SubgroupSpace.solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.solvableResidual

#check @TopComb.SubgroupSpace.toSubgroup_solvableResidual
/--
info: 'TopComb.SubgroupSpace.toSubgroup_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup_solvableResidual

#check @TopComb.SubgroupSpace.closedDerived_one_closedDerived
/--
info: 'TopComb.SubgroupSpace.closedDerived_one_closedDerived' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.closedDerived_one_closedDerived

#check @TopComb.SubgroupSpace.closedDerived_smul
/--
info: 'TopComb.SubgroupSpace.closedDerived_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.closedDerived_smul

#check @TopComb.SubgroupSpace.solvableResidual_smul
/--
info: 'TopComb.SubgroupSpace.solvableResidual_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.solvableResidual_smul

#check @TopComb.SubgroupSpace.solvableResidual_le
/--
info: 'TopComb.SubgroupSpace.solvableResidual_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.solvableResidual_le

#check @TopComb.SubgroupSpace.eventually_closedDerived_inter_nonempty
/--
info: 'TopComb.SubgroupSpace.eventually_closedDerived_inter_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.eventually_closedDerived_inter_nonempty

#check @TopComb.SubgroupSpace.continuous_closedDerived_one
/--
info: 'TopComb.SubgroupSpace.continuous_closedDerived_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.continuous_closedDerived_one

#check @TopComb.SubgroupSpace.continuous_closedDerived
/--
info: 'TopComb.SubgroupSpace.continuous_closedDerived' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.continuous_closedDerived

#check @TopComb.SubgroupSpace.exists_closedDerived_eq_solvableResidual
/--
info: 'TopComb.SubgroupSpace.exists_closedDerived_eq_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.exists_closedDerived_eq_solvableResidual

#check @TopComb.SubgroupSpace.continuous_solvableResidual
/--
info: 'TopComb.SubgroupSpace.continuous_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.continuous_solvableResidual

#check @TopComb.SubgroupSpace.solvableResidual_solvableResidual
/--
info: 'TopComb.SubgroupSpace.solvableResidual_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.solvableResidual_solvableResidual

#check @TopComb.perfectSubgroups
/--
info: 'TopComb.perfectSubgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectSubgroups

#check @TopComb.mem_perfectSubgroups_iff
/--
info: 'TopComb.mem_perfectSubgroups_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_perfectSubgroups_iff

#check @TopComb.mem_perfectSubgroups_iff_solvableResidual_eq
/--
info: 'TopComb.mem_perfectSubgroups_iff_solvableResidual_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_perfectSubgroups_iff_solvableResidual_eq

#check @TopComb.solvableResidual_mem_perfectSubgroups
/--
info: 'TopComb.solvableResidual_mem_perfectSubgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solvableResidual_mem_perfectSubgroups

#check @TopComb.isClosed_perfectSubgroups
/--
info: 'TopComb.isClosed_perfectSubgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_perfectSubgroups

#check @TopComb.SubgroupClassSpace.solvableResidual
/--
info: 'TopComb.SubgroupClassSpace.solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.solvableResidual

#check @TopComb.SubgroupClassSpace.solvableResidual_mk
/--
info: 'TopComb.SubgroupClassSpace.solvableResidual_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.solvableResidual_mk

#check @TopComb.SubgroupClassSpace.continuous_solvableResidual
/--
info: 'TopComb.SubgroupClassSpace.continuous_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.continuous_solvableResidual

#check @TopComb.isClosed_setOf_solvableResidual_eq
/--
info: 'TopComb.isClosed_setOf_solvableResidual_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_solvableResidual_eq

#check @TopComb.isClosed_setOf_isConj_solvableResidual
/--
info: 'TopComb.isClosed_setOf_isConj_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_isConj_solvableResidual

#check @TopComb.SubgroupClassSpace.mk_le_mk
/--
info: 'TopComb.SubgroupClassSpace.mk_le_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.mk_le_mk

#check @TopComb.SubgroupClassSpace.toOrbitType_antisymm
/--
info: 'TopComb.SubgroupClassSpace.toOrbitType_antisymm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.toOrbitType_antisymm

#check @TopComb.SubgroupClassSpace.eq_of_le_of_mk_le
/--
info: 'TopComb.SubgroupClassSpace.eq_of_le_of_mk_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.eq_of_le_of_mk_le

#check @TopComb.SubgroupClassSpace.eventually_le
/--
info: 'TopComb.SubgroupClassSpace.eventually_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.eventually_le

#check @TopComb.SubgroupClassSpace.isClopen_setOf_le
/--
info: 'TopComb.SubgroupClassSpace.isClopen_setOf_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.isClopen_setOf_le

#check @TopComb.SubgroupClassSpace.exists_maximal
/--
info: 'TopComb.SubgroupClassSpace.exists_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.exists_maximal

#check @TopComb.SubgroupSpace.isClosed_toSubgroup
/--
info: 'TopComb.SubgroupSpace.isClosed_toSubgroup' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isClosed_toSubgroup

#check @TopComb.SubgroupSpace.weylSpan
/--
info: 'TopComb.SubgroupSpace.weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.weylSpan

#check @TopComb.SubgroupSpace.le_weylSpan
/--
info: 'TopComb.SubgroupSpace.le_weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.le_weylSpan

#check @TopComb.SubgroupSpace.weylSpan_one
/--
info: 'TopComb.SubgroupSpace.weylSpan_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.weylSpan_one

#check @TopComb.SubgroupSpace.weylSpan_ne
/--
info: 'TopComb.SubgroupSpace.weylSpan_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.weylSpan_ne

#check @TopComb.SubgroupSpace.relIndex_weylPreimage_ne_zero
/--
info: 'TopComb.SubgroupSpace.relIndex_weylPreimage_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.relIndex_weylPreimage_ne_zero

#check @TopComb.SubgroupSpace.isClosed_weylPreimage
/--
info: 'TopComb.SubgroupSpace.isClosed_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.isClosed_weylPreimage

#check @TopComb.SubgroupSpace.toSubgroup_weylSpan
/--
info: 'TopComb.SubgroupSpace.toSubgroup_weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup_weylSpan

#check @TopComb.SubgroupSpace.mk_lt_mk_weylSpan
/--
info: 'TopComb.SubgroupSpace.mk_lt_mk_weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.mk_lt_mk_weylSpan

#check @TopComb.exists_isTorusExtension
/--
info: 'TopComb.exists_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorusExtension

#check @TopComb.perfectClasses
/--
info: 'TopComb.perfectClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.perfectClasses

#check @TopComb.mem_perfectClasses_iff
/--
info: 'TopComb.mem_perfectClasses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_perfectClasses_iff

#check @TopComb.solvableResidual_mem_perfectClasses
/--
info: 'TopComb.solvableResidual_mem_perfectClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solvableResidual_mem_perfectClasses

#check @TopComb.LieBurnsideRing.primeAt
/--
info: 'TopComb.LieBurnsideRing.primeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeAt

#check @TopComb.LieBurnsideRing.mem_primeAt
/--
info: 'TopComb.LieBurnsideRing.mem_primeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_primeAt

#check @TopComb.LieBurnsideRing.mem_primeAt_mk
/--
info: 'TopComb.LieBurnsideRing.mem_primeAt_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_primeAt_mk

#check @TopComb.LieBurnsideRing.primeMap
/--
info: 'TopComb.LieBurnsideRing.primeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeMap

#check @TopComb.LieBurnsideRing.continuous_primeMap
/--
info: 'TopComb.LieBurnsideRing.continuous_primeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.continuous_primeMap

#check @TopComb.LieBurnsideRing.surjective_primeMap
/--
info: 'TopComb.LieBurnsideRing.surjective_primeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.surjective_primeMap

#check @TopComb.LieBurnsideRing.isClosedMap_primeMap
/--
info: 'TopComb.LieBurnsideRing.isClosedMap_primeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isClosedMap_primeMap

#check @TopComb.LieBurnsideRing.isQuotientMap_primeMap
/--
info: 'TopComb.LieBurnsideRing.isQuotientMap_primeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isQuotientMap_primeMap

#check @TopComb.LieBurnsideRing.isIntegral_ghost
/--
info: 'TopComb.LieBurnsideRing.isIntegral_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIntegral_ghost

#check @TopComb.LieBurnsideRing.exists_mem_finiteWeylClasses_primeAt_eq
/--
info: 'TopComb.LieBurnsideRing.exists_mem_finiteWeylClasses_primeAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_mem_finiteWeylClasses_primeAt_eq

#check @TopComb.LieBurnsideRing.primeMap_finiteWeylClasses
/--
info: 'TopComb.LieBurnsideRing.primeMap_finiteWeylClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeMap_finiteWeylClasses

#check @TopComb.LieBurnsideRing.primeAt_eq_of_torus
/--
info: 'TopComb.LieBurnsideRing.primeAt_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeAt_eq_of_torus

#check @TopComb.LieBurnsideRing.primeAt_eq_of_prime
/--
info: 'TopComb.LieBurnsideRing.primeAt_eq_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.primeAt_eq_of_prime

#check @TopComb.LieBurnsideRing.solvableResidual_eq_of_primeAt_eq
/--
info: 'TopComb.LieBurnsideRing.solvableResidual_eq_of_primeAt_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.solvableResidual_eq_of_primeAt_eq

#check @TopComb.LieBurnsideRing.toPerfectClasses
/--
info: 'TopComb.LieBurnsideRing.toPerfectClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.toPerfectClasses

#check @TopComb.LieBurnsideRing.toPerfectClasses_primeAt
/--
info: 'TopComb.LieBurnsideRing.toPerfectClasses_primeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.toPerfectClasses_primeAt

#check @TopComb.LieBurnsideRing.continuous_toPerfectClasses
/--
info: 'TopComb.LieBurnsideRing.continuous_toPerfectClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.continuous_toPerfectClasses

#check @TopComb.LieBurnsideRing.surjective_toPerfectClasses
/--
info: 'TopComb.LieBurnsideRing.surjective_toPerfectClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.surjective_toPerfectClasses

#check @TopComb.LieBurnsideRing.connectedComponents_primeAt
/--
info: 'TopComb.LieBurnsideRing.connectedComponents_primeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.connectedComponents_primeAt

#check @TopComb.LieBurnsideRing.connectedComponents_solvableResidual
/--
info: 'TopComb.LieBurnsideRing.connectedComponents_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.connectedComponents_solvableResidual

#check @TopComb.LieBurnsideRing.componentsMap
/--
info: 'TopComb.LieBurnsideRing.componentsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentsMap

#check @TopComb.LieBurnsideRing.componentsMap_mk
/--
info: 'TopComb.LieBurnsideRing.componentsMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentsMap_mk

#check @TopComb.LieBurnsideRing.componentsMap_unique
/--
info: 'TopComb.LieBurnsideRing.componentsMap_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentsMap_unique

#check @TopComb.LieBurnsideRing.bijective_componentsMap
/--
info: 'TopComb.LieBurnsideRing.bijective_componentsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.bijective_componentsMap

#check @TopComb.LieBurnsideRing.componentsHomeomorph
/--
info: 'TopComb.LieBurnsideRing.componentsHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentsHomeomorph

#check @TopComb.LieBurnsideRing.componentsHomeomorph_mk
/--
info: 'TopComb.LieBurnsideRing.componentsHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentsHomeomorph_mk

#check @TopComb.lieCongruenceCoeff
/--
info: 'TopComb.lieCongruenceCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieCongruenceCoeff

#check @TopComb.lieCongruenceCoeff_self
/--
info: 'TopComb.lieCongruenceCoeff_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lieCongruenceCoeff_self

#check @TopComb.exists_of_lieCongruenceCoeff_ne_zero
/--
info: 'TopComb.exists_of_lieCongruenceCoeff_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_lieCongruenceCoeff_ne_zero

#check @TopComb.weylSpanClass
/--
info: 'TopComb.weylSpanClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSpanClass

#check @TopComb.finsum_lieCongruenceCoeff
/--
info: 'TopComb.finsum_lieCongruenceCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_lieCongruenceCoeff

#check @TopComb.finsum_lieCongruenceCoeff_eq_self
/--
info: 'TopComb.finsum_lieCongruenceCoeff_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_lieCongruenceCoeff_eq_self

#check @TopComb.LieCongruences
/--
info: 'TopComb.LieCongruences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieCongruences

#check @TopComb.LieBurnsideRing.lieCongruences_ghost
/--
info: 'TopComb.LieBurnsideRing.lieCongruences_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.lieCongruences_ghost

#check @TopComb.LieBurnsideRing.mem_range_ghost_iff
/--
info: 'TopComb.LieBurnsideRing.mem_range_ghost_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mem_range_ghost_iff

#check @TopComb.restrictFiniteWeyl
/--
info: 'TopComb.restrictFiniteWeyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictFiniteWeyl

#check @TopComb.mem_burnsideSubring_iff
/--
info: 'TopComb.mem_burnsideSubring_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_burnsideSubring_iff

#check @TopComb.isFiniteDimRealLieGroup_of_finite
/--
info: 'TopComb.isFiniteDimRealLieGroup_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteDimRealLieGroup_of_finite

#check @TopComb.LieBurnsideRing.discreteTopology_subgroupClassSpace
/--
info: 'TopComb.LieBurnsideRing.discreteTopology_subgroupClassSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.discreteTopology_subgroupClassSpace

#check @TopComb.LieBurnsideRing.finiteMarks
/--
info: 'TopComb.LieBurnsideRing.finiteMarks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteMarks

#check @TopComb.LieBurnsideRing.finiteMarks_apply
/--
info: 'TopComb.LieBurnsideRing.finiteMarks_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteMarks_apply

#check @TopComb.LieBurnsideRing.finiteMarks_injective
/--
info: 'TopComb.LieBurnsideRing.finiteMarks_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteMarks_injective

#check @TopComb.LieBurnsideRing.finiteMarks_classOf_quotient
/--
info: 'TopComb.LieBurnsideRing.finiteMarks_classOf_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteMarks_classOf_quotient

#check @TopComb.LieBurnsideRing.finiteMarks_mem
/--
info: 'TopComb.LieBurnsideRing.finiteMarks_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteMarks_mem

#check @TopComb.LieBurnsideRing.range_finiteMarks
/--
info: 'TopComb.LieBurnsideRing.range_finiteMarks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.range_finiteMarks

#check @TopComb.LieBurnsideRing.finiteEquiv
/--
info: 'TopComb.LieBurnsideRing.finiteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteEquiv

#check @TopComb.LieBurnsideRing.mark_finiteEquiv
/--
info: 'TopComb.LieBurnsideRing.mark_finiteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_finiteEquiv

#check @TopComb.LieBurnsideRing.finiteEquiv_classOf_quotient
/--
info: 'TopComb.LieBurnsideRing.finiteEquiv_classOf_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finiteEquiv_classOf_quotient

#check @TopComb.SubgroupClassSpace.rep
/--
info: 'TopComb.SubgroupClassSpace.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.rep

#check @TopComb.SubgroupClassSpace.mk_rep
/--
info: 'TopComb.SubgroupClassSpace.mk_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.mk_rep

#check @TopComb.linearCombination_apply_of_maximal
/--
info: 'TopComb.linearCombination_apply_of_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearCombination_apply_of_maximal

#check @TopComb.exists_maximal_support
/--
info: 'TopComb.exists_maximal_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_maximal_support

#check @TopComb.linearIndependent_of_triangular
/--
info: 'TopComb.linearIndependent_of_triangular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_of_triangular

#check @TopComb.mem_span_of_triangular
/--
info: 'TopComb.mem_span_of_triangular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_span_of_triangular

#check @TopComb.ghostBasisOf
/--
info: 'TopComb.ghostBasisOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ghostBasisOf

#check @TopComb.ghostBasisOf_apply
/--
info: 'TopComb.ghostBasisOf_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ghostBasisOf_apply

#check @TopComb.mem_fixedSubMulAction_mk_iff
/--
info: 'TopComb.mem_fixedSubMulAction_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedSubMulAction_mk_iff

#check @TopComb.card_fixedSubMulAction_quotient_self
/--
info: 'TopComb.card_fixedSubMulAction_quotient_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_fixedSubMulAction_quotient_self

#check @TopComb.card_normalizerQuotient_dvd
/--
info: 'TopComb.card_normalizerQuotient_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_normalizerQuotient_dvd

#check @TopComb.le_of_fixedEulerChar_quotient_ne_zero
/--
info: 'TopComb.le_of_fixedEulerChar_quotient_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_of_fixedEulerChar_quotient_ne_zero

#check @TopComb.fixedEulerChar_quotient_self
/--
info: 'TopComb.fixedEulerChar_quotient_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_quotient_self

#check @TopComb.card_dvd_fixedEulerChar_quotient
/--
info: 'TopComb.card_dvd_fixedEulerChar_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_fixedEulerChar_quotient

#check @TopComb.LieBurnsideRing.orbit
/--
info: 'TopComb.LieBurnsideRing.orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit

#check @TopComb.LieBurnsideRing.mark_orbit
/--
info: 'TopComb.LieBurnsideRing.mark_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_orbit

#check @TopComb.LieBurnsideRing.orbit_eq_zero
/--
info: 'TopComb.LieBurnsideRing.orbit_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_eq_zero

#check @TopComb.LieBurnsideRing.orbit_smul
/--
info: 'TopComb.LieBurnsideRing.orbit_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.orbit_smul

#check @TopComb.LieBurnsideRing.ghost
/--
info: 'TopComb.LieBurnsideRing.ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghost

#check @TopComb.LieBurnsideRing.ghost_apply
/--
info: 'TopComb.LieBurnsideRing.ghost_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghost_apply

#check @TopComb.LieBurnsideRing.apply_eq_of_torus
/--
info: 'TopComb.LieBurnsideRing.apply_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.apply_eq_of_torus

#check @TopComb.LieBurnsideRing.ghost_injective
/--
info: 'TopComb.LieBurnsideRing.ghost_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghost_injective

#check @TopComb.LieBurnsideRing.finite_normalizerQuotient_rep
/--
info: 'TopComb.LieBurnsideRing.finite_normalizerQuotient_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.finite_normalizerQuotient_rep

#check @TopComb.LieBurnsideRing.ghostVector
/--
info: 'TopComb.LieBurnsideRing.ghostVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostVector

#check @TopComb.LieBurnsideRing.ghost_orbit
/--
info: 'TopComb.LieBurnsideRing.ghost_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghost_orbit

#check @TopComb.LieBurnsideRing.card_smul_ghostVector
/--
info: 'TopComb.LieBurnsideRing.card_smul_ghostVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.card_smul_ghostVector

#check @TopComb.LieBurnsideRing.ghostVector_self
/--
info: 'TopComb.LieBurnsideRing.ghostVector_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostVector_self

#check @TopComb.LieBurnsideRing.le_of_ghostVector_ne_zero
/--
info: 'TopComb.LieBurnsideRing.le_of_ghostVector_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.le_of_ghostVector_ne_zero

#check @TopComb.LieBurnsideRing.ghostBasis
/--
info: 'TopComb.LieBurnsideRing.ghostBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostBasis

#check @TopComb.LieBurnsideRing.ghostBasis_apply
/--
info: 'TopComb.LieBurnsideRing.ghostBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ghostBasis_apply

#check @TopComb.LieBurnsideRing.linearIndependent_orbit
/--
info: 'TopComb.LieBurnsideRing.linearIndependent_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.linearIndependent_orbit

#check @TopComb.LieBurnsideRing.of_eq_finsum
/--
info: 'TopComb.LieBurnsideRing.of_eq_finsum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of_eq_finsum

#check @TopComb.LieBurnsideRing.basis
/--
info: 'TopComb.LieBurnsideRing.basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.basis

#check @TopComb.LieBurnsideRing.basis_apply
/--
info: 'TopComb.LieBurnsideRing.basis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.basis_apply

#check @TopComb.SubgroupSpace.solvableResidual_eq_of_commutator_le
/--
info: 'TopComb.SubgroupSpace.solvableResidual_eq_of_commutator_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.solvableResidual_eq_of_commutator_le

#check @TopComb.IsTorusExtension.solvableResidual_eq
/--
info: 'TopComb.IsTorusExtension.solvableResidual_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.solvableResidual_eq

#check @TopComb.SubgroupSpace.solvableResidual_weylSpan
/--
info: 'TopComb.SubgroupSpace.solvableResidual_weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.solvableResidual_weylSpan

#check @TopComb.SubgroupSpace.trivialSubgroup
/--
info: 'TopComb.SubgroupSpace.trivialSubgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.trivialSubgroup

#check @TopComb.SubgroupClassSpace.solvableResidual_solvableResidual
/--
info: 'TopComb.SubgroupClassSpace.solvableResidual_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupClassSpace.solvableResidual_solvableResidual

#check @TopComb.LieBurnsideRing.modEq_of_prime
/--
info: 'TopComb.LieBurnsideRing.modEq_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.modEq_of_prime

#check @TopComb.isIdempotentElem_iff_forall_eq
/--
info: 'TopComb.isIdempotentElem_iff_forall_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIdempotentElem_iff_forall_eq

#check @TopComb.mem_burnsideSubring_iff_of_isIdempotentElem
/--
info: 'TopComb.mem_burnsideSubring_iff_of_isIdempotentElem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_burnsideSubring_iff_of_isIdempotentElem

#check @TopComb.LieBurnsideRing.idempotentOf
/--
info: 'TopComb.LieBurnsideRing.idempotentOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.idempotentOf

#check @TopComb.LieBurnsideRing.mark_idempotentOf_eq_one
/--
info: 'TopComb.LieBurnsideRing.mark_idempotentOf_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_idempotentOf_eq_one

#check @TopComb.LieBurnsideRing.mark_idempotentOf_eq_zero
/--
info: 'TopComb.LieBurnsideRing.mark_idempotentOf_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_idempotentOf_eq_zero

#check @TopComb.LieBurnsideRing.isIdempotentElem_idempotentOf
/--
info: 'TopComb.LieBurnsideRing.isIdempotentElem_idempotentOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIdempotentElem_idempotentOf

#check @TopComb.LieBurnsideRing.exists_isIdempotentElem
/--
info: 'TopComb.LieBurnsideRing.exists_isIdempotentElem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_isIdempotentElem

#check @TopComb.solvableResidual_eq_bot_iff
/--
info: 'TopComb.solvableResidual_eq_bot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.solvableResidual_eq_bot_iff

#check @TopComb.isSolvable_iff_forall_isIdempotentElem
/--
info: 'TopComb.isSolvable_iff_forall_isIdempotentElem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSolvable_iff_forall_isIdempotentElem

#check @TopComb.LocallyConstantSpectrum.pointPrimeAt
/--
info: 'TopComb.LocallyConstantSpectrum.pointPrimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.pointPrimeAt

#check @TopComb.LocallyConstantSpectrum.mem_pointPrimeAt
/--
info: 'TopComb.LocallyConstantSpectrum.mem_pointPrimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.mem_pointPrimeAt

#check @TopComb.LocallyConstantSpectrum.charFn_mul_sub_const
/--
info: 'TopComb.LocallyConstantSpectrum.charFn_mul_sub_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.charFn_mul_sub_const

#check @TopComb.LocallyConstantSpectrum.exists_eq_pointPrimeAt
/--
info: 'TopComb.LocallyConstantSpectrum.exists_eq_pointPrimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.exists_eq_pointPrimeAt

#check @TopComb.LocallyConstantSpectrum.continuous_pointPrimeAt
/--
info: 'TopComb.LocallyConstantSpectrum.continuous_pointPrimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.continuous_pointPrimeAt

#check @TopComb.LocallyConstantSpectrum.pointPrimeAt_injective
/--
info: 'TopComb.LocallyConstantSpectrum.pointPrimeAt_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.pointPrimeAt_injective

#check @TopComb.LocallyConstantSpectrum.isOpenMap_pointPrimeAt
/--
info: 'TopComb.LocallyConstantSpectrum.isOpenMap_pointPrimeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.isOpenMap_pointPrimeAt

#check @TopComb.LocallyConstantSpectrum.pointPrimeAtHomeomorph
/--
info: 'TopComb.LocallyConstantSpectrum.pointPrimeAtHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.pointPrimeAtHomeomorph

#check @TopComb.LocallyConstantSpectrum.pointPrimeAtHomeomorph_apply
/--
info: 'TopComb.LocallyConstantSpectrum.pointPrimeAtHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.pointPrimeAtHomeomorph_apply

#check @TopComb.LocallyConstantSpectrum.isIntegral_subtype
/--
info: 'TopComb.LocallyConstantSpectrum.isIntegral_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocallyConstantSpectrum.isIntegral_subtype

#check @TopComb.fixedEulerChar
/--
info: 'TopComb.fixedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar

#check @TopComb.fixedSubMulActionCongr
/--
info: 'TopComb.fixedSubMulActionCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubMulActionCongr

#check @TopComb.fixedEulerChar_congr
/--
info: 'TopComb.fixedEulerChar_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_congr

#check @TopComb.fixedEulerChar_eq_of_fixedPoints_eq
/--
info: 'TopComb.fixedEulerChar_eq_of_fixedPoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_eq_of_fixedPoints_eq

#check @TopComb.fixedEulerChar_of_isEmpty
/--
info: 'TopComb.fixedEulerChar_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_of_isEmpty

#check @TopComb.fixedEulerChar_conj
/--
info: 'TopComb.fixedEulerChar_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_conj

#check @TopComb.fixedEulerChar_eq_card
/--
info: 'TopComb.fixedEulerChar_eq_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_eq_card

#check @TopComb.fixedEulerChar_prod
/--
info: 'TopComb.fixedEulerChar_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_prod

#check @TopComb.fixedOrbitEulerChar_prod_quotient
/--
info: 'TopComb.fixedOrbitEulerChar_prod_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitEulerChar_prod_quotient

#check @TopComb.EulerClassGroup.fixedHom
/--
info: 'TopComb.EulerClassGroup.fixedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedHom

#check @TopComb.EulerClassGroup.fixedHom_ofComplex
/--
info: 'TopComb.EulerClassGroup.fixedHom_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedHom_ofComplex

#check @TopComb.EulerClassGroup.fixedHom_orbit
/--
info: 'TopComb.EulerClassGroup.fixedHom_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.fixedHom_orbit

#check @TopComb.classEulerChar
/--
info: 'TopComb.classEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classEulerChar

#check @TopComb.classEulerChar_mk
/--
info: 'TopComb.classEulerChar_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classEulerChar_mk

#check @TopComb.IsGENR.isLocallyConstant_fixedEulerChar
/--
info: 'TopComb.IsGENR.isLocallyConstant_fixedEulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isLocallyConstant_fixedEulerChar

#check @TopComb.quotientAction
/--
info: 'TopComb.quotientAction' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientAction

#check @TopComb.quotientAction_smul
/--
info: 'TopComb.quotientAction_smul' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientAction_smul

#check @TopComb.fixedPoints_quotientAction
/--
info: 'TopComb.fixedPoints_quotientAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_quotientAction

#check @TopComb.continuousSMul_quotientAction
/--
info: 'TopComb.continuousSMul_quotientAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_quotientAction

#check @TopComb.IsGENR.eulerChar_fixedPoints_of_torus
/--
info: 'TopComb.IsGENR.eulerChar_fixedPoints_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedPoints_of_torus

#check @TopComb.IsGENR.eulerChar_fixedPoints_modEq_of_prime
/--
info: 'TopComb.IsGENR.eulerChar_fixedPoints_modEq_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedPoints_modEq_of_prime

#check @TopComb.IsTorusExtension
/--
info: 'TopComb.IsTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension

#check @TopComb.IsPrimeExtension
/--
info: 'TopComb.IsPrimeExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrimeExtension

#check @TopComb.IsTorusExtension.le_normalizer
/--
info: 'TopComb.IsTorusExtension.le_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.le_normalizer

#check @TopComb.isTorusExtension_iff
/--
info: 'TopComb.isTorusExtension_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTorusExtension_iff

#check @TopComb.IsGENR.exists_action_fixedPoints
/--
info: 'TopComb.IsGENR.exists_action_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.exists_action_fixedPoints

#check @TopComb.IsGENR.fixedEulerChar_eq_of_torus
/--
info: 'TopComb.IsGENR.fixedEulerChar_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedEulerChar_eq_of_torus

#check @TopComb.IsGENR.fixedEulerChar_modEq_of_prime
/--
info: 'TopComb.IsGENR.fixedEulerChar_modEq_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.fixedEulerChar_modEq_of_prime

#check @TopComb.fixedEulerChar_sum
/--
info: 'TopComb.fixedEulerChar_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_sum

#check @TopComb.LieBurnsideRing.of_sum
/--
info: 'TopComb.LieBurnsideRing.of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of_sum

#check @TopComb.LieBurnsideRing.of_eq_mul
/--
info: 'TopComb.LieBurnsideRing.of_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of_eq_mul

#check @TopComb.LieBurnsideRing.of_trivial
/--
info: 'TopComb.LieBurnsideRing.of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of_trivial

#check @TopComb.eq_zero_of_forall_sum_eq_zero
/--
info: 'TopComb.eq_zero_of_forall_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_forall_sum_eq_zero

#check @TopComb.fixedWeylSpanEquiv
/--
info: 'TopComb.fixedWeylSpanEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedWeylSpanEquiv

#check @TopComb.finsum_fixedEulerChar_weylSpan
/--
info: 'TopComb.finsum_fixedEulerChar_weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_fixedEulerChar_weylSpan

#check @TopComb.finite_fixedSubMulAction_quotient
/--
info: 'TopComb.finite_fixedSubMulAction_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_fixedSubMulAction_quotient

#check @TopComb.CompactGENR.marks
/--
info: 'TopComb.CompactGENR.marks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.marks

#check @TopComb.CompactGENR.marks_mk
/--
info: 'TopComb.CompactGENR.marks_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.marks_mk

#check @TopComb.CompactGENR.marks_eq_of_torus
/--
info: 'TopComb.CompactGENR.marks_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.marks_eq_of_torus

#check @TopComb.finiteFixedOrbits_of_fact
/--
info: 'TopComb.finiteFixedOrbits_of_fact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteFixedOrbits_of_fact

#check @TopComb.EulerClassGroup.marksHom
/--
info: 'TopComb.EulerClassGroup.marksHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom

#check @TopComb.EulerClassGroup.marksHom_mk
/--
info: 'TopComb.EulerClassGroup.marksHom_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_mk

#check @TopComb.EulerClassGroup.marksHom_ofComplex
/--
info: 'TopComb.EulerClassGroup.marksHom_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_ofComplex

#check @TopComb.EulerClassGroup.marksHom_orbit
/--
info: 'TopComb.EulerClassGroup.marksHom_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_orbit

#check @TopComb.EulerClassGroup.marksHom_eq_of_torus
/--
info: 'TopComb.EulerClassGroup.marksHom_eq_of_torus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_eq_of_torus

#check @TopComb.EulerClassGroup.orbit_induction
/--
info: 'TopComb.EulerClassGroup.orbit_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.orbit_induction

#check @TopComb.EulerClassGroup.finsum_marksHom_weylSpan
/--
info: 'TopComb.EulerClassGroup.finsum_marksHom_weylSpan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.finsum_marksHom_weylSpan

#check @TopComb.EulerClassGroup.marksHom_of_eq_marks
/--
info: 'TopComb.EulerClassGroup.marksHom_of_eq_marks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.marksHom_of_eq_marks

#check @TopComb.CompactGENR.marks_prod
/--
info: 'TopComb.CompactGENR.marks_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.marks_prod

#check @TopComb.EulerClassGroup.mul_mem_range_marksHom
/--
info: 'TopComb.EulerClassGroup.mul_mem_range_marksHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EulerClassGroup.mul_mem_range_marksHom

#check @TopComb.burnsideSubring
/--
info: 'TopComb.burnsideSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideSubring

#check @TopComb.LieBurnsideRing
/--
info: 'TopComb.LieBurnsideRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing

#check @TopComb.LieBurnsideRing.of
/--
info: 'TopComb.LieBurnsideRing.of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of

#check @TopComb.LieBurnsideRing.coe_of
/--
info: 'TopComb.LieBurnsideRing.coe_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.coe_of

#check @TopComb.LieBurnsideRing.mark
/--
info: 'TopComb.LieBurnsideRing.mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark

#check @TopComb.LieBurnsideRing.mark_apply
/--
info: 'TopComb.LieBurnsideRing.mark_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_apply

#check @TopComb.LieBurnsideRing.mark_of
/--
info: 'TopComb.LieBurnsideRing.mark_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_of

#check @TopComb.LieBurnsideRing.ext_mark
/--
info: 'TopComb.LieBurnsideRing.ext_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ext_mark

#check @TopComb.LieBurnsideRing.of_eq_of_iff
/--
info: 'TopComb.LieBurnsideRing.of_eq_of_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of_eq_of_iff

#check @TopComb.LieBurnsideRing.of_surjective
/--
info: 'TopComb.LieBurnsideRing.of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.of_surjective

#check @TopComb.LieBurnsideRing.mark_smul
/--
info: 'TopComb.LieBurnsideRing.mark_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_smul

#check @TopComb.IsSolvableChainRelation
/--
info: 'TopComb.IsSolvableChainRelation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSolvableChainRelation

#check @TopComb.exists_isPrimeExtension
/--
info: 'TopComb.exists_isPrimeExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPrimeExtension

#check @TopComb.isClosed_of_relIndex_ne_zero
/--
info: 'TopComb.isClosed_of_relIndex_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_of_relIndex_ne_zero

#check @TopComb.IsSolvableChainRelation.of_finite
/--
info: 'TopComb.IsSolvableChainRelation.of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSolvableChainRelation.of_finite

#check @TopComb.IsSolvableChainRelation.of_commutator_le
/--
info: 'TopComb.IsSolvableChainRelation.of_commutator_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSolvableChainRelation.of_commutator_le

#check @TopComb.IsSolvableChainRelation.solvableResidual
/--
info: 'TopComb.IsSolvableChainRelation.solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSolvableChainRelation.solvableResidual
