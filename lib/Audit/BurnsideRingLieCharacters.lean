module

import TopComb.BurnsideRingLie.Characters.CyclicCharacters
import TopComb.BurnsideRingLie.Characters.EulerCharacter
import TopComb.BurnsideRingLie.Characters.EulerIsomorphism
import TopComb.BurnsideRingLie.Characters.FixedRepresentations
import TopComb.BurnsideRingLie.Characters.IndecomposableIdempotents
import TopComb.BurnsideRingLie.Characters.SphereUnits
import TopComb.BurnsideRingLie.Characters.TopologicallyCyclic

/-! The equivariant Euler characteristic, the units defined by unit spheres and the indecomposable
idempotents of the Burnside ring of a compact Lie group; tom Dieck, *Transformation Groups*,
Sections IV.2 and IV.7. Each `#print axioms` is guarded to list at most Lean's three standard
axioms. -/

#check @TopComb.inflation_injective
/--
info: 'TopComb.inflation_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflation_injective

#check @TopComb.inflation_of
/--
info: 'TopComb.inflation_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflation_of

#check @TopComb.contRepRingRes_inflation
/--
info: 'TopComb.contRepRingRes_inflation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepRingRes_inflation

#check @TopComb.SubgroupSpace.closedCyclic
/--
info: 'TopComb.SubgroupSpace.closedCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.closedCyclic

#check @TopComb.SubgroupSpace.toSubgroup_closedCyclic
/--
info: 'TopComb.SubgroupSpace.toSubgroup_closedCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup_closedCyclic

#check @TopComb.SubgroupSpace.toSubgroup_closedCyclic_of_discrete
/--
info: 'TopComb.SubgroupSpace.toSubgroup_closedCyclic_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup_closedCyclic_of_discrete

#check @TopComb.SubgroupSpace.map_closedCyclic
/--
info: 'TopComb.SubgroupSpace.map_closedCyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.map_closedCyclic

#check @TopComb.locallyPathConnectedSpace_of_fact
/--
info: 'TopComb.locallyPathConnectedSpace_of_fact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyPathConnectedSpace_of_fact

#check @TopComb.LieBurnsideRing.mark_closedCyclic_ofGENR
/--
info: 'TopComb.LieBurnsideRing.mark_closedCyclic_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_closedCyclic_ofGENR

#check @TopComb.LieBurnsideRing.exists_character_eq_mark
/--
info: 'TopComb.LieBurnsideRing.exists_character_eq_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_character_eq_mark

#check @TopComb.LieBurnsideRing.componentEulerCharacter
/--
info: 'TopComb.LieBurnsideRing.componentEulerCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentEulerCharacter

#check @TopComb.LieBurnsideRing.character_componentEulerCharacter
/--
info: 'TopComb.LieBurnsideRing.character_componentEulerCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.character_componentEulerCharacter

#check @TopComb.LieBurnsideRing.componentEulerCharacter_eq_iff
/--
info: 'TopComb.LieBurnsideRing.componentEulerCharacter_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentEulerCharacter_eq_iff

#check @TopComb.LieBurnsideRing.componentEulerCharacter_ofGENR
/--
info: 'TopComb.LieBurnsideRing.componentEulerCharacter_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentEulerCharacter_ofGENR

#check @TopComb.LieBurnsideRing.componentEulerCharacter_eq_zero_iff
/--
info: 'TopComb.LieBurnsideRing.componentEulerCharacter_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentEulerCharacter_eq_zero_iff

#check @TopComb.LieBurnsideRing.connectedComponentOfOne_le_comap
/--
info: 'TopComb.LieBurnsideRing.connectedComponentOfOne_le_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.connectedComponentOfOne_le_comap

#check @TopComb.LieBurnsideRing.mark_closedCyclic_res
/--
info: 'TopComb.LieBurnsideRing.mark_closedCyclic_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_closedCyclic_res

#check @TopComb.LieBurnsideRing.componentEulerCharacter_res
/--
info: 'TopComb.LieBurnsideRing.componentEulerCharacter_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentEulerCharacter_res

#check @TopComb.LieBurnsideRing.eulerCharacter
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter

#check @TopComb.LieBurnsideRing.eulerCharacter_eq_inflation
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_eq_inflation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_eq_inflation

#check @TopComb.LieBurnsideRing.eulerCharacter_ofGENR
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_ofGENR

#check @TopComb.LieBurnsideRing.eulerCharacter_of
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_of

#check @TopComb.LieBurnsideRing.character_eulerCharacter
/--
info: 'TopComb.LieBurnsideRing.character_eulerCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.character_eulerCharacter

#check @TopComb.LieBurnsideRing.eulerCharacter_eq_zero_iff
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_eq_zero_iff

#check @TopComb.LieBurnsideRing.eulerCharacter_res
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_res

#check @TopComb.LieBurnsideRing.eulerCharacter_finiteEquiv
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_finiteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_finiteEquiv

#check @TopComb.exists_orthogonal_representation
/--
info: 'TopComb.exists_orthogonal_representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_representation

#check @TopComb.CompactGENR.unitSphere
/--
info: 'TopComb.CompactGENR.unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.unitSphere

#check @TopComb.CompactGENR.fixedEulerChar_unitSphere
/--
info: 'TopComb.CompactGENR.fixedEulerChar_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactGENR.fixedEulerChar_unitSphere

#check @TopComb.LieBurnsideRing.exists_mark_eq_neg_one_pow
/--
info: 'TopComb.LieBurnsideRing.exists_mark_eq_neg_one_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_mark_eq_neg_one_pow

#check @TopComb.LieBurnsideRing.representationUnit
/--
info: 'TopComb.LieBurnsideRing.representationUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnit

#check @TopComb.LieBurnsideRing.mark_representationUnit
/--
info: 'TopComb.LieBurnsideRing.mark_representationUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_representationUnit

#check @TopComb.LieBurnsideRing.representationUnit_unique
/--
info: 'TopComb.LieBurnsideRing.representationUnit_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnit_unique

#check @TopComb.LieBurnsideRing.representationUnit_eq_one_sub
/--
info: 'TopComb.LieBurnsideRing.representationUnit_eq_one_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnit_eq_one_sub

#check @TopComb.LieBurnsideRing.representationUnit_sq
/--
info: 'TopComb.LieBurnsideRing.representationUnit_sq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnit_sq

#check @TopComb.LieBurnsideRing.representationUnit_congr
/--
info: 'TopComb.LieBurnsideRing.representationUnit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnit_congr

#check @TopComb.LieBurnsideRing.representationUnit_eq_mul
/--
info: 'TopComb.LieBurnsideRing.representationUnit_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnit_eq_mul

#check @TopComb.LieBurnsideRing.representationUnits
/--
info: 'TopComb.LieBurnsideRing.representationUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.representationUnits

#check @TopComb.LieBurnsideRing.coe_representationUnits
/--
info: 'TopComb.LieBurnsideRing.coe_representationUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.coe_representationUnits

#check @TopComb.LieBurnsideRing.unitInvariant
/--
info: 'TopComb.LieBurnsideRing.unitInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.unitInvariant

#check @TopComb.LieBurnsideRing.unitHom
/--
info: 'TopComb.LieBurnsideRing.unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.unitHom

#check @TopComb.LieBurnsideRing.unitHom_of
/--
info: 'TopComb.LieBurnsideRing.unitHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.unitHom_of

#check @TopComb.LieBurnsideRing.unitHom_unique
/--
info: 'TopComb.LieBurnsideRing.unitHom_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.unitHom_unique

#check @TopComb.LieBurnsideRing.mark_unitHom
/--
info: 'TopComb.LieBurnsideRing.mark_unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_unitHom

#check @TopComb.invariantSubspace
/--
info: 'TopComb.invariantSubspace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantSubspace

#check @TopComb.mem_invariantSubspace
/--
info: 'TopComb.mem_invariantSubspace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_invariantSubspace

#check @TopComb.apply_mem_invariantSubspace
/--
info: 'TopComb.apply_mem_invariantSubspace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_mem_invariantSubspace

#check @TopComb.weylRepresentation
/--
info: 'TopComb.weylRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylRepresentation

#check @TopComb.coe_weylRepresentation_mk
/--
info: 'TopComb.coe_weylRepresentation_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_weylRepresentation_mk

#check @TopComb.isContinuous_weylRepresentation
/--
info: 'TopComb.isContinuous_weylRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuous_weylRepresentation

#check @TopComb.hom_mem_invariantSubspace
/--
info: 'TopComb.hom_mem_invariantSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hom_mem_invariantSubspace

#check @TopComb.fixedHom
/--
info: 'TopComb.fixedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedHom

#check @TopComb.contFixed
/--
info: 'TopComb.contFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contFixed

#check @TopComb.fixedRepHom
/--
info: 'TopComb.fixedRepHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedRepHom

#check @TopComb.fixedRepHom_of
/--
info: 'TopComb.fixedRepHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedRepHom_of

#check @TopComb.fixedRepHom_one
/--
info: 'TopComb.fixedRepHom_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedRepHom_one

#check @TopComb.fixedRepHom_intCast
/--
info: 'TopComb.fixedRepHom_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedRepHom_intCast

#check @TopComb.rank_fixedRepHom_inflation
/--
info: 'TopComb.rank_fixedRepHom_inflation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rank_fixedRepHom_inflation

#check @TopComb.SubgroupSpace.toSubgroup_closedCyclic_one
/--
info: 'TopComb.SubgroupSpace.toSubgroup_closedCyclic_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupSpace.toSubgroup_closedCyclic_one

#check @TopComb.LieBurnsideRing.rank_eulerCharacter_weylFixed
/--
info: 'TopComb.LieBurnsideRing.rank_eulerCharacter_weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rank_eulerCharacter_weylFixed

#check @TopComb.LieBurnsideRing.rank_fixedRepHom_eulerCharacter
/--
info: 'TopComb.LieBurnsideRing.rank_fixedRepHom_eulerCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rank_fixedRepHom_eulerCharacter

#check @TopComb.smul_eq_of_mem_connectedComponentOfOne
/--
info: 'TopComb.smul_eq_of_mem_connectedComponentOfOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_mem_connectedComponentOfOne

#check @TopComb.LieBurnsideRing.rank_fixedRepHom_eulerCharacter_of_finite
/--
info: 'TopComb.LieBurnsideRing.rank_fixedRepHom_eulerCharacter_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.rank_fixedRepHom_eulerCharacter_of_finite

#check @TopComb.LieBurnsideRing.eulerCharacter_eq_intCast
/--
info: 'TopComb.LieBurnsideRing.eulerCharacter_eq_intCast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.eulerCharacter_eq_intCast

#check @TopComb.LieBurnsideRing.fixedRepHom_eulerCharacter_orbit_ne
/--
info: 'TopComb.LieBurnsideRing.fixedRepHom_eulerCharacter_orbit_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.fixedRepHom_eulerCharacter_orbit_ne

#check @TopComb.LieBurnsideRing.fixedRepHom_eulerCharacter_iff
/--
info: 'TopComb.LieBurnsideRing.fixedRepHom_eulerCharacter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.fixedRepHom_eulerCharacter_iff

#check @TopComb.IsTopologicallyCyclic
/--
info: 'TopComb.IsTopologicallyCyclic' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicallyCyclic

#check @TopComb.dense_zpowers_iff
/--
info: 'TopComb.dense_zpowers_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_zpowers_iff

#check @TopComb.isTopologicallyCyclic_iff
/--
info: 'TopComb.isTopologicallyCyclic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_iff

#check @TopComb.IsTopologicallyCyclic.of_surjective
/--
info: 'TopComb.IsTopologicallyCyclic.of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicallyCyclic.of_surjective

#check @ContinuousMulEquiv.isTopologicallyCyclic_iff
/--
info: 'ContinuousMulEquiv.isTopologicallyCyclic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousMulEquiv.isTopologicallyCyclic_iff

#check @TopComb.isTopologicallyCyclic_subgroup_iff
/--
info: 'TopComb.isTopologicallyCyclic_subgroup_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_subgroup_iff

#check @TopComb.IsTopologicallyCyclic.mul_comm
/--
info: 'TopComb.IsTopologicallyCyclic.mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicallyCyclic.mul_comm

#check @TopComb.isTopologicallyCyclic_of_divisible
/--
info: 'TopComb.isTopologicallyCyclic_of_divisible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_of_divisible

#check @TopComb.isTopologicallyCyclic_pi_circle_prod
/--
info: 'TopComb.isTopologicallyCyclic_pi_circle_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_pi_circle_prod

#check @TopComb.isTorus_connectedComponentOfOne_of_comm
/--
info: 'TopComb.isTorus_connectedComponentOfOne_of_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTorus_connectedComponentOfOne_of_comm

#check @TauCeti.Lie.IsTorus.exists_pow_eq
/--
info: 'TauCeti.Lie.IsTorus.exists_pow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.Lie.IsTorus.exists_pow_eq

#check @TauCeti.Lie.IsTorus.exists_closedZpowers_eq_of_isFiniteDimRealLieGroup
/--
info: 'TauCeti.Lie.IsTorus.exists_closedZpowers_eq_of_isFiniteDimRealLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TauCeti.Lie.IsTorus.exists_closedZpowers_eq_of_isFiniteDimRealLieGroup

#check @TopComb.finite_components
/--
info: 'TopComb.finite_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_components

#check @TopComb.isTopologicallyCyclic_of_isCyclic_quotient
/--
info: 'TopComb.isTopologicallyCyclic_of_isCyclic_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_of_isCyclic_quotient

#check @TopComb.IsTopologicallyCyclic.isCyclic_quotient
/--
info: 'TopComb.IsTopologicallyCyclic.isCyclic_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicallyCyclic.isCyclic_quotient

#check @TopComb.isTopologicallyCyclic_iff_exists_continuousMulEquiv
/--
info: 'TopComb.isTopologicallyCyclic_iff_exists_continuousMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_iff_exists_continuousMulEquiv

#check @TopComb.isTopologicallyCyclic_of_ker
/--
info: 'TopComb.isTopologicallyCyclic_of_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isTopologicallyCyclic_of_ker

#check @TopComb.IsTorusExtension.exists_closedZpowers_eq
/--
info: 'TopComb.IsTorusExtension.exists_closedZpowers_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTorusExtension.exists_closedZpowers_eq

#check @TopComb.LieBurnsideRing.exists_isCartanSubgroup_mark_eq
/--
info: 'TopComb.LieBurnsideRing.exists_isCartanSubgroup_mark_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_isCartanSubgroup_mark_eq

#check @TopComb.LieBurnsideRing.exists_closedCyclic_eq
/--
info: 'TopComb.LieBurnsideRing.exists_closedCyclic_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_closedCyclic_eq

#check @TopComb.LieBurnsideRing.componentEulerCharacter_eq_zero_iff_cartan
/--
info: 'TopComb.LieBurnsideRing.componentEulerCharacter_eq_zero_iff_cartan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.componentEulerCharacter_eq_zero_iff_cartan

#check @TopComb.rootPowerSum
/--
info: 'TopComb.rootPowerSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootPowerSum

#check @TopComb.divisorFunction
/--
info: 'TopComb.divisorFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.divisorFunction

#check @TopComb.divisorFunctions
/--
info: 'TopComb.divisorFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.divisorFunctions

#check @TopComb.divisorFunction_mem
/--
info: 'TopComb.divisorFunction_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.divisorFunction_mem

#check @TopComb.divisorFunctions_mono
/--
info: 'TopComb.divisorFunctions_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.divisorFunctions_mono

#check @TopComb.rootPowerSum_mul
/--
info: 'TopComb.rootPowerSum_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootPowerSum_mul

#check @TopComb.rootPowerSum_one
/--
info: 'TopComb.rootPowerSum_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootPowerSum_one

#check @TopComb.rootPowerSum_X_pow_sub_one
/--
info: 'TopComb.rootPowerSum_X_pow_sub_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootPowerSum_X_pow_sub_one

#check @TopComb.rootPowerSum_cyclotomic_mem
/--
info: 'TopComb.rootPowerSum_cyclotomic_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootPowerSum_cyclotomic_mem

#check @TopComb.rootPowerSum_mem
/--
info: 'TopComb.rootPowerSum_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootPowerSum_mem

#check @TopComb.trace_pow_mem_divisorFunctions
/--
info: 'TopComb.trace_pow_mem_divisorFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trace_pow_mem_divisorFunctions

#check @TopComb.BurnsideRing.exists_mark_zpowers_pow
/--
info: 'TopComb.BurnsideRing.exists_mark_zpowers_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_mark_zpowers_pow

#check @TopComb.BurnsideRing.linearization_rat_surjective
/--
info: 'TopComb.BurnsideRing.linearization_rat_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.linearization_rat_surjective

#check @TopComb.IsTopologicallyCyclic.subgroup
/--
info: 'TopComb.IsTopologicallyCyclic.subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicallyCyclic.subgroup

#check @TopComb.connectedComponentOfOne_le_of_finite_quotient
/--
info: 'TopComb.connectedComponentOfOne_le_of_finite_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponentOfOne_le_of_finite_quotient

#check @TopComb.LieBurnsideRing.injective_componentEulerCharacter
/--
info: 'TopComb.LieBurnsideRing.injective_componentEulerCharacter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.injective_componentEulerCharacter

#check @TopComb.LieBurnsideRing.exists_componentEulerCharacter_eq_zero
/--
info: 'TopComb.LieBurnsideRing.exists_componentEulerCharacter_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_componentEulerCharacter_eq_zero

#check @TopComb.LieBurnsideRing.injective_componentEulerCharacter_iff
/--
info: 'TopComb.LieBurnsideRing.injective_componentEulerCharacter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.injective_componentEulerCharacter_iff

#check @TopComb.LieBurnsideRing.linearization_mem_range
/--
info: 'TopComb.LieBurnsideRing.linearization_mem_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.linearization_mem_range

#check @TopComb.LieBurnsideRing.surjective_componentEulerCharacter_rat
/--
info: 'TopComb.LieBurnsideRing.surjective_componentEulerCharacter_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.surjective_componentEulerCharacter_rat

#check @TopComb.LieBurnsideRing.bijective_componentEulerCharacter_iff
/--
info: 'TopComb.LieBurnsideRing.bijective_componentEulerCharacter_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.bijective_componentEulerCharacter_iff

#check @TopComb.isIndecomposableIdempotent_iff_isConnected
/--
info: 'TopComb.isIndecomposableIdempotent_iff_isConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIndecomposableIdempotent_iff_isConnected

#check @TopComb.isIndecomposableIdempotent_iff_exists_connectedComponent
/--
info: 'TopComb.isIndecomposableIdempotent_iff_exists_connectedComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIndecomposableIdempotent_iff_exists_connectedComponent

#check @TopComb.mk_mem_perfectClasses_iff
/--
info: 'TopComb.mk_mem_perfectClasses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_perfectClasses_iff

#check @TopComb.isOpen_singleton_perfectClasses_iff_nhds
/--
info: 'TopComb.isOpen_singleton_perfectClasses_iff_nhds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_singleton_perfectClasses_iff_nhds

#check @TopComb.isOpen_singleton_perfectClasses_iff
/--
info: 'TopComb.isOpen_singleton_perfectClasses_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_singleton_perfectClasses_iff

#check @TopComb.isOpen_singleton_perfectClasses_of_eventually_eq
/--
info: 'TopComb.isOpen_singleton_perfectClasses_of_eventually_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_singleton_perfectClasses_of_eventually_eq

#check @TopComb.exists_tendsto_smul_ne
/--
info: 'TopComb.exists_tendsto_smul_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tendsto_smul_ne

#check @TopComb.LieBurnsideRing.residualClass
/--
info: 'TopComb.LieBurnsideRing.residualClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.residualClass

#check @TopComb.LieBurnsideRing.coe_residualClass
/--
info: 'TopComb.LieBurnsideRing.coe_residualClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.coe_residualClass

#check @TopComb.LieBurnsideRing.residualClass_of_perfect
/--
info: 'TopComb.LieBurnsideRing.residualClass_of_perfect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.residualClass_of_perfect

#check @TopComb.LieBurnsideRing.exists_residualClass_eq
/--
info: 'TopComb.LieBurnsideRing.exists_residualClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_residualClass_eq

#check @TopComb.LieBurnsideRing.isClopen_residual_preimage
/--
info: 'TopComb.LieBurnsideRing.isClopen_residual_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isClopen_residual_preimage

#check @TopComb.LieBurnsideRing.clopenIdempotent
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent

#check @TopComb.LieBurnsideRing.residual_mem_preimage_iff
/--
info: 'TopComb.LieBurnsideRing.residual_mem_preimage_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.residual_mem_preimage_iff

#check @TopComb.LieBurnsideRing.mark_clopenIdempotent_of_mem
/--
info: 'TopComb.LieBurnsideRing.mark_clopenIdempotent_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_clopenIdempotent_of_mem

#check @TopComb.LieBurnsideRing.mark_clopenIdempotent_of_notMem
/--
info: 'TopComb.LieBurnsideRing.mark_clopenIdempotent_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_clopenIdempotent_of_notMem

#check @TopComb.LieBurnsideRing.mark_clopenIdempotent_eq_one_iff
/--
info: 'TopComb.LieBurnsideRing.mark_clopenIdempotent_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_clopenIdempotent_eq_one_iff

#check @TopComb.LieBurnsideRing.isIdempotentElem_clopenIdempotent
/--
info: 'TopComb.LieBurnsideRing.isIdempotentElem_clopenIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIdempotentElem_clopenIdempotent

#check @TopComb.LieBurnsideRing.mark_eq_zero_or_one
/--
info: 'TopComb.LieBurnsideRing.mark_eq_zero_or_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_eq_zero_or_one

#check @TopComb.LieBurnsideRing.mark_solvableResidual
/--
info: 'TopComb.LieBurnsideRing.mark_solvableResidual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_solvableResidual

#check @TopComb.LieBurnsideRing.ext_perfect
/--
info: 'TopComb.LieBurnsideRing.ext_perfect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.ext_perfect

#check @TopComb.LieBurnsideRing.clopenIdempotent_injective
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_injective

#check @TopComb.LieBurnsideRing.clopenIdempotent_inf
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_inf

#check @TopComb.LieBurnsideRing.clopenIdempotent_bot
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_bot

#check @TopComb.LieBurnsideRing.clopenIdempotent_top
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_top

#check @TopComb.LieBurnsideRing.exists_clopenIdempotent_eq
/--
info: 'TopComb.LieBurnsideRing.exists_clopenIdempotent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_clopenIdempotent_eq

#check @TopComb.LieBurnsideRing.idempotentsEquiv
/--
info: 'TopComb.LieBurnsideRing.idempotentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.idempotentsEquiv

#check @TopComb.LieBurnsideRing.coe_idempotentsEquiv
/--
info: 'TopComb.LieBurnsideRing.coe_idempotentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.coe_idempotentsEquiv

#check @TopComb.LieBurnsideRing.clopenIdempotent_mem_primeAt_iff
/--
info: 'TopComb.LieBurnsideRing.clopenIdempotent_mem_primeAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.clopenIdempotent_mem_primeAt_iff

#check @TopComb.LieBurnsideRing.coe_basicOpen_clopenIdempotent
/--
info: 'TopComb.LieBurnsideRing.coe_basicOpen_clopenIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.coe_basicOpen_clopenIdempotent

#check @TopComb.LieBurnsideRing.zeroLocus_clopenIdempotent
/--
info: 'TopComb.LieBurnsideRing.zeroLocus_clopenIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.zeroLocus_clopenIdempotent

#check @TopComb.LieBurnsideRing.exists_preimage_toPerfectClasses
/--
info: 'TopComb.LieBurnsideRing.exists_preimage_toPerfectClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_preimage_toPerfectClasses

#check @TopComb.LieBurnsideRing.isIndecomposableIdempotent_clopenIdempotent_iff
/--
info: 'TopComb.LieBurnsideRing.isIndecomposableIdempotent_clopenIdempotent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIndecomposableIdempotent_clopenIdempotent_iff

#check @TopComb.LieBurnsideRing.classIdempotent
/--
info: 'TopComb.LieBurnsideRing.classIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.classIdempotent

#check @TopComb.LieBurnsideRing.mark_classIdempotent_eq_one_iff
/--
info: 'TopComb.LieBurnsideRing.mark_classIdempotent_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_classIdempotent_eq_one_iff

#check @TopComb.LieBurnsideRing.mark_classIdempotent_of_ne
/--
info: 'TopComb.LieBurnsideRing.mark_classIdempotent_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.mark_classIdempotent_of_ne

#check @TopComb.LieBurnsideRing.isIndecomposableIdempotent_classIdempotent
/--
info: 'TopComb.LieBurnsideRing.isIndecomposableIdempotent_classIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIndecomposableIdempotent_classIdempotent

#check @TopComb.LieBurnsideRing.coe_basicOpen_classIdempotent
/--
info: 'TopComb.LieBurnsideRing.coe_basicOpen_classIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.coe_basicOpen_classIdempotent

#check @TopComb.LieBurnsideRing.exists_connectedComponent_eq
/--
info: 'TopComb.LieBurnsideRing.exists_connectedComponent_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.exists_connectedComponent_eq

#check @TopComb.LieBurnsideRing.bijective_classIdempotent
/--
info: 'TopComb.LieBurnsideRing.bijective_classIdempotent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.bijective_classIdempotent

#check @TopComb.LieBurnsideRing.bijective_classIdempotent_of_discrete
/--
info: 'TopComb.LieBurnsideRing.bijective_classIdempotent_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.bijective_classIdempotent_of_discrete

#check @TopComb.LieBurnsideRing.isIdempotentElem_ofGENR
/--
info: 'TopComb.LieBurnsideRing.isIdempotentElem_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LieBurnsideRing.isIdempotentElem_ofGENR
