module

import TopComb.EquivariantHomotopy.StableStemLie.BurnsideImage
import TopComb.EquivariantHomotopy.StableStemLie.BurnsideIso
import TopComb.EquivariantHomotopy.StableStemLie.DegreeCongruences
import TopComb.EquivariantHomotopy.StableStemLie.DegreeContinuity
import TopComb.EquivariantHomotopy.StableStemLie.DegreeHom
import TopComb.EquivariantHomotopy.StableStemLie.FiniteIndexDegrees
import TopComb.EquivariantHomotopy.StableStemLie.IndexClass
import TopComb.EquivariantHomotopy.StableStemLie.Injectivity
import TopComb.EquivariantHomotopy.StableStemLie.OperationDegrees
import TopComb.EquivariantHomotopy.StableStemLie.Operations
import TopComb.EquivariantHomotopy.StableStemLie.RetractionScale

/-! The isomorphism of the Burnside ring of a compact Lie group `G` with the ring `ω₀ᴳ` of stable
self-maps of `S⁰` over the continuous complex representations of `G`, the Lefschetz–Dold index of
compact `G`-ENRs, and the compatibility with restrictions, fixed point sets and multiplicative
inductions; tom Dieck, *Transformation Groups*, II.(8.4), Exercise 5 of II.(8.13), and the
isomorphisms `I_G` of IV §2, pp. 244–245. Each `#print axioms` is guarded to list only Lean's three
standard axioms. -/

#check @TopComb.stemClassFunction
/--
info: 'TopComb.stemClassFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassFunction

#check @TopComb.stemClassFunction_mk
/--
info: 'TopComb.stemClassFunction_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassFunction_mk

#check @TopComb.stemClassFunction_mem_burnsideSubring
/--
info: 'TopComb.stemClassFunction_mem_burnsideSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassFunction_mem_burnsideSubring

#check @TopComb.stemToBurnside
/--
info: 'TopComb.stemToBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside

#check @TopComb.mark_stemToBurnside
/--
info: 'TopComb.mark_stemToBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mark_stemToBurnside

#check @TopComb.fixedEulerChar_eq_of_gHomotopyEquivalent
/--
info: 'TopComb.fixedEulerChar_eq_of_gHomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedEulerChar_eq_of_gHomotopyEquivalent

#check @TopComb.stableStemLie_ext
/--
info: 'TopComb.stableStemLie_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableStemLie_ext

#check @TopComb.stemWeylDegrees
/--
info: 'TopComb.stemWeylDegrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemWeylDegrees

#check @TopComb.stemWeylDegrees_mk
/--
info: 'TopComb.stemWeylDegrees_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemWeylDegrees_mk

#check @TopComb.stemWeylDegrees_injective
/--
info: 'TopComb.stemWeylDegrees_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemWeylDegrees_injective

#check @TopComb.stemClassOver_eq_iff_degrees
/--
info: 'TopComb.stemClassOver_eq_iff_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClassOver_eq_iff_degrees

#check @TopComb.burnsideStemEquivLie
/--
info: 'TopComb.burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquivLie

#check @TopComb.stemToBurnside_burnsideStemEquivLie
/--
info: 'TopComb.stemToBurnside_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_burnsideStemEquivLie

#check @TopComb.burnsideStemEquivLie_stemToBurnside
/--
info: 'TopComb.burnsideStemEquivLie_stemToBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquivLie_stemToBurnside

#check @TopComb.stemDegreeOver_burnsideStemEquivLie
/--
info: 'TopComb.stemDegreeOver_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_burnsideStemEquivLie

#check @TopComb.burnsideStemEquivLie_eq_iff
/--
info: 'TopComb.burnsideStemEquivLie_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquivLie_eq_iff

#check @TopComb.burnsideStemEquivLie_ofGENR
/--
info: 'TopComb.burnsideStemEquivLie_ofGENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquivLie_ofGENR

#check @TopComb.indexClassOver_eq_iff
/--
info: 'TopComb.indexClassOver_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexClassOver_eq_iff

#check @TopComb.stemIndexLie_eq
/--
info: 'TopComb.stemIndexLie_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie_eq

#check @TopComb.stemIndexLie_eq_iff
/--
info: 'TopComb.stemIndexLie_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie_eq_iff

#check @TopComb.stemIndexLie_eq_of_gHomotopyEquivalent
/--
info: 'TopComb.stemIndexLie_eq_of_gHomotopyEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie_eq_of_gHomotopyEquivalent

#check @TopComb.stemIndexLie_sum
/--
info: 'TopComb.stemIndexLie_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie_sum

#check @TopComb.stemIndexLie_prod
/--
info: 'TopComb.stemIndexLie_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie_prod

#check @TopComb.stemIndexLie_of_unique
/--
info: 'TopComb.stemIndexLie_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie_of_unique

#check @TopComb.exists_stemIndexLie_eq
/--
info: 'TopComb.exists_stemIndexLie_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stemIndexLie_eq

#check @TopComb.stemBasisLie
/--
info: 'TopComb.stemBasisLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemBasisLie

#check @TopComb.stemBasisLie_apply
/--
info: 'TopComb.stemBasisLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemBasisLie_apply

#check @TopComb.discreteRingEquiv_burnsideStemEquivLie
/--
info: 'TopComb.discreteRingEquiv_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteRingEquiv_burnsideStemEquivLie

#check @TopComb.discreteRingEquiv_stemIndexLie
/--
info: 'TopComb.discreteRingEquiv_stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteRingEquiv_stemIndexLie

#check @TopComb.stemDegreeAny_lift_kernelFixedInvariant
/--
info: 'TopComb.stemDegreeAny_lift_kernelFixedInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeAny_lift_kernelFixedInvariant

#check @TopComb.stemDegreeAny_lift_pullbackInvariant
/--
info: 'TopComb.stemDegreeAny_lift_pullbackInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeAny_lift_pullbackInvariant

#check @TopComb.exists_mark_eq_stemDegreeAny
/--
info: 'TopComb.exists_mark_eq_stemDegreeAny' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mark_eq_stemDegreeAny

#check @TopComb.card_dvd_finsum_stemDegreeAny_weylPreimage
/--
info: 'TopComb.card_dvd_finsum_stemDegreeAny_weylPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_finsum_stemDegreeAny_weylPreimage

#check @TopComb.mark_bot_modEq_mark_top
/--
info: 'TopComb.mark_bot_modEq_mark_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mark_bot_modEq_mark_top

#check @TopComb.stemDegreeAny_modEq_of_isPGroup
/--
info: 'TopComb.stemDegreeAny_modEq_of_isPGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeAny_modEq_of_isPGroup

#check @TopComb.sphereFixedDegree_eq_of_fixedPoints_eq
/--
info: 'TopComb.sphereFixedDegree_eq_of_fixedPoints_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_fixedPoints_eq

#check @TopComb.classStemDegree
/--
info: 'TopComb.classStemDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classStemDegree

#check @TopComb.classStemDegree_mk
/--
info: 'TopComb.classStemDegree_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classStemDegree_mk

#check @TopComb.isLocallyConstant_classStemDegree
/--
info: 'TopComb.isLocallyConstant_classStemDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyConstant_classStemDegree

#check @TopComb.tendsto_comap_torsionByIn
/--
info: 'TopComb.tendsto_comap_torsionByIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_comap_torsionByIn

#check @TopComb.stemDegreeOver_eq_of_isTorusExtension
/--
info: 'TopComb.stemDegreeOver_eq_of_isTorusExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_eq_of_isTorusExtension

#check @TopComb.complexPinch_left_natural
/--
info: 'TopComb.complexPinch_left_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexPinch_left_natural

#check @TopComb.complexPinch_right_natural
/--
info: 'TopComb.complexPinch_right_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexPinch_right_natural

#check @TopComb.restrictSphere_sphereSum
/--
info: 'TopComb.restrictSphere_sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictSphere_sphereSum

#check @TopComb.sphereFixedDegree_sphereSum_any
/--
info: 'TopComb.sphereFixedDegree_sphereSum_any' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_sphereSum_any

#check @TopComb.stemDegreeAny
/--
info: 'TopComb.stemDegreeAny' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeAny

#check @TopComb.stemDegreeAny_eq_stemDegree
/--
info: 'TopComb.stemDegreeAny_eq_stemDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeAny_eq_stemDegree

#check @TopComb.stemDegreeOver
/--
info: 'TopComb.stemDegreeOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver

#check @TopComb.stemDegreeOver_stemClassOver
/--
info: 'TopComb.stemDegreeOver_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemClassOver

#check @TopComb.stemDegreeOver_stemClassOver_line
/--
info: 'TopComb.stemDegreeOver_stemClassOver_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemClassOver_line

#check @TopComb.exists_common_stemClassOver
/--
info: 'TopComb.exists_common_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_stemClassOver

#check @TopComb.stemDegreeOver_eq_of_isConjugate
/--
info: 'TopComb.stemDegreeOver_eq_of_isConjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_eq_of_isConjugate

#check @TopComb.stemDegree_discreteRingEquiv
/--
info: 'TopComb.stemDegree_discreteRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_discreteRingEquiv

#check @TopComb.finiteIndexIso
/--
info: 'TopComb.finiteIndexIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndexIso

#check @TopComb.finiteIndexIso_toFun
/--
info: 'TopComb.finiteIndexIso_toFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndexIso_toFun

#check @TopComb.finiteIndexIso_smul
/--
info: 'TopComb.finiteIndexIso_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndexIso_smul

#check @TopComb.sphereAdd_finiteIndexProj
/--
info: 'TopComb.sphereAdd_finiteIndexProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereAdd_finiteIndexProj

#check @TopComb.finiteIndexSphereMap_smash
/--
info: 'TopComb.finiteIndexSphereMap_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndexSphereMap_smash

#check @TopComb.finiteIndexSphereMap_id
/--
info: 'TopComb.finiteIndexSphereMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndexSphereMap_id

#check @TopComb.stemClass_finiteIndexSphereMap_id_smash
/--
info: 'TopComb.stemClass_finiteIndexSphereMap_id_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_finiteIndexSphereMap_id_smash

#check @TopComb.stemDegreeAny_finiteIndexSphereMap
/--
info: 'TopComb.stemDegreeAny_finiteIndexSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeAny_finiteIndexSphereMap

#check @TopComb.continuousSMul_finiteIndexRep
/--
info: 'TopComb.continuousSMul_finiteIndexRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_finiteIndexRep

#check @TopComb.ComplexRep.finiteIndex
/--
info: 'TopComb.ComplexRep.finiteIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.finiteIndex

#check @TopComb.finiteIndex_mem_continuous
/--
info: 'TopComb.finiteIndex_mem_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteIndex_mem_continuous

#check @TopComb.stemDegreeOver_finiteIndexSphereMap
/--
info: 'TopComb.stemDegreeOver_finiteIndexSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_finiteIndexSphereMap

#check @TopComb.stemToBurnside_finiteIndexSphereMap
/--
info: 'TopComb.stemToBurnside_finiteIndexSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_finiteIndexSphereMap

#check @TopComb.indexClassOver
/--
info: 'TopComb.indexClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexClassOver

#check @TopComb.stemDegreeOver_indexClassOver
/--
info: 'TopComb.stemDegreeOver_indexClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_indexClassOver

#check @TopComb.stemIndexLie
/--
info: 'TopComb.stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndexLie

#check @TopComb.stemDegreeOver_stemIndexLie
/--
info: 'TopComb.stemDegreeOver_stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemIndexLie

#check @TopComb.stemToBurnside_indexClassOver
/--
info: 'TopComb.stemToBurnside_indexClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_indexClassOver

#check @TopComb.stemToBurnside_stemIndexLie
/--
info: 'TopComb.stemToBurnside_stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_stemIndexLie

#check @TopComb.stemToBurnside_surjective
/--
info: 'TopComb.stemToBurnside_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_surjective

#check @TopComb.range_stemClassFunction
/--
info: 'TopComb.range_stemClassFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_stemClassFunction

#check @TopComb.stableStemOver_ext_of_finite_weyl
/--
info: 'TopComb.stableStemOver_ext_of_finite_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableStemOver_ext_of_finite_weyl

#check @TopComb.stemToBurnside_injective
/--
info: 'TopComb.stemToBurnside_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_injective

#check @TopComb.ComplexRep.inflated
/--
info: 'TopComb.ComplexRep.inflated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.inflated

#check @TopComb.inflated_mem_continuous
/--
info: 'TopComb.inflated_mem_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflated_mem_continuous

#check @TopComb.resRingHomContinuous_stemClassOver
/--
info: 'TopComb.resRingHomContinuous_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.resRingHomContinuous_stemClassOver

#check @TopComb.stemDegreeOver_resRingHomContinuous
/--
info: 'TopComb.stemDegreeOver_resRingHomContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_resRingHomContinuous

#check @TopComb.IsFixedRep.continuousSMul
/--
info: 'TopComb.IsFixedRep.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.continuousSMul

#check @TopComb.IsFixedRep.stemDegreeOver_eq
/--
info: 'TopComb.IsFixedRep.stemDegreeOver_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.stemDegreeOver_eq

#check @TopComb.stemToBurnside_resRingHomContinuous
/--
info: 'TopComb.stemToBurnside_resRingHomContinuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_resRingHomContinuous

#check @TopComb.isOpenQuotientMap_normalizerQuotientMk
/--
info: 'TopComb.isOpenQuotientMap_normalizerQuotientMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_normalizerQuotientMk

#check @TopComb.weylFixedRep_mem_continuous
/--
info: 'TopComb.weylFixedRep_mem_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedRep_mem_continuous

#check @TopComb.stemDegreeOver_weylFixed
/--
info: 'TopComb.stemDegreeOver_weylFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_weylFixed

#check @TopComb.stemToBurnside_fixedPoints
/--
info: 'TopComb.stemToBurnside_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemToBurnside_fixedPoints

#check @TopComb.hasMarkDegrees_iff_burnsideStemEquivLie_eq
/--
info: 'TopComb.hasMarkDegrees_iff_burnsideStemEquivLie_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasMarkDegrees_iff_burnsideStemEquivLie_eq

#check @TopComb.resRingHomContinuous_burnsideStemEquivLie
/--
info: 'TopComb.resRingHomContinuous_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.resRingHomContinuous_burnsideStemEquivLie

#check @TopComb.stemFixedPointsLie
/--
info: 'TopComb.stemFixedPointsLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPointsLie

#check @TopComb.stemFixedPointsLie_apply
/--
info: 'TopComb.stemFixedPointsLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPointsLie_apply

#check @TopComb.stemFixedPointsLie_stemClassOver
/--
info: 'TopComb.stemFixedPointsLie_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPointsLie_stemClassOver

#check @TopComb.exists_weylFixedRep
/--
info: 'TopComb.exists_weylFixedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weylFixedRep

#check @TopComb.stemFixedPointsLie_burnsideStemEquivLie
/--
info: 'TopComb.stemFixedPointsLie_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPointsLie_burnsideStemEquivLie

#check @TopComb.stemDegreeOver_stemFixedPointsLie
/--
info: 'TopComb.stemDegreeOver_stemFixedPointsLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemFixedPointsLie

#check @TopComb.stemMulIndLie
/--
info: 'TopComb.stemMulIndLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulIndLie

#check @TopComb.stemMulIndLie_apply
/--
info: 'TopComb.stemMulIndLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulIndLie_apply

#check @TopComb.stemMulIndLie_stemClassOver
/--
info: 'TopComb.stemMulIndLie_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulIndLie_stemClassOver

#check @TopComb.stemMulIndLie_burnsideStemEquivLie
/--
info: 'TopComb.stemMulIndLie_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulIndLie_burnsideStemEquivLie

#check @TopComb.stemDegreeOver_stemMulIndLie
/--
info: 'TopComb.stemDegreeOver_stemMulIndLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemMulIndLie

#check @TopComb.stemPullback_discreteRingEquiv
/--
info: 'TopComb.stemPullback_discreteRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemPullback_discreteRingEquiv

#check @TopComb.stemFixedPoints_discreteRingEquiv
/--
info: 'TopComb.stemFixedPoints_discreteRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemFixedPoints_discreteRingEquiv

#check @TopComb.stemMulInd_discreteRingEquiv
/--
info: 'TopComb.stemMulInd_discreteRingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemMulInd_discreteRingEquiv

#check @TopComb.boundaryFun_smul
/--
info: 'TopComb.boundaryFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundaryFun_smul

#check @TopComb.exists_scale_of_norm_smul
/--
info: 'TopComb.exists_scale_of_norm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_scale_of_norm_smul

#check @TopComb.exists_scale_of_equiv
/--
info: 'TopComb.exists_scale_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_scale_of_equiv

#check @TopComb.exists_continuous_retractionData_of_real
/--
info: 'TopComb.exists_continuous_retractionData_of_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_retractionData_of_real

#check @TopComb.exists_continuous_retractionData
/--
info: 'TopComb.exists_continuous_retractionData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_retractionData

#check @TopComb.RetractionData.stemDegreeAny_indexMap
/--
info: 'TopComb.RetractionData.stemDegreeAny_indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.stemDegreeAny_indexMap
