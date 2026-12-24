module

import TopComb.EquivariantHomotopy.StableStem.SphereMaps
import TopComb.EquivariantHomotopy.StableStem.Ring
import TopComb.EquivariantHomotopy.StableStem.SelfDegree
import TopComb.EquivariantHomotopy.StableStem.FixedDegree
import TopComb.EquivariantHomotopy.StableStem.DegreeSum
import TopComb.EquivariantHomotopy.StableStem.DegreeHom
import TopComb.EquivariantHomotopy.StableStem.IndexMap
import TopComb.EquivariantHomotopy.StableStem.PermutationRep
import TopComb.EquivariantHomotopy.StableStem.DegreeCongruence
import TopComb.EquivariantHomotopy.StableStem.BurnsideIso
import TopComb.EquivariantHomotopy.StableStem.TransferIndex
import TopComb.EquivariantHomotopy.StableStem.RetractIndex

/-! # Axiom audit of the ring of stable self-maps of `S⁰` of a finite group

Prints the definitions and results of `EquivariantHomotopy/StableStem/` (the ring `ω₀ᴳ`, its degree
homomorphisms, the index of a finite `G`-set, and the isomorphism with the Burnside ring, after
T. tom Dieck, *Transformation Groups*, Section II.8) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/EquivariantStableStem.lean`.
-/

#check @TopComb.SphereSelfMap
/--
info: 'TopComb.SphereSelfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSelfMap

#check @TopComb.sphereSmash_wedge
/--
info: 'TopComb.sphereSmash_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash_wedge

#check @TopComb.sphereSmash
/--
info: 'TopComb.sphereSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash

#check @TopComb.sphereSmash_sphereAdd
/--
info: 'TopComb.sphereSmash_sphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash_sphereAdd

#check @TopComb.sphereSmash_id
/--
info: 'TopComb.sphereSmash_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash_id

#check @TopComb.sphereSmash_comp
/--
info: 'TopComb.sphereSmash_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash_comp

#check @TopComb.sphereSmash_swap
/--
info: 'TopComb.sphereSmash_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash_swap

#check @TopComb.sphereSmash_homotopic
/--
info: 'TopComb.sphereSmash_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSmash_homotopic

#check @TopComb.zeroPoint
/--
info: 'TopComb.zeroPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroPoint

#check @TopComb.sphereZero_cases
/--
info: 'TopComb.sphereZero_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereZero_cases

#check @TopComb.smul_zeroPoint
/--
info: 'TopComb.smul_zeroPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_zeroPoint

#check @TopComb.smul_infty_sphereZero
/--
info: 'TopComb.smul_infty_sphereZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_infty_sphereZero

#check @TopComb.smashZeroIn
/--
info: 'TopComb.smashZeroIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroIn

#check @TopComb.smashZeroOut
/--
info: 'TopComb.smashZeroOut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroOut

#check @TopComb.smashZeroOut_mk
/--
info: 'TopComb.smashZeroOut_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroOut_mk

#check @TopComb.smashZeroIn_out
/--
info: 'TopComb.smashZeroIn_out' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroIn_out

#check @TopComb.smashZeroMap
/--
info: 'TopComb.smashZeroMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroMap

#check @TopComb.smashZeroMap_mk
/--
info: 'TopComb.smashZeroMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroMap_mk

#check @TopComb.ofSmashZero
/--
info: 'TopComb.ofSmashZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofSmashZero

#check @TopComb.ofSmashZero_smashZeroMap
/--
info: 'TopComb.ofSmashZero_smashZeroMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofSmashZero_smashZeroMap

#check @TopComb.smashZeroMap_ofSmashZero
/--
info: 'TopComb.smashZeroMap_ofSmashZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroMap_ofSmashZero

#check @TopComb.smashZeroMap_homotopic_iff
/--
info: 'TopComb.smashZeroMap_homotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroMap_homotopic_iff

#check @TopComb.smashZeroMap_comp
/--
info: 'TopComb.smashZeroMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroMap_comp

#check @TopComb.StableStem
/--
info: 'TopComb.StableStem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableStem

#check @TopComb.smashZeroClass
/--
info: 'TopComb.smashZeroClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroClass

#check @TopComb.smashZeroClass_eq_iff
/--
info: 'TopComb.smashZeroClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroClass_eq_iff

#check @TopComb.exists_smashZeroClass_eq
/--
info: 'TopComb.exists_smashZeroClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smashZeroClass_eq

#check @TopComb.stemClass
/--
info: 'TopComb.stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass

#check @TopComb.stemClass_eq_of_homotopic
/--
info: 'TopComb.stemClass_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_eq_of_homotopic

#check @TopComb.exists_stemClass_eq
/--
info: 'TopComb.exists_stemClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stemClass_eq

#check @TopComb.stab_smashZeroClass
/--
info: 'TopComb.stab_smashZeroClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stab_smashZeroClass

#check @TopComb.stemClass_id_smash
/--
info: 'TopComb.stemClass_id_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_id_smash

#check @TopComb.stemClass_smash_id
/--
info: 'TopComb.stemClass_smash_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_smash_id

#check @TopComb.stemClass_eq_iff
/--
info: 'TopComb.stemClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_eq_iff

#check @TopComb.stemClass_id_smash_comp
/--
info: 'TopComb.stemClass_id_smash_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_id_smash_comp

#check @TopComb.stemClass_smash_id_comp
/--
info: 'TopComb.stemClass_smash_id_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_smash_id_comp

#check @TopComb.stemClass_comp_congr_same
/--
info: 'TopComb.stemClass_comp_congr_same' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_comp_congr_same

#check @TopComb.stemClass_comp_congr
/--
info: 'TopComb.stemClass_comp_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_comp_congr

#check @TopComb.exists_common_stemClass
/--
info: 'TopComb.exists_common_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_stemClass

#check @TopComb.exists_common_stemClass₃
/--
info: 'TopComb.exists_common_stemClass₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_stemClass₃

#check @TopComb.stemClass_comp
/--
info: 'TopComb.stemClass_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_comp

#check @TopComb.stemClass_smash
/--
info: 'TopComb.stemClass_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_smash

#check @TopComb.stemClass_smash'
/--
info: 'TopComb.stemClass_smash'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_smash'

#check @TopComb.stemClass_id
/--
info: 'TopComb.stemClass_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_id

#check @TopComb.sphereSum
/--
info: 'TopComb.sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSum

#check @TopComb.sphereSum_of_right
/--
info: 'TopComb.sphereSum_of_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSum_of_right

#check @TopComb.sphereSum_of_left
/--
info: 'TopComb.sphereSum_of_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSum_of_left

#check @TopComb.smashZeroClass_sphereSum
/--
info: 'TopComb.smashZeroClass_sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashZeroClass_sphereSum

#check @TopComb.comp_sphereSum
/--
info: 'TopComb.comp_sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_sphereSum

#check @TopComb.stemClass_sphereSum
/--
info: 'TopComb.stemClass_sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_sphereSum

#check @TopComb.stemClass_const
/--
info: 'TopComb.stemClass_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_const

#check @TopComb.StableStem.instCommRing
/--
info: 'TopComb.StableStem.instCommRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableStem.instCommRing

#check @TopComb.integralPullback_self
/--
info: 'TopComb.integralPullback_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralPullback_self

#check @TopComb.mapDegree_self_congr
/--
info: 'TopComb.mapDegree_self_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_self_congr

#check @TopComb.selfMapDegree
/--
info: 'TopComb.selfMapDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree

#check @TopComb.selfMapDegree_eq
/--
info: 'TopComb.selfMapDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq

#check @TopComb.selfMapDegree_id
/--
info: 'TopComb.selfMapDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_id

#check @TopComb.selfMapDegree_comp
/--
info: 'TopComb.selfMapDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_comp

#check @TopComb.selfMapDegree_eq_of_homotopic
/--
info: 'TopComb.selfMapDegree_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq_of_homotopic

#check @TopComb.selfMapDegree_eq_of_semiconj
/--
info: 'TopComb.selfMapDegree_eq_of_semiconj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq_of_semiconj

#check @TopComb.selfMapDegree_eq_add
/--
info: 'TopComb.selfMapDegree_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq_add

#check @TopComb.selfMapDegree_const
/--
info: 'TopComb.selfMapDegree_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_const

#check @TopComb.onePointSphereHomeomorph
/--
info: 'TopComb.onePointSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointSphereHomeomorph

#check @TopComb.subsingleton_homotopyGroup_onePoint
/--
info: 'TopComb.subsingleton_homotopyGroup_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_onePoint

#check @TopComb.nonempty_homotopyGroup_onePoint_mulEquiv
/--
info: 'TopComb.nonempty_homotopyGroup_onePoint_mulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyGroup_onePoint_mulEquiv

#check @TopComb.nonempty_orientation_onePoint
/--
info: 'TopComb.nonempty_orientation_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_onePoint

#check @TopComb.simplyConnectedSpace_onePoint
/--
info: 'TopComb.simplyConnectedSpace_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnectedSpace_onePoint

#check @TopComb.PointedEquivariantMap.gMap
/-- info: 'TopComb.PointedEquivariantMap.gMap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.gMap

#check @TopComb.isPointedGHomotopic_gMap_iff
/--
info: 'TopComb.isPointedGHomotopic_gMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPointedGHomotopic_gMap_iff

#check @TopComb.continuousConstSMul_of_real
/--
info: 'TopComb.continuousConstSMul_of_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_of_real

#check @TopComb.realSMulCommClass_of_complex
/--
info: 'TopComb.realSMulCommClass_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realSMulCommClass_of_complex

#check @TopComb.fixedSphereFun
/--
info: 'TopComb.fixedSphereFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereFun

#check @TopComb.continuous_fixedSphereFun
/--
info: 'TopComb.continuous_fixedSphereFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedSphereFun

#check @TopComb.bijective_fixedSphereFun
/--
info: 'TopComb.bijective_fixedSphereFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_fixedSphereFun

#check @TopComb.onePointFixedHomeomorph
/--
info: 'TopComb.onePointFixedHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointFixedHomeomorph

#check @TopComb.nonempty_orientation_fixedPoints
/--
info: 'TopComb.nonempty_orientation_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_fixedPoints

#check @TopComb.sphereFixedDegree
/--
info: 'TopComb.sphereFixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree

#check @TopComb.sphereFixedDegree_id
/--
info: 'TopComb.sphereFixedDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_id

#check @TopComb.sphereFixedDegree_comp
/--
info: 'TopComb.sphereFixedDegree_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_comp

#check @TopComb.sphereFixedDegree_eq_of_homotopic
/--
info: 'TopComb.sphereFixedDegree_eq_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_homotopic

#check @TopComb.sphereFixedDegree_const
/--
info: 'TopComb.sphereFixedDegree_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_const

#check @TopComb.repFixedConj
/--
info: 'TopComb.repFixedConj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repFixedConj

#check @TopComb.sphereFixedDegree_eq_of_isConjugate
/--
info: 'TopComb.sphereFixedDegree_eq_of_isConjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_isConjugate

#check @TopComb.HasEvenGaps
/--
info: 'TopComb.HasEvenGaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEvenGaps

#check @TopComb.HasEvenGaps.two_le_finrank
/--
info: 'TopComb.HasEvenGaps.two_le_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEvenGaps.two_le_finrank

#check @TopComb.even_finrank_repFixed
/--
info: 'TopComb.even_finrank_repFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.even_finrank_repFixed

#check @TopComb.hasEvenGaps_of_complex
/--
info: 'TopComb.hasEvenGaps_of_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEvenGaps_of_complex

#check @TopComb.exists_gcwComplex_onePoint
/--
info: 'TopComb.exists_gcwComplex_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gcwComplex_onePoint

#check @TopComb.sphereFixedDim
/--
info: 'TopComb.sphereFixedDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDim

#check @TopComb.hopfAssumptions_onePoint
/--
info: 'TopComb.hopfAssumptions_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hopfAssumptions_onePoint

#check @TopComb.mem_hopfSupport_onePoint
/--
info: 'TopComb.mem_hopfSupport_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_hopfSupport_onePoint

#check @TopComb.HasEvenGaps.finrank_add_two_le
/--
info: 'TopComb.HasEvenGaps.finrank_add_two_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasEvenGaps.finrank_add_two_le

#check @TopComb.exists_hopfOrientation_onePoint
/--
info: 'TopComb.exists_hopfOrientation_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hopfOrientation_onePoint

#check @TopComb.sphereSelfMap_homotopic_iff
/--
info: 'TopComb.sphereSelfMap_homotopic_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSelfMap_homotopic_iff

#check @TopComb.two_le_finrank_line
/--
info: 'TopComb.two_le_finrank_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_finrank_line

#check @TopComb.hasEvenGaps_line
/--
info: 'TopComb.hasEvenGaps_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasEvenGaps_line

#check @TopComb.sphereSum_homotopic
/--
info: 'TopComb.sphereSum_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSum_homotopic

#check @TopComb.complexPinch_left_homotopic
/--
info: 'TopComb.complexPinch_left_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexPinch_left_homotopic

#check @TopComb.complexPinch_right_homotopic
/--
info: 'TopComb.complexPinch_right_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complexPinch_right_homotopic

#check @TopComb.exists_collapse_infty
/--
info: 'TopComb.exists_collapse_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collapse_infty

#check @TopComb.sphereFixedDegree_sphereSum
/--
info: 'TopComb.sphereFixedDegree_sphereSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_sphereSum

#check @TopComb.sphereFixedDegreeHom
/--
info: 'TopComb.sphereFixedDegreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegreeHom

#check @TopComb.sphereFixedDegreeHom_smashZeroClass
/--
info: 'TopComb.sphereFixedDegreeHom_smashZeroClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegreeHom_smashZeroClass

#check @TopComb.sphereFixedDegreeHom_injective
/--
info: 'TopComb.sphereFixedDegreeHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegreeHom_injective

#check @TopComb.addMonoidHom_comp_eq_of_injective
/--
info: 'TopComb.addMonoidHom_comp_eq_of_injective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addMonoidHom_comp_eq_of_injective

#check @TopComb.sphereFixedDegree_id_smash_of_subsingleton
/--
info: 'TopComb.sphereFixedDegree_id_smash_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_id_smash_of_subsingleton

#check @TopComb.fixedSphereOfEquiv
/--
info: 'TopComb.fixedSphereOfEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereOfEquiv

#check @TopComb.fixedSphereOfEquiv_coe
/--
info: 'TopComb.fixedSphereOfEquiv_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereOfEquiv_coe

#check @TopComb.fixedSphereOfEquiv_infty
/--
info: 'TopComb.fixedSphereOfEquiv_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereOfEquiv_infty

#check @TopComb.restrictSphere
/--
info: 'TopComb.restrictSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictSphere

#check @TopComb.fixedSphereOfEquiv_restrictSphere
/--
info: 'TopComb.fixedSphereOfEquiv_restrictSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSphereOfEquiv_restrictSphere

#check @TopComb.sphereFixedDegree_restrictSphere
/--
info: 'TopComb.sphereFixedDegree_restrictSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_restrictSphere

#check @TopComb.sphereFixedDegree_id_smash
/--
info: 'TopComb.sphereFixedDegree_id_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_id_smash

#check @TopComb.sphereFixedDegree_smash_id
/--
info: 'TopComb.sphereFixedDegree_smash_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_smash_id

#check @TopComb.sphereFixedDegree_eq_of_stemClass_eq_same
/--
info: 'TopComb.sphereFixedDegree_eq_of_stemClass_eq_same' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_stemClass_eq_same

#check @TopComb.sphereFixedDegree_eq_of_stemClass_eq
/--
info: 'TopComb.sphereFixedDegree_eq_of_stemClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_eq_of_stemClass_eq

#check @TopComb.stemDegreeFun
/--
info: 'TopComb.stemDegreeFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeFun

#check @TopComb.stemDegreeFun_stemClass
/--
info: 'TopComb.stemDegreeFun_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeFun_stemClass

#check @TopComb.stemDegree
/--
info: 'TopComb.stemDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree

#check @TopComb.stemDegree_stemClass
/--
info: 'TopComb.stemDegree_stemClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemClass

#check @TopComb.stemDegree_stemClass_line
/--
info: 'TopComb.stemDegree_stemClass_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemClass_line

#check @TopComb.sphereFixedDegree_smash
/--
info: 'TopComb.sphereFixedDegree_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereFixedDegree_smash

#check @TopComb.stemDegree_eq_of_isConjugate
/--
info: 'TopComb.stemDegree_eq_of_isConjugate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_eq_of_isConjugate

#check @TopComb.stableStem_ext
/--
info: 'TopComb.stableStem_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableStem_ext

#check @TopComb.stemGhostHom
/--
info: 'TopComb.stemGhostHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemGhostHom

#check @TopComb.stemGhostHom_apply
/--
info: 'TopComb.stemGhostHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemGhostHom_apply

#check @TopComb.stemGhostHom_mk
/--
info: 'TopComb.stemGhostHom_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemGhostHom_mk

#check @TopComb.stemGhostHom_injective
/--
info: 'TopComb.stemGhostHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemGhostHom_injective

#check @TopComb.selfMapDegree_eq_sum
/--
info: 'TopComb.selfMapDegree_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfMapDegree_eq_sum

#check @TopComb.sphereBallMap_zero_eq_infty_iff
/--
info: 'TopComb.sphereBallMap_zero_eq_infty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereBallMap_zero_eq_infty_iff

#check @TopComb.sphereBallMap_smul_smul
/--
info: 'TopComb.sphereBallMap_smul_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereBallMap_smul_smul

#check @TopComb.SeparatedPoints
/--
info: 'TopComb.SeparatedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints

#check @TopComb.SeparatedPoints.ball
/--
info: 'TopComb.SeparatedPoints.ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.ball

#check @TopComb.SeparatedPoints.coe_mem_ball
/--
info: 'TopComb.SeparatedPoints.coe_mem_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.coe_mem_ball

#check @TopComb.SeparatedPoints.isClosed_ball
/--
info: 'TopComb.SeparatedPoints.isClosed_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.isClosed_ball

#check @TopComb.SeparatedPoints.disjoint_ball
/--
info: 'TopComb.SeparatedPoints.disjoint_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.disjoint_ball

#check @TopComb.SeparatedPoints.collapse
/--
info: 'TopComb.SeparatedPoints.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.collapse

#check @TopComb.SeparatedPoints.collapse_eq_infty
/--
info: 'TopComb.SeparatedPoints.collapse_eq_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.collapse_eq_infty

#check @TopComb.SeparatedPoints.indexFun
/--
info: 'TopComb.SeparatedPoints.indexFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.indexFun

#check @TopComb.SeparatedPoints.indexFun_of_mem
/--
info: 'TopComb.SeparatedPoints.indexFun_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.indexFun_of_mem

#check @TopComb.SeparatedPoints.indexFun_of_notMem
/--
info: 'TopComb.SeparatedPoints.indexFun_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.indexFun_of_notMem

#check @TopComb.SeparatedPoints.continuous_collapse
/--
info: 'TopComb.SeparatedPoints.continuous_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.continuous_collapse

#check @TopComb.SeparatedPoints.continuous_indexFun
/--
info: 'TopComb.SeparatedPoints.continuous_indexFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.continuous_indexFun

#check @TopComb.SeparatedPoints.smul_mem_ball
/--
info: 'TopComb.SeparatedPoints.smul_mem_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.smul_mem_ball

#check @TopComb.SeparatedPoints.indexFun_smul
/--
info: 'TopComb.SeparatedPoints.indexFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.indexFun_smul

#check @TopComb.SeparatedPoints.indexMap
/--
info: 'TopComb.SeparatedPoints.indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.indexMap

#check @TopComb.SeparatedPoints.sphereFixedDegree_indexMap
/--
info: 'TopComb.SeparatedPoints.sphereFixedDegree_indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.sphereFixedDegree_indexMap

#check @TopComb.SetRep
/--
info: 'TopComb.SetRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep

#check @TopComb.SetRep.fintype
/--
info: 'TopComb.SetRep.fintype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.fintype

#check @TopComb.SetRep.smul_apply
/--
info: 'TopComb.SetRep.smul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.smul_apply

#check @TopComb.SetRep.norm_smul
/--
info: 'TopComb.SetRep.norm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.norm_smul

#check @TopComb.SetRep.single
/--
info: 'TopComb.SetRep.single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.single

#check @TopComb.SetRep.single_self
/--
info: 'TopComb.SetRep.single_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.single_self

#check @TopComb.SetRep.single_of_ne
/--
info: 'TopComb.SetRep.single_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.single_of_ne

#check @TopComb.SetRep.single_smul
/--
info: 'TopComb.SetRep.single_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.single_smul

#check @TopComb.SetRep.norm_single_le
/--
info: 'TopComb.SetRep.norm_single_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.norm_single_le

#check @TopComb.SetRep.one_le_norm_single_sub
/--
info: 'TopComb.SetRep.one_le_norm_single_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetRep.one_le_norm_single_sub

#check @TopComb.setPoints
/--
info: 'TopComb.setPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setPoints

#check @TopComb.SeparatedPoints.inr
/--
info: 'TopComb.SeparatedPoints.inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SeparatedPoints.inr

#check @TopComb.mk_lt_mk_of_mem_aboveFamily
/--
info: 'TopComb.mk_lt_mk_of_mem_aboveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_lt_mk_of_mem_aboveFamily

#check @TopComb.card_dvd_sphereFixedDegree
/--
info: 'TopComb.card_dvd_sphereFixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_dvd_sphereFixedDegree

#check @TopComb.mem_isotropyTypes_setRep_prod
/--
info: 'TopComb.mem_isotropyTypes_setRep_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_isotropyTypes_setRep_prod

#check @TopComb.weylCard_dvd_stemDegree
/--
info: 'TopComb.weylCard_dvd_stemDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylCard_dvd_stemDegree

#check @TopComb.lineSetPoints
/--
info: 'TopComb.lineSetPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSetPoints

#check @TopComb.stemIndex
/--
info: 'TopComb.stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndex

#check @TopComb.stemDegree_stemClass_indexMap
/--
info: 'TopComb.stemDegree_stemClass_indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemClass_indexMap

#check @TopComb.stemDegree_stemIndex
/--
info: 'TopComb.stemDegree_stemIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemIndex

#check @TopComb.stemClass_indexMap
/--
info: 'TopComb.stemClass_indexMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_indexMap

#check @TopComb.stemDegree_stemIndex_eq_mark
/--
info: 'TopComb.stemDegree_stemIndex_eq_mark' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_stemIndex_eq_mark

#check @TopComb.burnsideStemAddHom
/--
info: 'TopComb.burnsideStemAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemAddHom

#check @TopComb.stemDegree_burnsideStemAddHom
/--
info: 'TopComb.stemDegree_burnsideStemAddHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_burnsideStemAddHom

#check @TopComb.burnsideStemHom
/--
info: 'TopComb.burnsideStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemHom

#check @TopComb.stemDegree_burnsideStemHom
/--
info: 'TopComb.stemDegree_burnsideStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_burnsideStemHom

#check @TopComb.burnsideStemHom_classOf
/--
info: 'TopComb.burnsideStemHom_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemHom_classOf

#check @TopComb.stemGhostHom_burnsideStemHom
/--
info: 'TopComb.stemGhostHom_burnsideStemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemGhostHom_burnsideStemHom

#check @TopComb.stemGhostHom_mem_range_ghostHom
/--
info: 'TopComb.stemGhostHom_mem_range_ghostHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemGhostHom_mem_range_ghostHom

#check @TopComb.range_stemGhostHom
/--
info: 'TopComb.range_stemGhostHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_stemGhostHom

#check @TopComb.mem_range_stemGhostHom_iff
/--
info: 'TopComb.mem_range_stemGhostHom_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_stemGhostHom_iff

#check @TopComb.burnsideStemHom_bijective
/--
info: 'TopComb.burnsideStemHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemHom_bijective

#check @TopComb.burnsideStemEquiv
/--
info: 'TopComb.burnsideStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquiv

#check @TopComb.burnsideStemEquiv_classOf
/--
info: 'TopComb.burnsideStemEquiv_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideStemEquiv_classOf

#check @TopComb.stemDegree_burnsideStemEquiv
/--
info: 'TopComb.stemDegree_burnsideStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_burnsideStemEquiv

#check @TopComb.stemBasis
/--
info: 'TopComb.stemBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemBasis

#check @TopComb.stemBasis_mk
/--
info: 'TopComb.stemBasis_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemBasis_mk

#check @TopComb.stemIndex_sum
/--
info: 'TopComb.stemIndex_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndex_sum

#check @TopComb.stemIndex_prod
/--
info: 'TopComb.stemIndex_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndex_prod

#check @TopComb.stemIndex_unit
/--
info: 'TopComb.stemIndex_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndex_unit

#check @TopComb.stemIndex_eq_iff
/--
info: 'TopComb.stemIndex_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemIndex_eq_iff

#check @TopComb.orbitSetPoints
/--
info: 'TopComb.orbitSetPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSetPoints

#check @TopComb.finrank_repFixed_orbitRep_pos
/--
info: 'TopComb.finrank_repFixed_orbitRep_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_repFixed_orbitRep_pos

#check @TopComb.stemClass_orbitSetPoints
/--
info: 'TopComb.stemClass_orbitSetPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemClass_orbitSetPoints

#check @TopComb.ite_eq_setRep_single
/--
info: 'TopComb.ite_eq_setRep_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ite_eq_setRep_single

#check @TopComb.orbitCollapse_support_eq
/--
info: 'TopComb.orbitCollapse_support_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCollapse_support_eq

#check @TopComb.orbitCollapse_map_eq
/--
info: 'TopComb.orbitCollapse_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitCollapse_map_eq

#check @TopComb.indexFun_orbitSetPoints_of_mem
/--
info: 'TopComb.indexFun_orbitSetPoints_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexFun_orbitSetPoints_of_mem

#check @TopComb.indexFun_orbitSetPoints_of_forall_notMem
/--
info: 'TopComb.indexFun_orbitSetPoints_of_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexFun_orbitSetPoints_of_forall_notMem

#check @TopComb.inducedSphereZeroMap
/--
info: 'TopComb.inducedSphereZeroMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSphereZeroMap

#check @TopComb.inducedSphereZeroMap_mk
/--
info: 'TopComb.inducedSphereZeroMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedSphereZeroMap_mk

#check @TopComb.repClassesMap_orbitTransfer
/--
info: 'TopComb.repClassesMap_orbitTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repClassesMap_orbitTransfer

#check @TopComb.stemTransfer
/--
info: 'TopComb.stemTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemTransfer

#check @TopComb.stemTransfer_res
/--
info: 'TopComb.stemTransfer_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemTransfer_res

#check @TopComb.stemTransfer_one
/--
info: 'TopComb.stemTransfer_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemTransfer_one

#check @TopComb.retractStemEquiv
/--
info: 'TopComb.retractStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractStemEquiv

#check @TopComb.retractStemEquiv_ofComplex
/--
info: 'TopComb.retractStemEquiv_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractStemEquiv_ofComplex

#check @TopComb.stemDegree_retractStemEquiv_ofComplex
/--
info: 'TopComb.stemDegree_retractStemEquiv_ofComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegree_retractStemEquiv_ofComplex

#check @TopComb.retractStemEquiv_orbit
/--
info: 'TopComb.retractStemEquiv_orbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.retractStemEquiv_orbit
