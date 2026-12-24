module

import TopComb.EquivariantHomotopy.FamilyHomology.AdjacentNumerable
import TopComb.EquivariantHomotopy.FamilyHomology.AdjacentModel
import TopComb.EquivariantHomotopy.FamilyHomology.WeylSmash
import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointHomology

/-! # Axiom audit of the model for adjacent families and of related modules

Checks for the declarations of the imported modules of `EquivariantHomotopy/FamilyHomology/` that
they depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/FamilyHomologyAdjacent.lean`.
-/

#check @TopComb.metrizableSpace_milnorJoin_quotient
/--
info: 'TopComb.metrizableSpace_milnorJoin_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_milnorJoin_quotient

#check @TopComb.exists_stabilizer_milnorJoin_le
/--
info: 'TopComb.exists_stabilizer_milnorJoin_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stabilizer_milnorJoin_le

#check @TopComb.isFamilyNumerable_milnorJoin_quotient
/--
info: 'TopComb.isFamilyNumerable_milnorJoin_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_milnorJoin_quotient

#check @TopComb.isFamilyNumerable_compl_fixedSaturation
/--
info: 'TopComb.isFamilyNumerable_compl_fixedSaturation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_compl_fixedSaturation

#check @TopComb.exists_map_milnorJoin_quotient
/--
info: 'TopComb.exists_map_milnorJoin_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_milnorJoin_quotient

#check @TopComb.SubgroupContractible.of_homotopyRetract
/--
info: 'TopComb.SubgroupContractible.of_homotopyRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.of_homotopyRetract

#check @TopComb.milnorJoinVertex
/--
info: 'TopComb.milnorJoinVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.milnorJoinVertex

#check @TopComb.joinInclLeft
/--
info: 'TopComb.joinInclLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinInclLeft

#check @TopComb.joinMapLeft
/--
info: 'TopComb.joinMapLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinMapLeft

#check @TopComb.smul_weylJoinIncl_smul
/--
info: 'TopComb.smul_weylJoinIncl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_weylJoinIncl_smul

#check @TopComb.twistedJoinFun
/--
info: 'TopComb.twistedJoinFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedJoinFun

#check @TopComb.twistedJoinFun_mk
/--
info: 'TopComb.twistedJoinFun_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedJoinFun_mk

#check @TopComb.twistedJoinMap
/--
info: 'TopComb.twistedJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedJoinMap

#check @TopComb.twistedJoinMap_mk
/--
info: 'TopComb.twistedJoinMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twistedJoinMap_mk

#check @TopComb.exists_twistedProduct_homotopy
/--
info: 'TopComb.exists_twistedProduct_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_twistedProduct_homotopy

#check @TopComb.isFamilyClassifying_join_twistedProduct
/--
info: 'TopComb.isFamilyClassifying_join_twistedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_join_twistedProduct

#check @TopComb.pointedClassesMap
/--
info: 'TopComb.pointedClassesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesMap

#check @TopComb.pointedClassesMap_mk
/--
info: 'TopComb.pointedClassesMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesMap_mk

#check @TopComb.pointedClassesMap_eq
/--
info: 'TopComb.pointedClassesMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesMap_eq

#check @TopComb.PlusSmash
/--
info: 'TopComb.PlusSmash' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusSmash

#check @TopComb.exists_plusSmash_homotopy
/--
info: 'TopComb.exists_plusSmash_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_plusSmash_homotopy

#check @TopComb.plusSmashMap
/--
info: 'TopComb.plusSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSmashMap

#check @TopComb.plusSmashMap_mk
/--
info: 'TopComb.plusSmashMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSmashMap_mk

#check @TopComb.plusSmash_ext
/--
info: 'TopComb.plusSmash_ext' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusSmash_ext

#check @TopComb.pointedClassesMap_plusSmashMap_eq
/--
info: 'TopComb.pointedClassesMap_plusSmashMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesMap_plusSmashMap_eq

#check @TopComb.pointedClassesMap_plusSmashMap_comp
/--
info: 'TopComb.pointedClassesMap_plusSmashMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesMap_plusSmashMap_comp

#check @TopComb.pointedClassesMap_plusSmashMap_id
/--
info: 'TopComb.pointedClassesMap_plusSmashMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesMap_plusSmashMap_id

#check @TopComb.bijective_pointedClassesMap_plusSmashMap
/--
info: 'TopComb.bijective_pointedClassesMap_plusSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pointedClassesMap_plusSmashMap

#check @TopComb.weylSmashClass
/--
info: 'TopComb.weylSmashClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSmashClass

#check @TopComb.weylSmashClass_eq
/--
info: 'TopComb.weylSmashClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSmashClass_eq

#check @TopComb.bijective_weylSmashClass_iff
/--
info: 'TopComb.bijective_weylSmashClass_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_weylSmashClass_iff

#check @TopComb.exact_of_ladder_of_bijective
/--
info: 'TopComb.exact_of_ladder_of_bijective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_of_ladder_of_bijective

#check @TopComb.GHomologyTheory.extendFunctor
/--
info: 'TopComb.GHomologyTheory.extendFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.extendFunctor

#check @TopComb.GHomologyTheory.extendδ
/--
info: 'TopComb.GHomologyTheory.extendδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.extendδ

#check @TopComb.GHomologyTheory.ofNat
/--
info: 'TopComb.GHomologyTheory.ofNat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.ofNat

#check @TopComb.FixedPointHomology.fixedMap
/--
info: 'TopComb.FixedPointHomology.fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.fixedMap

#check @TopComb.FixedPointHomology.fixedPair
/--
info: 'TopComb.FixedPointHomology.fixedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.fixedPair

#check @TopComb.FixedPointHomology.fixedPairMap
/--
info: 'TopComb.FixedPointHomology.fixedPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.fixedPairMap

#check @TopComb.FixedPointHomology.pairFunctor
/--
info: 'TopComb.FixedPointHomology.pairFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.pairFunctor

#check @TopComb.FixedPointHomology.functor
/--
info: 'TopComb.FixedPointHomology.functor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.functor

#check @TopComb.FixedPointHomology.subHomeomorph
/--
info: 'TopComb.FixedPointHomology.subHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.subHomeomorph

#check @TopComb.FixedPointHomology.subIso
/--
info: 'TopComb.FixedPointHomology.subIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.subIso

#check @TopComb.FixedPointHomology.subHom
/--
info: 'TopComb.FixedPointHomology.subHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.subHom

#check @TopComb.FixedPointHomology.connecting
/--
info: 'TopComb.FixedPointHomology.connecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.connecting

#check @TopComb.FixedPointHomology.subHom_naturality
/--
info: 'TopComb.FixedPointHomology.subHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.subHom_naturality

#check @TopComb.FixedPointHomology.δ
/--
info: 'TopComb.FixedPointHomology.δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.δ

#check @TopComb.FixedPointHomology.subHom_comp
/--
info: 'TopComb.FixedPointHomology.subHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.subHom_comp

#check @TopComb.FixedPointHomology.π_comp
/--
info: 'TopComb.FixedPointHomology.π_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.π_comp

#check @TopComb.FixedPointHomology.bijective_of_isIso
/--
info: 'TopComb.FixedPointHomology.bijective_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.bijective_of_isIso

#check @TopComb.FixedPointHomology.exact_sub
/--
info: 'TopComb.FixedPointHomology.exact_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.exact_sub

#check @TopComb.FixedPointHomology.exact_space
/--
info: 'TopComb.FixedPointHomology.exact_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.exact_space

#check @TopComb.FixedPointHomology.exact_pair
/--
info: 'TopComb.FixedPointHomology.exact_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.exact_pair

#check @TopComb.FixedPointHomology.surjective_zero
/--
info: 'TopComb.FixedPointHomology.surjective_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.surjective_zero

#check @TopComb.FixedPointHomology.homotopy
/--
info: 'TopComb.FixedPointHomology.homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.homotopy

#check @TopComb.FixedPointHomology.excision
/--
info: 'TopComb.FixedPointHomology.excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedPointHomology.excision

#check @TopComb.fixedPointHomology
/--
info: 'TopComb.fixedPointHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointHomology

#check @TopComb.subsingleton_of_isZero_addCommGrpCat
/--
info: 'TopComb.subsingleton_of_isZero_addCommGrpCat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_isZero_addCommGrpCat

#check @TopComb.subsingleton_fixedPointHomology
/--
info: 'TopComb.subsingleton_fixedPointHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_fixedPointHomology

#check @TopComb.nonempty_functor_point_iso
/--
info: 'TopComb.nonempty_functor_point_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_functor_point_iso

#check @TopComb.nonempty_fixedPointHomology_point
/--
info: 'TopComb.nonempty_fixedPointHomology_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPointHomology_point

#check @TopComb.subsingleton_fixedPointHomology_point
/--
info: 'TopComb.subsingleton_fixedPointHomology_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_fixedPointHomology_point

#check @TopComb.bijective_toAddMonoid_of_isColimit
/--
info: 'TopComb.bijective_toAddMonoid_of_isColimit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toAddMonoid_of_isColimit

#check @TopComb.sigmaFixedPointsHomeomorph
/--
info: 'TopComb.sigmaFixedPointsHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaFixedPointsHomeomorph

#check @TopComb.sigmaFixedPairIso
/--
info: 'TopComb.sigmaFixedPairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaFixedPairIso

#check @TopComb.isColimitSigma
/--
info: 'TopComb.isColimitSigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isColimitSigma

#check @TopComb.isAdditive_fixedPointHomology
/--
info: 'TopComb.isAdditive_fixedPointHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAdditive_fixedPointHomology

#check @TopComb.exists_gHomologyTheory_nontrivial
/--
info: 'TopComb.exists_gHomologyTheory_nontrivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_gHomologyTheory_nontrivial
