module

import TopComb.Cech.FreeCircleJoin
import TopComb.Cech.ThomFree
import TopComb.Cech.SmithGysinParacompact

/-! # Axiom audit of the library: circle actions on paracompact spaces

Prints the statements on the Thom isomorphism of free circle actions on paracompact spaces and on
the isomorphism of Lemma III.10.4 of Bredon's *Introduction to Compact Transformation Groups*, and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ParacompactCircleActions.lean`. -/

#check TopComb.Cech.isClosedMap_mkCyl
/-- info: 'TopComb.Cech.isClosedMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_mkCyl

#check TopComb.Cech.surjective_mkCyl
/-- info: 'TopComb.Cech.surjective_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_mkCyl

#check TopComb.Cech.CircleJoin
/-- info: 'TopComb.Cech.CircleJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleJoin

#check TopComb.Cech.CircleJoin.smul_def
/-- info: 'TopComb.Cech.CircleJoin.smul_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleJoin.smul_def

#check TopComb.Cech.CircleJoin.hasSliceCover
/-- info: 'TopComb.Cech.CircleJoin.hasSliceCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleJoin.hasSliceCover

#check TopComb.Cech.isIso_pointCohomologyMap_stage
/-- info: 'TopComb.Cech.isIso_pointCohomologyMap_stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_stage

#check TopComb.Cech.CircleJoin.isIso_pointCohomologyMap
/-- info: 'TopComb.Cech.CircleJoin.isIso_pointCohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.CircleJoin.isIso_pointCohomologyMap

#check TopComb.Cech.isIso_pointCohomologyMap_of_range
/-- info: 'TopComb.Cech.isIso_pointCohomologyMap_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_of_range

#check TopComb.Cech.HasFiniteSections
/-- info: 'TopComb.Cech.HasFiniteSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasFiniteSections

#check TopComb.Cech.hasFiniteSections_circleJoin_prod
/-- info: 'TopComb.Cech.hasFiniteSections_circleJoin_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasFiniteSections_circleJoin_prod

#check TopComb.Cech.circleJoin_prod_free
/-- info: 'TopComb.Cech.circleJoin_prod_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.circleJoin_prod_free

#check TopComb.Cech.joinQuotient
/-- info: 'TopComb.Cech.joinQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.joinQuotient

#check TopComb.Cech.joinCyl
/-- info: 'TopComb.Cech.joinCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.joinCyl

#check TopComb.Cech.joinCyl_mkCyl
/-- info: 'TopComb.Cech.joinCyl_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.joinCyl_mkCyl

#check TopComb.Cech.joinCyl_preimage_circleFace
/-- info: 'TopComb.Cech.joinCyl_preimage_circleFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.joinCyl_preimage_circleFace

#check TopComb.Cech.joinCyl_preimage_thomSet
/-- info: 'TopComb.Cech.joinCyl_preimage_thomSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.joinCyl_preimage_thomSet

#check TopComb.Cech.isClosedMap_circleProj
/-- info: 'TopComb.Cech.isClosedMap_circleProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_circleProj

#check TopComb.Cech.isClosedMap_joinQuotient
/-- info: 'TopComb.Cech.isClosedMap_joinQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_joinQuotient

#check TopComb.Cech.isClosedMap_joinCyl
/-- info: 'TopComb.Cech.isClosedMap_joinCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isClosedMap_joinCyl

#check TopComb.Cech.isIso_pointCohomologyMap_joinQuotient
/-- info: 'TopComb.Cech.isIso_pointCohomologyMap_joinQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_joinQuotient

#check TopComb.Cech.isIso_pointCohomologyMap_joinCyl
/-- info: 'TopComb.Cech.isIso_pointCohomologyMap_joinCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_joinCyl

#check TopComb.Cech.bijective_joinProj_quotient
/-- info: 'TopComb.Cech.bijective_joinProj_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_joinProj_quotient

#check TopComb.Cech.bijective_joinProj_cyl
/-- info: 'TopComb.Cech.bijective_joinProj_cyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_joinProj_cyl

#check TopComb.Cech.HasFiniteSections.exists_isThomClass
/-- info: 'TopComb.Cech.HasFiniteSections.exists_isThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasFiniteSections.exists_isThomClass

#check TopComb.Cech.HasFiniteSections.isThomClass_unique
/-- info: 'TopComb.Cech.HasFiniteSections.isThomClass_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasFiniteSections.isThomClass_unique

#check TopComb.Cech.HasFiniteSections.isThom
/-- info: 'TopComb.Cech.HasFiniteSections.isThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasFiniteSections.isThom

#check TopComb.Cech.cohomologyMap_cylMap_thomMap_of_class
/-- info: 'TopComb.Cech.cohomologyMap_cylMap_thomMap_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cylMap_thomMap_of_class

#check TopComb.Cech.exists_isThomClass_of_free
/-- info: 'TopComb.Cech.exists_isThomClass_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isThomClass_of_free

#check TopComb.Cech.IsThomClass.unique_of_free
/-- info: 'TopComb.Cech.IsThomClass.unique_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass.unique_of_free

#check TopComb.Cech.IsThomClass.isThom_of_free
/-- info: 'TopComb.Cech.IsThomClass.isThom_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsThomClass.isThom_of_free

#check TopComb.Cech.freeThomClass
/-- info: 'TopComb.Cech.freeThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.freeThomClass

#check TopComb.Cech.isThomClass_freeThomClass
/-- info: 'TopComb.Cech.isThomClass_freeThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isThomClass_freeThomClass

#check TopComb.Cech.freeThomClass_eq
/-- info: 'TopComb.Cech.freeThomClass_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.freeThomClass_eq

#check TopComb.Cech.bijective_thomMap_freeThomClass
/-- info: 'TopComb.Cech.bijective_thomMap_freeThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.bijective_thomMap_freeThomClass

#check TopComb.Cech.subsingleton_cohomology_thomSet
/-- info: 'TopComb.Cech.subsingleton_cohomology_thomSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_thomSet

#check TopComb.Cech.cohomologyMap_freeThomClass
/-- info: 'TopComb.Cech.cohomologyMap_freeThomClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_freeThomClass

#check TopComb.Cech.cohomologyMap_cylMap_freeThomMap
/-- info: 'TopComb.Cech.cohomologyMap_cylMap_freeThomMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cylMap_freeThomMap

#check TopComb.Cech.semifreeNbhdEquiv
/-- info: 'TopComb.Cech.semifreeNbhdEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeNbhdEquiv

#check TopComb.Cech.semifreeNbhdEquiv_spec
/-- info: 'TopComb.Cech.semifreeNbhdEquiv_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeNbhdEquiv_spec

#check TopComb.Cech.restrictMap_semifreeNbhdEquiv
/-- info: 'TopComb.Cech.restrictMap_semifreeNbhdEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.restrictMap_semifreeNbhdEquiv

#check TopComb.Cech.semifreeNbhdDiagramIso
/-- info: 'TopComb.Cech.semifreeNbhdDiagramIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeNbhdDiagramIso

#check TopComb.Cech.semifreeIso
/-- info: 'TopComb.Cech.semifreeIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeIso

#check TopComb.Cech.semifreeIso_inv_restrictMap
/-- info: 'TopComb.Cech.semifreeIso_inv_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeIso_inv_restrictMap

#check TopComb.Cech.smithGysinEuler_semifreeIso_restrictMap
/-- info: 'TopComb.Cech.smithGysinEuler_semifreeIso_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.smithGysinEuler_semifreeIso_restrictMap

#check TopComb.Cech.subsingleton_orbitCylAug_union_of_semifree
/-- info: 'TopComb.Cech.subsingleton_orbitCylAug_union_of_semifree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_orbitCylAug_union_of_semifree

#check TopComb.Cech.semifreeNbhdEquiv_eq
/-- info: 'TopComb.Cech.semifreeNbhdEquiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeNbhdEquiv_eq

#check TopComb.Cech.semifreeIso_eq
/-- info: 'TopComb.Cech.semifreeIso_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.semifreeIso_eq

#check TopComb.Cech.rationalIso
/-- info: 'TopComb.Cech.rationalIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rationalIso

#check TopComb.Cech.subsingleton_orbitCylAug_of_rational
/-- info: 'TopComb.Cech.subsingleton_orbitCylAug_of_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_orbitCylAug_of_rational
