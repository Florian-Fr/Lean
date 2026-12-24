module

import TopComb.BorelCech.Definition
import TopComb.BorelCech.Stages
import TopComb.BorelCech.Products
import TopComb.CechBorel.CoinducedReduction
import TopComb.BorelCech.FiniteGroups
import TopComb.BorelCech.FiniteGroupsConnecting

/-! # Axiom audit of the library: equivariant Čech cohomology through the Borel construction

Prints the statements of the modules `TopComb.BorelCech.*` and
`TopComb.CechBorel.CoinducedReduction` and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/BorelCech.lean`. -/

#check TopComb.BorelCech.AssocSpace
/-- info: 'TopComb.BorelCech.AssocSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.AssocSpace

#check TopComb.BorelCech.orbitSet
/-- info: 'TopComb.BorelCech.orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet

#check TopComb.BorelCech.mk_mem_orbitSet_of_mem
/-- info: 'TopComb.BorelCech.mk_mem_orbitSet_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mk_mem_orbitSet_of_mem

#check TopComb.BorelCech.mk_mem_orbitSet
/-- info: 'TopComb.BorelCech.mk_mem_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mk_mem_orbitSet

#check TopComb.BorelCech.orbitSet_mono
/-- info: 'TopComb.BorelCech.orbitSet_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_mono

#check TopComb.BorelCech.orbitSet_empty
/-- info: 'TopComb.BorelCech.orbitSet_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_empty

#check TopComb.BorelCech.orbitSet_subset_union
/-- info: 'TopComb.BorelCech.orbitSet_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_subset_union

#check TopComb.BorelCech.isClosed_orbitSet
/-- info: 'TopComb.BorelCech.isClosed_orbitSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosed_orbitSet

#check TopComb.BorelCech.assocMap
/-- info: 'TopComb.BorelCech.assocMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.assocMap

#check TopComb.BorelCech.assocMap_mk
/-- info: 'TopComb.BorelCech.assocMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.assocMap_mk

#check TopComb.BorelCech.assocMap_comp
/-- info: 'TopComb.BorelCech.assocMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.assocMap_comp

#check TopComb.BorelCech.orbitSet_subset_preimage
/-- info: 'TopComb.BorelCech.orbitSet_subset_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitSet_subset_preimage

#check TopComb.BorelCech.cohomologyOver
/-- info: 'TopComb.BorelCech.cohomologyOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyOver

#check TopComb.BorelCech.mapOver
/-- info: 'TopComb.BorelCech.mapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver

#check TopComb.BorelCech.cohomologyMap_congr
/-- info: 'TopComb.BorelCech.cohomologyMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyMap_congr

#check TopComb.BorelCech.mapOver_comp
/-- info: 'TopComb.BorelCech.mapOver_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_comp

#check TopComb.BorelCech.mapOver_mapOver
/-- info: 'TopComb.BorelCech.mapOver_mapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_mapOver

#check TopComb.BorelCech.mapOver_id
/-- info: 'TopComb.BorelCech.mapOver_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_id

#check TopComb.BorelCech.assocHomotopy
/-- info: 'TopComb.BorelCech.assocHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.assocHomotopy

#check TopComb.BorelCech.mapOver_eq_of_homotopy
/-- info: 'TopComb.BorelCech.mapOver_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_eq_of_homotopy

#check TopComb.BorelCech.assocIncl
/-- info: 'TopComb.BorelCech.assocIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.assocIncl

#check TopComb.BorelCech.range_assocIncl
/-- info: 'TopComb.BorelCech.range_assocIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.range_assocIncl

#check TopComb.BorelCech.smul_coe_subset
/-- info: 'TopComb.BorelCech.smul_coe_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_coe_subset

#check TopComb.BorelCech.isClosedEmbedding_assocIncl
/-- info: 'TopComb.BorelCech.isClosedEmbedding_assocIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isClosedEmbedding_assocIncl

#check TopComb.BorelCech.restrictOver
/-- info: 'TopComb.BorelCech.restrictOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.restrictOver

#check TopComb.BorelCech.mapOfSubsetOver
/-- info: 'TopComb.BorelCech.mapOfSubsetOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOfSubsetOver

#check TopComb.BorelCech.mapOfSubsetOver_eq
/-- info: 'TopComb.BorelCech.mapOfSubsetOver_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOfSubsetOver_eq

#check TopComb.BorelCech.connectingOver
/-- info: 'TopComb.BorelCech.connectingOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connectingOver

#check TopComb.BorelCech.exact_over₁
/-- info: 'TopComb.BorelCech.exact_over₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_over₁

#check TopComb.BorelCech.exact_over₂
/-- info: 'TopComb.BorelCech.exact_over₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_over₂

#check TopComb.BorelCech.exact_over₃
/-- info: 'TopComb.BorelCech.exact_over₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_over₃

#check TopComb.BorelCech.restrictMap
/-- info: 'TopComb.BorelCech.restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.restrictMap

#check TopComb.BorelCech.restrictMap_smul
/-- info: 'TopComb.BorelCech.restrictMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.restrictMap_smul

#check TopComb.BorelCech.connectingOver_naturality
/-- info: 'TopComb.BorelCech.connectingOver_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connectingOver_naturality

#check TopComb.BorelCech.bijective_mapOver
/-- info: 'TopComb.BorelCech.bijective_mapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_mapOver

#check TopComb.BorelCech.cohomology
/-- info: 'TopComb.BorelCech.cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomology

#check TopComb.BorelCech.map
/-- info: 'TopComb.BorelCech.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map

#check TopComb.BorelCech.map_comp
/-- info: 'TopComb.BorelCech.map_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map_comp

#check TopComb.BorelCech.map_id
/-- info: 'TopComb.BorelCech.map_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map_id

#check TopComb.BorelCech.map_eq_of_homotopy
/-- info: 'TopComb.BorelCech.map_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map_eq_of_homotopy

#check TopComb.BorelCech.map_eq_mapOver
/-- info: 'TopComb.BorelCech.map_eq_mapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.map_eq_mapOver

#check TopComb.BorelCech.restrict
/-- info: 'TopComb.BorelCech.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.restrict

#check TopComb.BorelCech.mapOfSubset
/-- info: 'TopComb.BorelCech.mapOfSubset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOfSubset

#check TopComb.BorelCech.connecting
/-- info: 'TopComb.BorelCech.connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connecting

#check TopComb.BorelCech.exact_pair₁
/-- info: 'TopComb.BorelCech.exact_pair₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_pair₁

#check TopComb.BorelCech.exact_pair₂
/-- info: 'TopComb.BorelCech.exact_pair₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_pair₂

#check TopComb.BorelCech.exact_pair₃
/-- info: 'TopComb.BorelCech.exact_pair₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exact_pair₃

#check TopComb.BorelCech.connecting_naturality
/-- info: 'TopComb.BorelCech.connecting_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connecting_naturality

#check TopComb.BorelCech.stageCohomology
/-- info: 'TopComb.BorelCech.stageCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.stageCohomology

#check TopComb.BorelCech.stageMap
/-- info: 'TopComb.BorelCech.stageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.stageMap

#check TopComb.BorelCech.stageMapLE
/-- info: 'TopComb.BorelCech.stageMapLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.stageMapLE

#check TopComb.BorelCech.toStage
/-- info: 'TopComb.BorelCech.toStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage

#check TopComb.BorelCech.stageRestrict
/-- info: 'TopComb.BorelCech.stageRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.stageRestrict

#check TopComb.BorelCech.stageRestrict_toStage
/-- info: 'TopComb.BorelCech.stageRestrict_toStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.stageRestrict_toStage

#check TopComb.BorelCech.bijective_toStage
/-- info: 'TopComb.BorelCech.bijective_toStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toStage

#check TopComb.BorelCech.bijective_stageRestrict
/-- info: 'TopComb.BorelCech.bijective_stageRestrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_stageRestrict

#check TopComb.BorelCech.bijective_toStage_empty
/-- info: 'TopComb.BorelCech.bijective_toStage_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toStage_empty

#check TopComb.BorelCech.toStage_naturality
/-- info: 'TopComb.BorelCech.toStage_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_naturality

#check TopComb.BorelCech.toStage_connecting
/-- info: 'TopComb.BorelCech.toStage_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_connecting

#check TopComb.BorelCech.limitCohomology
/-- info: 'TopComb.BorelCech.limitCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.limitCohomology

#check TopComb.BorelCech.toLimit
/-- info: 'TopComb.BorelCech.toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toLimit

#check TopComb.BorelCech.toLimit_apply
/-- info: 'TopComb.BorelCech.toLimit_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toLimit_apply

#check TopComb.BorelCech.bijective_toLimit
/-- info: 'TopComb.BorelCech.bijective_toLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toLimit

#check TopComb.BorelCech.limitEquiv
/-- info: 'TopComb.BorelCech.limitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.limitEquiv

#check TopComb.BorelCech.bijective_limit_eval
/-- info: 'TopComb.BorelCech.bijective_limit_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_limit_eval

#check TopComb.BorelCech.cup
/-- info: 'TopComb.BorelCech.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup

#check TopComb.BorelCech.one
/-- info: 'TopComb.BorelCech.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.one

#check TopComb.BorelCech.cechOne_cup
/-- info: 'TopComb.BorelCech.cechOne_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cechOne_cup

#check TopComb.BorelCech.cup_cechOne
/-- info: 'TopComb.BorelCech.cup_cechOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_cechOne

#check TopComb.BorelCech.one_cup
/-- info: 'TopComb.BorelCech.one_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.one_cup

#check TopComb.BorelCech.cup_one
/-- info: 'TopComb.BorelCech.cup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_one

#check TopComb.BorelCech.cup_assoc
/-- info: 'TopComb.BorelCech.cup_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cup_assoc

#check TopComb.BorelCech.mapOver_cup
/-- info: 'TopComb.BorelCech.mapOver_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_cup

#check TopComb.BorelCech.mapOver_one
/-- info: 'TopComb.BorelCech.mapOver_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_one

#check TopComb.BorelCech.connecting_cup
/-- info: 'TopComb.BorelCech.connecting_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connecting_cup

#check TopComb.BorelCech.pointCohomology
/-- info: 'TopComb.BorelCech.pointCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pointCohomology

#check TopComb.BorelCech.fromPoint
/-- info: 'TopComb.BorelCech.fromPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromPoint

#check TopComb.BorelCech.act
/-- info: 'TopComb.BorelCech.act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act

#check TopComb.BorelCech.act_apply
/-- info: 'TopComb.BorelCech.act_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act_apply

#check TopComb.BorelCech.fromPoint_one
/-- info: 'TopComb.BorelCech.fromPoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromPoint_one

#check TopComb.BorelCech.fromPoint_cup
/-- info: 'TopComb.BorelCech.fromPoint_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fromPoint_cup

#check TopComb.BorelCech.one_act
/-- info: 'TopComb.BorelCech.one_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.one_act

#check TopComb.BorelCech.act_act
/-- info: 'TopComb.BorelCech.act_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act_act

#check TopComb.BorelCech.act_cup
/-- info: 'TopComb.BorelCech.act_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.act_cup

#check TopComb.BorelCech.mapOver_act
/-- info: 'TopComb.BorelCech.mapOver_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mapOver_act

#check TopComb.BorelCech.connecting_act
/-- info: 'TopComb.BorelCech.connecting_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.connecting_act

#check TopComb.BorelCech.fibreIncl
/-- info: 'TopComb.BorelCech.fibreIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreIncl

#check TopComb.BorelCech.subset_preimage_fibreIncl
/-- info: 'TopComb.BorelCech.subset_preimage_fibreIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.subset_preimage_fibreIncl

#check TopComb.BorelCech.fibreMapOver
/-- info: 'TopComb.BorelCech.fibreMapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver

#check TopComb.BorelCech.fibreMapOver_cup
/-- info: 'TopComb.BorelCech.fibreMapOver_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_cup

#check TopComb.BorelCech.fibreMapOver_naturality
/-- info: 'TopComb.BorelCech.fibreMapOver_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_naturality

#check TopComb.BorelCech.fibreMapOver_connecting
/-- info: 'TopComb.BorelCech.fibreMapOver_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_connecting

#check TopComb.BorelCech.fibreMapOver_eq_of_joined
/-- info: 'TopComb.BorelCech.fibreMapOver_eq_of_joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_eq_of_joined

#check TopComb.BorelCech.classifyingCohomology
/-- info: 'TopComb.BorelCech.classifyingCohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.classifyingCohomology

#check TopComb.BorelCech.fibreMap
/-- info: 'TopComb.BorelCech.fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMap

#check TopComb.BorelCech.fibreMapOver_eq_fibreMap
/-- info: 'TopComb.BorelCech.fibreMapOver_eq_fibreMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMapOver_eq_fibreMap

#check TopComb.BorelCech.toStage_cup
/-- info: 'TopComb.BorelCech.toStage_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_cup

#check TopComb.BorelCech.toStage_one
/-- info: 'TopComb.BorelCech.toStage_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_one

#check TopComb.BorelCech.toStage_act
/-- info: 'TopComb.BorelCech.toStage_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toStage_act

#check TopComb.CechBorel.coindEmbedding
/-- info: 'TopComb.CechBorel.coindEmbedding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coindEmbedding

#check TopComb.CechBorel.coindEmbedding_apply
/-- info: 'TopComb.CechBorel.coindEmbedding_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coindEmbedding_apply

#check TopComb.CechBorel.injective_coindEmbedding
/-- info: 'TopComb.CechBorel.injective_coindEmbedding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.injective_coindEmbedding

#check TopComb.CechBorel.coindQuotientModule
/-- info: 'TopComb.CechBorel.coindQuotientModule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coindQuotientModule

#check TopComb.CechBorel.range_coindEmbedding_le
/-- info: 'TopComb.CechBorel.range_coindEmbedding_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.range_coindEmbedding_le

#check TopComb.CechBorel.coindQuotient
/-- info: 'TopComb.CechBorel.coindQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coindQuotient

#check TopComb.CechBorel.coindProj
/-- info: 'TopComb.CechBorel.coindProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coindProj

#check TopComb.CechBorel.coeffExact_coindEmbedding
/-- info: 'TopComb.CechBorel.coeffExact_coindEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.coeffExact_coindEmbedding

#check TopComb.CechBorel.equivariantMap
/-- info: 'TopComb.CechBorel.equivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.equivariantMap

#check TopComb.CechBorel.equivariantMap_coeff
/-- info: 'TopComb.CechBorel.equivariantMap_coeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.equivariantMap_coeff

#check TopComb.CechBorel.bijective_equivariantMap_coinduced
/-- info: 'TopComb.CechBorel.bijective_equivariantMap_coinduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_equivariantMap_coinduced

#check TopComb.CechBorel.bijective_equivariantMap_of_cech
/-- info: 'TopComb.CechBorel.bijective_equivariantMap_of_cech' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.bijective_equivariantMap_of_cech

#check TopComb.BorelCech.cohomologyInMap_cohomologyInMap
/-- info: 'TopComb.BorelCech.cohomologyInMap_cohomologyInMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomologyInMap_cohomologyInMap

#check TopComb.BorelCech.trivialPairing
/-- info: 'TopComb.BorelCech.trivialPairing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.trivialPairing

#check TopComb.BorelCech.orbitsOver
/-- info: 'TopComb.BorelCech.orbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver

#check TopComb.BorelCech.pullOver
/-- info: 'TopComb.BorelCech.pullOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pullOver

#check TopComb.BorelCech.orbitsOver_trivialGroupIso
/-- info: 'TopComb.BorelCech.orbitsOver_trivialGroupIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver_trivialGroupIso

#check TopComb.BorelCech.prodOver
/-- info: 'TopComb.BorelCech.prodOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.prodOver

#check TopComb.BorelCech.orbitsOver_mapOver
/-- info: 'TopComb.BorelCech.orbitsOver_mapOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver_mapOver

#check TopComb.BorelCech.pullOver_naturality
/-- info: 'TopComb.BorelCech.pullOver_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pullOver_naturality

#check TopComb.BorelCech.orbitsOver_cup
/-- info: 'TopComb.BorelCech.orbitsOver_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver_cup

#check TopComb.BorelCech.pullOver_cup
/-- info: 'TopComb.BorelCech.pullOver_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pullOver_cup

#check TopComb.BorelCech.smul_preimage_snd_subset
/-- info: 'TopComb.BorelCech.smul_preimage_snd_subset' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_preimage_snd_subset

#check TopComb.BorelCech.bijective_orbitsOver
/-- info: 'TopComb.BorelCech.bijective_orbitsOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_orbitsOver

#check TopComb.BorelCech.bijective_pullOver
/-- info: 'TopComb.BorelCech.bijective_pullOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_pullOver

#check TopComb.BorelCech.invariant_empty
/-- info: 'TopComb.BorelCech.invariant_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.invariant_empty

#check TopComb.BorelCech.eq_one_of_smul_join
/-- info: 'TopComb.BorelCech.eq_one_of_smul_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_one_of_smul_join

#check TopComb.BorelCech.bijective_orbitsOver_join
/-- info: 'TopComb.BorelCech.bijective_orbitsOver_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_orbitsOver_join

#check TopComb.BorelCech.bijective_pullOver_join
/-- info: 'TopComb.BorelCech.bijective_pullOver_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_pullOver_join

#check TopComb.BorelCech.comparison
/-- info: 'TopComb.BorelCech.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison

#check TopComb.BorelCech.orbitsOver_comparison
/-- info: 'TopComb.BorelCech.orbitsOver_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver_comparison

#check TopComb.BorelCech.comparison_eq_iff
/-- info: 'TopComb.BorelCech.comparison_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_eq_iff

#check TopComb.BorelCech.orbitsOver_toStage_comparison
/-- info: 'TopComb.BorelCech.orbitsOver_toStage_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver_toStage_comparison

#check TopComb.BorelCech.comparison_naturality
/-- info: 'TopComb.BorelCech.comparison_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_naturality

#check TopComb.BorelCech.comparison_cup
/-- info: 'TopComb.BorelCech.comparison_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_cup

#check TopComb.BorelCech.comparison_eq_one
/-- info: 'TopComb.BorelCech.comparison_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_eq_one

#check TopComb.BorelCech.comparison_one
/-- info: 'TopComb.BorelCech.comparison_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_one

#check TopComb.BorelCech.comparison_fromPoint
/-- info: 'TopComb.BorelCech.comparison_fromPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_fromPoint

#check TopComb.BorelCech.comparison_act
/-- info: 'TopComb.BorelCech.comparison_act' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_act

#check TopComb.BorelCech.fibreMap_comparison
/-- info: 'TopComb.BorelCech.fibreMap_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.fibreMap_comparison

#check TopComb.BorelCech.restrictSubspace
/-- info: 'TopComb.BorelCech.restrictSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.restrictSubspace

#check TopComb.BorelCech.bijective_restrictSubspace
/-- info: 'TopComb.BorelCech.bijective_restrictSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_restrictSubspace

#check TopComb.BorelCech.prodSub
/-- info: 'TopComb.BorelCech.prodSub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.prodSub

#check TopComb.BorelCech.injective_restrict_prod
/-- info: 'TopComb.BorelCech.injective_restrict_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_restrict_prod

#check TopComb.BorelCech.orbitsOver_connectingOver
/-- info: 'TopComb.BorelCech.orbitsOver_connectingOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.orbitsOver_connectingOver

#check TopComb.BorelCech.comparison_connecting
/-- info: 'TopComb.BorelCech.comparison_connecting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.comparison_connecting
