module

import TopComb.BorelGeneralGroups.AssociatedBundles
import TopComb.BorelGeneralGroups.BoundaryProducts
import TopComb.BorelGeneralGroups.BundleCharts
import TopComb.BorelGeneralGroups.CofibrationTriads
import TopComb.BorelGeneralGroups.DiscreteComparison
import TopComb.BorelGeneralGroups.Excision
import TopComb.BorelGeneralGroups.ExcisiveConnecting
import TopComb.BorelGeneralGroups.ExcisiveCriteria
import TopComb.BorelGeneralGroups.ExcisiveProducts
import TopComb.BorelGeneralGroups.FamilyDiagonals
import TopComb.BorelGeneralGroups.FibreExtensions
import TopComb.BorelGeneralGroups.FreeActions
import TopComb.BorelGeneralGroups.Maps
import TopComb.BorelGeneralGroups.RelativeProducts
import TopComb.BorelGeneralGroups.Restriction
import TopComb.BorelGeneralGroups.SmallFamilies
import TopComb.BorelGeneralGroups.SubgroupModels
import TopComb.BorelGeneralGroups.ThomIsomorphism
import TopComb.BorelGeneralGroups.TrivialActions

#check @TopComb.PrincipalNumeration
/--
info: 'TopComb.PrincipalNumeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration

#check @TopComb.PrincipalNumeration.nonempty
/--
info: 'TopComb.PrincipalNumeration.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.nonempty

#check @TopComb.PrincipalNumeration.proj
/--
info: 'TopComb.PrincipalNumeration.proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.proj

#check @TopComb.PrincipalNumeration.c
/--
info: 'TopComb.PrincipalNumeration.c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.c

#check @TopComb.PrincipalNumeration.c_of_pos
/--
info: 'TopComb.PrincipalNumeration.c_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.c_of_pos

#check @TopComb.PrincipalNumeration.c_smul
/--
info: 'TopComb.PrincipalNumeration.c_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.c_smul

#check @TopComb.PrincipalNumeration.continuousOn_c
/--
info: 'TopComb.PrincipalNumeration.continuousOn_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.continuousOn_c

#check @TopComb.PrincipalNumeration.isOpen_pos
/--
info: 'TopComb.PrincipalNumeration.isOpen_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.isOpen_pos

#check @TopComb.PrincipalNumeration.exists_pos
/--
info: 'TopComb.PrincipalNumeration.exists_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.exists_pos

#check @TopComb.PrincipalNumeration.weight
/--
info: 'TopComb.PrincipalNumeration.weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.weight

#check @TopComb.PrincipalNumeration.base
/--
info: 'TopComb.PrincipalNumeration.base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.base

#check @TopComb.PrincipalNumeration.isOpen_base
/--
info: 'TopComb.PrincipalNumeration.isOpen_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.isOpen_base

#check @TopComb.PrincipalNumeration.exists_mem_base
/--
info: 'TopComb.PrincipalNumeration.exists_mem_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.exists_mem_base

#check @TopComb.PrincipalNumeration.partition
/--
info: 'TopComb.PrincipalNumeration.partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.partition

#check @TopComb.PrincipalNumeration.change
/--
info: 'TopComb.PrincipalNumeration.change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.change

#check @TopComb.PrincipalNumeration.change_proj
/--
info: 'TopComb.PrincipalNumeration.change_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.change_proj

#check @TopComb.PrincipalNumeration.continuousOn_change
/--
info: 'TopComb.PrincipalNumeration.continuousOn_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.continuousOn_change

#check @TopComb.PrincipalNumeration.continuous_repOperator
/--
info: 'TopComb.PrincipalNumeration.continuous_repOperator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.continuous_repOperator

#check @TopComb.PrincipalNumeration.bundle
/--
info: 'TopComb.PrincipalNumeration.bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.bundle

#check @TopComb.PrincipalNumeration.toTotal
/--
info: 'TopComb.PrincipalNumeration.toTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.toTotal

#check @TopComb.PrincipalNumeration.localTriv_toTotal
/--
info: 'TopComb.PrincipalNumeration.localTriv_toTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.localTriv_toTotal

#check @TopComb.PrincipalNumeration.toTotal_smul
/--
info: 'TopComb.PrincipalNumeration.toTotal_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.toTotal_smul

#check @TopComb.PrincipalNumeration.toTotal_eq_iff
/--
info: 'TopComb.PrincipalNumeration.toTotal_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.toTotal_eq_iff

#check @TopComb.PrincipalNumeration.toTotal_surjective
/--
info: 'TopComb.PrincipalNumeration.toTotal_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.toTotal_surjective

#check @TopComb.PrincipalNumeration.continuous_toTotal
/--
info: 'TopComb.PrincipalNumeration.continuous_toTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.continuous_toTotal

#check @TopComb.PrincipalNumeration.isOpenMap_toTotal
/--
info: 'TopComb.PrincipalNumeration.isOpenMap_toTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.isOpenMap_toTotal

#check @TopComb.PrincipalNumeration.totalHomeomorph
/--
info: 'TopComb.PrincipalNumeration.totalHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.totalHomeomorph

#check @TopComb.PrincipalNumeration.totalHomeomorph_mk
/--
info: 'TopComb.PrincipalNumeration.totalHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.totalHomeomorph_mk

#check @TopComb.PrincipalNumeration.toTotal_mem_zeroSectionCompl
/--
info: 'TopComb.PrincipalNumeration.toTotal_mem_zeroSectionCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.toTotal_mem_zeroSectionCompl

#check @TopComb.PrincipalNumeration.isCountablyNumerable_bundle
/--
info: 'TopComb.PrincipalNumeration.isCountablyNumerable_bundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PrincipalNumeration.isCountablyNumerable_bundle

#check @TopComb.JoinBorel.rangeToSpace
/--
info: 'TopComb.JoinBorel.rangeToSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rangeToSpace

#check @TopComb.JoinBorel.incl_rangeToSpace
/--
info: 'TopComb.JoinBorel.incl_rangeToSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.incl_rangeToSpace

#check @TopComb.JoinBorel.rangeToTrace
/--
info: 'TopComb.JoinBorel.rangeToTrace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rangeToTrace

#check @TopComb.JoinBorel.rangeToTrace_fst
/--
info: 'TopComb.JoinBorel.rangeToTrace_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rangeToTrace_fst

#check @TopComb.JoinBorel.isIso_rangeToTrace
/--
info: 'TopComb.JoinBorel.isIso_rangeToTrace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_rangeToTrace

#check @TopComb.JoinBorel.rangeIso_inv_snd
/--
info: 'TopComb.JoinBorel.rangeIso_inv_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rangeIso_inv_snd

#check @TopComb.JoinBorel.triadMap
/--
info: 'TopComb.JoinBorel.triadMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.triadMap

#check @TopComb.JoinBorel.rangeToTrace_triadMap
/--
info: 'TopComb.JoinBorel.rangeToTrace_triadMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rangeToTrace_triadMap

#check @TopComb.JoinBorel.rangeToTrace_excisionMap
/--
info: 'TopComb.JoinBorel.rangeToTrace_excisionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rangeToTrace_excisionMap

#check @TopComb.JoinBorel.isIso_cohomology_of_isIso
/--
info: 'TopComb.JoinBorel.isIso_cohomology_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_cohomology_of_isIso

#check @TopComb.JoinBorel.isIso_restriction_triad
/--
info: 'TopComb.JoinBorel.isIso_restriction_triad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_restriction_triad

#check @TopComb.JoinBorel.delta_forget_eq_relativeCup
/--
info: 'TopComb.JoinBorel.delta_forget_eq_relativeCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.delta_forget_eq_relativeCup

#check @TopComb.JoinBorel.columnTrivialization
/--
info: 'TopComb.JoinBorel.columnTrivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.columnTrivialization

#check @TopComb.JoinBorel.exists_mem_baseSet
/--
info: 'TopComb.JoinBorel.exists_mem_baseSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_mem_baseSet

#check @TopComb.JoinBorel.columnTrivialization_mem_iff
/--
info: 'TopComb.JoinBorel.columnTrivialization_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.columnTrivialization_mem_iff

#check @TopComb.JoinBorel.delta_cup
/--
info: 'TopComb.JoinBorel.delta_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.delta_cup

#check @TopComb.JoinBorel.restrict_baseAct
/--
info: 'TopComb.JoinBorel.restrict_baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.restrict_baseAct

#check @TopComb.JoinBorel.forget_pairCup
/--
info: 'TopComb.JoinBorel.forget_pairCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.forget_pairCup

#check @TopComb.JoinBorel.forget_baseAct
/--
info: 'TopComb.JoinBorel.forget_baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.forget_baseAct

#check @TopComb.JoinBorel.delta_baseAct
/--
info: 'TopComb.JoinBorel.delta_baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.delta_baseAct

#check @TopComb.JoinBorel.incl_comp_induced_inclOfLE
/--
info: 'TopComb.JoinBorel.incl_comp_induced_inclOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.incl_comp_induced_inclOfLE

#check @TopComb.JoinBorel.range_induced_inclOfLE
/--
info: 'TopComb.JoinBorel.range_induced_inclOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.range_induced_inclOfLE

#check @TopComb.JoinBorel.isEmbedding_induced_inclOfLE
/--
info: 'TopComb.JoinBorel.isEmbedding_induced_inclOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isEmbedding_induced_inclOfLE

#check @TopComb.JoinBorel.exists_homotopy_extend
/--
info: 'TopComb.JoinBorel.exists_homotopy_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopy_extend

#check @TopComb.JoinBorel.isExcisive_of_isGCofibration
/--
info: 'TopComb.JoinBorel.isExcisive_of_isGCofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisive_of_isGCofibration

#check @TopComb.JoinBorel.isExcisiveTriple_of_isExcisive
/--
info: 'TopComb.JoinBorel.isExcisiveTriple_of_isExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisiveTriple_of_isExcisive

#check @TopComb.JoinBorel.isGCofibration_preimage_homeomorph
/--
info: 'TopComb.JoinBorel.isGCofibration_preimage_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isGCofibration_preimage_homeomorph

#check @TopComb.JoinBorel.isExcisive_of_isSubcomplex
/--
info: 'TopComb.JoinBorel.isExcisive_of_isSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisive_of_isSubcomplex

#check @TopComb.JoinBorel.isExcisiveTriple_of_isSubcomplex
/--
info: 'TopComb.JoinBorel.isExcisiveTriple_of_isSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisiveTriple_of_isSubcomplex

#check @TopComb.JoinBorel.joinWeight
/--
info: 'TopComb.JoinBorel.joinWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.joinWeight

#check @TopComb.JoinBorel.coord_nonneg
/--
info: 'TopComb.JoinBorel.coord_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.coord_nonneg

#check @TopComb.JoinBorel.joinWeight_of_pos
/--
info: 'TopComb.JoinBorel.joinWeight_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.joinWeight_of_pos

#check @TopComb.JoinBorel.exists_coord_pos
/--
info: 'TopComb.JoinBorel.exists_coord_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_coord_pos

#check @TopComb.JoinBorel.weakJoinFun
/--
info: 'TopComb.JoinBorel.weakJoinFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.weakJoinFun

#check @TopComb.JoinBorel.label_weakJoinFun_eq_iff
/--
info: 'TopComb.JoinBorel.label_weakJoinFun_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.label_weakJoinFun_eq_iff

#check @TopComb.JoinBorel.weakJoinFun_smul
/--
info: 'TopComb.JoinBorel.weakJoinFun_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.weakJoinFun_smul

#check @TopComb.JoinBorel.continuous_joinWeight
/--
info: 'TopComb.JoinBorel.continuous_joinWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.continuous_joinWeight

#check @TopComb.JoinBorel.weakJoinMap
/--
info: 'TopComb.JoinBorel.weakJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.weakJoinMap

#check @TopComb.JoinBorel.isQuotientCoveringMap_milnorJoin
/--
info: 'TopComb.JoinBorel.isQuotientCoveringMap_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isQuotientCoveringMap_milnorJoin

#check @TopComb.JoinBorel.comparisonMap
/--
info: 'TopComb.JoinBorel.comparisonMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.comparisonMap

#check @TopComb.JoinBorel.comparisonMap_mk
/--
info: 'TopComb.JoinBorel.comparisonMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.comparisonMap_mk

#check @TopComb.JoinBorel.isIso_cohomologyMap_of_weakEquivalence
/--
info: 'TopComb.JoinBorel.isIso_cohomologyMap_of_weakEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_cohomologyMap_of_weakEquivalence

#check @TopComb.JoinBorel.isIso_cohomologyMap_homeomorph
/--
info: 'TopComb.JoinBorel.isIso_cohomologyMap_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_cohomologyMap_homeomorph

#check @TopComb.JoinBorel.isIso_comparisonMap
/--
info: 'TopComb.JoinBorel.isIso_comparisonMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_comparisonMap

#check @TopComb.JoinBorel.weakJoinProj
/--
info: 'TopComb.JoinBorel.weakJoinProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.weakJoinProj

#check @TopComb.JoinBorel.factorsThrough_weakJoinProj
/--
info: 'TopComb.JoinBorel.factorsThrough_weakJoinProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.factorsThrough_weakJoinProj

#check @TopComb.JoinBorel.comparisonBase
/--
info: 'TopComb.JoinBorel.comparisonBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.comparisonBase

#check @TopComb.JoinBorel.comparisonBase_proj
/--
info: 'TopComb.JoinBorel.comparisonBase_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.comparisonBase_proj

#check @TopComb.JoinBorel.isIso_comparisonBase
/--
info: 'TopComb.JoinBorel.isIso_comparisonBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_comparisonBase

#check @TopComb.JoinBorel.discreteComparison
/--
info: 'TopComb.JoinBorel.discreteComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discreteComparison

#check @TopComb.JoinBorel.isIso_discreteComparison
/--
info: 'TopComb.JoinBorel.isIso_discreteComparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_discreteComparison

#check @TopComb.JoinBorel.restrictMap
/--
info: 'TopComb.JoinBorel.restrictMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.restrictMap

#check @TopComb.JoinBorel.weakInducedPair
/--
info: 'TopComb.JoinBorel.weakInducedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.weakInducedPair

#check @TopComb.JoinBorel.discreteComparison_naturality
/--
info: 'TopComb.JoinBorel.discreteComparison_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discreteComparison_naturality

#check @TopComb.JoinBorel.discreteComparison_proj
/--
info: 'TopComb.JoinBorel.discreteComparison_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discreteComparison_proj

#check @TopComb.JoinBorel.pullbackCup_eq_cup
/--
info: 'TopComb.JoinBorel.pullbackCup_eq_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.pullbackCup_eq_cup

#check @TopComb.JoinBorel.discreteComparison_baseAct
/--
info: 'TopComb.JoinBorel.discreteComparison_baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discreteComparison_baseAct

#check @TopComb.JoinBorel.isClosed_subspaceRange
/--
info: 'TopComb.JoinBorel.isClosed_subspaceRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isClosed_subspaceRange

#check @TopComb.JoinBorel.isOpen_subspaceRange
/--
info: 'TopComb.JoinBorel.isOpen_subspaceRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isOpen_subspaceRange

#check @TopComb.JoinBorel.interiorSub
/--
info: 'TopComb.JoinBorel.interiorSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.interiorSub

#check @TopComb.JoinBorel.excisionMap
/--
info: 'TopComb.JoinBorel.excisionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.excisionMap

#check @TopComb.JoinBorel.isIso_excisionMap
/--
info: 'TopComb.JoinBorel.isIso_excisionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_excisionMap

#check @TopComb.JoinBorel.isIso_excisionMap_compl
/--
info: 'TopComb.JoinBorel.isIso_excisionMap_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_excisionMap_compl

#check @TopComb.pairLift
/--
info: 'TopComb.pairLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairLift

#check @TopComb.pairLift_right
/--
info: 'TopComb.pairLift_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairLift_right

#check @TopComb.smallModSecond
/--
info: 'TopComb.smallModSecond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallModSecond

#check @TopComb.firstPair
/--
info: 'TopComb.firstPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPair

#check @TopComb.firstPairIncl
/--
info: 'TopComb.firstPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPairIncl

#check @TopComb.firstPairInclusion
/--
info: 'TopComb.firstPairInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstPairInclusion

#check @TopComb.mem_range_firstPair_iff
/--
info: 'TopComb.mem_range_firstPair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_firstPair_iff

#check @TopComb.firstToSmall
/--
info: 'TopComb.firstToSmall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstToSmall

#check @TopComb.smallModIncl
/--
info: 'TopComb.smallModIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallModIncl

#check @TopComb.smallModTo
/--
info: 'TopComb.smallModTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallModTo

#check @TopComb.toSSetPair_map_ofSubsetMap_right
/--
info: 'TopComb.toSSetPair_map_ofSubsetMap_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSSetPair_map_ofSubsetMap_right

#check @TopComb.firstToSmall_comp_smallModIncl
/--
info: 'TopComb.firstToSmall_comp_smallModIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstToSmall_comp_smallModIncl

#check @TopComb.firstToSmall_comp_smallModTo
/--
info: 'TopComb.firstToSmall_comp_smallModTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.firstToSmall_comp_smallModTo

#check @TopComb.exists_relativeSimplex_equiv
/--
info: 'TopComb.exists_relativeSimplex_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relativeSimplex_equiv

#check @TopComb.shortExact_pairCochains
/--
info: 'TopComb.shortExact_pairCochains' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shortExact_pairCochains

#check @TopComb.smallDelta
/--
info: 'TopComb.smallDelta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallDelta

#check @TopComb.toSmallCohomology_delta
/--
info: 'TopComb.toSmallCohomology_delta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSmallCohomology_delta

#check @TopComb.injective_firstToSmall
/--
info: 'TopComb.injective_firstToSmall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_firstToSmall

#check @TopComb.isIso_smallModTo_left
/--
info: 'TopComb.isIso_smallModTo_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_smallModTo_left

#check @TopComb.isIso_firstPairInclusion
/--
info: 'TopComb.isIso_firstPairInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_firstPairInclusion

#check @TopComb.d_cupCochain_eq
/--
info: 'TopComb.d_cupCochain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.d_cupCochain_eq

#check @TopComb.smallModIncl_comp_pairToSmall
/--
info: 'TopComb.smallModIncl_comp_pairToSmall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallModIncl_comp_pairToSmall

#check @TopComb.smallSubcomplexTo_singularCohomologyπ
/--
info: 'TopComb.smallSubcomplexTo_singularCohomologyπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallSubcomplexTo_singularCohomologyπ

#check @TopComb.delta_eq_excisiveCup
/--
info: 'TopComb.delta_eq_excisiveCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.delta_eq_excisiveCup

#check @TopComb.subspaceInclusion
/--
info: 'TopComb.subspaceInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceInclusion

#check @TopComb.unionSequence
/--
info: 'TopComb.unionSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unionSequence

#check @TopComb.unionSequence_shortExact
/--
info: 'TopComb.unionSequence_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unionSequence_shortExact

#check @TopComb.unionSequenceMap
/--
info: 'TopComb.unionSequenceMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unionSequenceMap

#check @TopComb.quasiIso_unionSequenceMap_τ₃
/--
info: 'TopComb.quasiIso_unionSequenceMap_τ₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_unionSequenceMap_τ₃

#check @TopComb.isExcisiveFamily_pair_of_isIso
/--
info: 'TopComb.isExcisiveFamily_pair_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_pair_of_isIso

#check @TopComb.isIso_ofSubsetMap_of_homeomorph
/--
info: 'TopComb.isIso_ofSubsetMap_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_ofSubsetMap_of_homeomorph

#check @TopComb.isExcisiveFamily_pair_of_embeddings
/--
info: 'TopComb.isExcisiveFamily_pair_of_embeddings' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_pair_of_embeddings

#check @TopComb.IsExcisiveFamily.of_homeomorph
/--
info: 'TopComb.IsExcisiveFamily.of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveFamily.of_homeomorph

#check @TopComb.isIso_singularHomologyMap_of_deformation
/--
info: 'TopComb.isIso_singularHomologyMap_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_singularHomologyMap_of_deformation

#check @TopComb.isExcisiveFamily_pair_of_deformation
/--
info: 'TopComb.isExcisiveFamily_pair_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_pair_of_deformation

#check @TopComb.subspaceVal
/--
info: 'TopComb.subspaceVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subspaceVal

#check @TopComb.traceFamily
/--
info: 'TopComb.traceFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceFamily

#check @TopComb.mem_range_smallPair_iff
/--
info: 'TopComb.mem_range_smallPair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_range_smallPair_iff

#check @TopComb.map_mem_range_smallPair_iff
/--
info: 'TopComb.map_mem_range_smallPair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_range_smallPair_iff

#check @TopComb.smallPairMap_id_app
/--
info: 'TopComb.smallPairMap_id_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairMap_id_app

#check @TopComb.smallPair_comp_eq_zero
/--
info: 'TopComb.smallPair_comp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPair_comp_eq_zero

#check @TopComb.familySequence
/--
info: 'TopComb.familySequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySequence

#check @TopComb.familySequence_shortExact
/--
info: 'TopComb.familySequence_shortExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySequence_shortExact

#check @TopComb.isExcisiveFamily_single
/--
info: 'TopComb.isExcisiveFamily_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_single

#check @TopComb.quasiIso_smallPairMap
/--
info: 'TopComb.quasiIso_smallPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_smallPairMap

#check @TopComb.IsExcisiveFamily.of_quasiIso
/--
info: 'TopComb.IsExcisiveFamily.of_quasiIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveFamily.of_quasiIso

#check @TopComb.isExcisiveFamily_triple
/--
info: 'TopComb.isExcisiveFamily_triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_triple

#check @TopComb.vanishOn_pair
/--
info: 'TopComb.vanishOn_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishOn_pair

#check @TopComb.smallCohomology
/--
info: 'TopComb.smallCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallCohomology

#check @TopComb.toSmallCohomology
/--
info: 'TopComb.toSmallCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSmallCohomology

#check @TopComb.isIso_toSmallCohomology
/--
info: 'TopComb.isIso_toSmallCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_toSmallCohomology

#check @TopComb.injective_toSmallCohomology
/--
info: 'TopComb.injective_toSmallCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_toSmallCohomology

#check @TopComb.smallCohomologyMap
/--
info: 'TopComb.smallCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallCohomologyMap

#check @TopComb.toSmallCohomology_naturality
/--
info: 'TopComb.toSmallCohomology_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSmallCohomology_naturality

#check @TopComb.toSmallCohomology_refine
/--
info: 'TopComb.toSmallCohomology_refine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSmallCohomology_refine

#check @TopComb.homologyMap_linearYoneda_id
/--
info: 'TopComb.homologyMap_linearYoneda_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_linearYoneda_id

#check @TopComb.excisiveCup
/--
info: 'TopComb.excisiveCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excisiveCup

#check @TopComb.toSmallCohomology_excisiveCup
/--
info: 'TopComb.toSmallCohomology_excisiveCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toSmallCohomology_excisiveCup

#check @TopComb.excisiveCup_naturality
/--
info: 'TopComb.excisiveCup_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excisiveCup_naturality

#check @TopComb.singularCohomologyMap_excisiveCup_eq_singularCup
/--
info: 'TopComb.singularCohomologyMap_excisiveCup_eq_singularCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyMap_excisiveCup_eq_singularCup

#check @TopComb.singularCohomologyπ_excisiveCup
/--
info: 'TopComb.singularCohomologyπ_excisiveCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCohomologyπ_excisiveCup

#check @TopComb.excisiveCup_assoc
/--
info: 'TopComb.excisiveCup_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excisiveCup_assoc

#check @TopComb.singularCup_excisiveCup
/--
info: 'TopComb.singularCup_excisiveCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularCup_excisiveCup

#check @TopComb.excisiveCup_gradedComm
/--
info: 'TopComb.excisiveCup_gradedComm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.excisiveCup_gradedComm

#check @TopComb.VanishOn
/--
info: 'TopComb.VanishOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishOn

#check @TopComb.VanishOn.comp_diagonal_eq_zero
/--
info: 'TopComb.VanishOn.comp_diagonal_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishOn.comp_diagonal_eq_zero

#check @TopComb.familyDiagonal
/--
info: 'TopComb.familyDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyDiagonal

#check @TopComb.familyDiagonal_comp
/--
info: 'TopComb.familyDiagonal_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyDiagonal_comp

#check @TopComb.familyDiagonal_naturality
/--
info: 'TopComb.familyDiagonal_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyDiagonal_naturality

#check @TopComb.chainComplexMap_id_comp
/--
info: 'TopComb.chainComplexMap_id_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexMap_id_comp

#check @TopComb.chainComplexMap_map_id_comp
/--
info: 'TopComb.chainComplexMap_map_id_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexMap_map_id_comp

#check @TopComb.chainComplexπ_comp_pairToSmall
/--
info: 'TopComb.chainComplexπ_comp_pairToSmall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexπ_comp_pairToSmall

#check @TopComb.chainComplexπ_comp_smallPairTo
/--
info: 'TopComb.chainComplexπ_comp_smallPairTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexπ_comp_smallPairTo

#check @TopComb.pairToSmall_comp_familyDiagonal
/--
info: 'TopComb.pairToSmall_comp_familyDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSmall_comp_familyDiagonal

#check @TopComb.vanishOn_id_chainComplexπ
/--
info: 'TopComb.vanishOn_id_chainComplexπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vanishOn_id_chainComplexπ

#check @TopComb.singularChainComplexπ_comp_rightDiagonal
/--
info: 'TopComb.singularChainComplexπ_comp_rightDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularChainComplexπ_comp_rightDiagonal

#check @TopComb.epi_chainComplexπ
/--
info: 'TopComb.epi_chainComplexπ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.epi_chainComplexπ

#check @TopComb.smallPairTo_comp_rightDiagonal
/--
info: 'TopComb.smallPairTo_comp_rightDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairTo_comp_rightDiagonal

#check @TopComb.chainComplexMap_comp_chainComplexπ_eq_zero
/--
info: 'TopComb.chainComplexMap_comp_chainComplexπ_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexMap_comp_chainComplexπ_eq_zero

#check @TopComb.VanishOn.symm
/--
info: 'TopComb.VanishOn.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.VanishOn.symm

#check @TopComb.comp_koszulHomotopy_comp_eq_zero
/--
info: 'TopComb.comp_koszulHomotopy_comp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_koszulHomotopy_comp_eq_zero

#check @TopComb.familyDiagonalHomotopy
/--
info: 'TopComb.familyDiagonalHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyDiagonalHomotopy

#check @TopComb.cupCochain_assoc_of_comp_diagonal
/--
info: 'TopComb.cupCochain_assoc_of_comp_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cupCochain_assoc_of_comp_diagonal

#check @TopComb.cup_assoc_of_comp_diagonal
/--
info: 'TopComb.cup_assoc_of_comp_diagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cup_assoc_of_comp_diagonal

#check @TopComb.bijective_toModule_lift_of_basis
/--
info: 'TopComb.bijective_toModule_lift_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toModule_lift_of_basis

#check @TopComb.bijective_toModule_of_pairLerayHirsch
/--
info: 'TopComb.bijective_toModule_of_pairLerayHirsch' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toModule_of_pairLerayHirsch

#check @TopComb.exists_tensorEquiv_of_basis
/--
info: 'TopComb.exists_tensorEquiv_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tensorEquiv_of_basis

#check @TopComb.JoinBorel.IsFiberExtension
/--
info: 'TopComb.JoinBorel.IsFiberExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsFiberExtension

#check @TopComb.JoinBorel.isFiberExtension_congr
/--
info: 'TopComb.JoinBorel.isFiberExtension_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isFiberExtension_congr

#check @TopComb.JoinBorel.extensionMap
/--
info: 'TopComb.JoinBorel.extensionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.extensionMap

#check @TopComb.JoinBorel.extensionMap_tmul
/--
info: 'TopComb.JoinBorel.extensionMap_tmul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.extensionMap_tmul

#check @TopComb.JoinBorel.extensionMap_baseAct
/--
info: 'TopComb.JoinBorel.extensionMap_baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.extensionMap_baseAct

#check @TopComb.JoinBorel.bijective_pairLerayHirsch_of_isFiberExtension
/--
info: 'TopComb.JoinBorel.bijective_pairLerayHirsch_of_isFiberExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_pairLerayHirsch_of_isFiberExtension

#check @TopComb.JoinBorel.bijective_extensionMap
/--
info: 'TopComb.JoinBorel.bijective_extensionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_extensionMap

#check @TopComb.JoinBorel.exists_extensionEquiv
/--
info: 'TopComb.JoinBorel.exists_extensionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_extensionEquiv

#check @TopComb.JoinBorel.exists_isFiberExtension
/--
info: 'TopComb.JoinBorel.exists_isFiberExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_isFiberExtension

#check @TopComb.JoinBorel.IsFiberExtension.surjective
/--
info: 'TopComb.JoinBorel.IsFiberExtension.surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsFiberExtension.surjective

#check @TopComb.JoinBorel.orbitIncl
/--
info: 'TopComb.JoinBorel.orbitIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.orbitIncl

#check @TopComb.JoinBorel.isEmbedding_orbitIncl
/--
info: 'TopComb.JoinBorel.isEmbedding_orbitIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isEmbedding_orbitIncl

#check @TopComb.JoinBorel.orbitPair
/--
info: 'TopComb.JoinBorel.orbitPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.orbitPair

#check @TopComb.JoinBorel.toOrbit
/--
info: 'TopComb.JoinBorel.toOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toOrbit

#check @TopComb.JoinBorel.toOrbitPair
/--
info: 'TopComb.JoinBorel.toOrbitPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toOrbitPair

#check @TopComb.JoinBorel.orbitPairMap
/--
info: 'TopComb.JoinBorel.orbitPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.orbitPairMap

#check @TopComb.JoinBorel.toOrbitPair_naturality
/--
info: 'TopComb.JoinBorel.toOrbitPair_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toOrbitPair_naturality

#check @TopComb.JoinBorel.exists_homotopyEquiv_toOrbit
/--
info: 'TopComb.JoinBorel.exists_homotopyEquiv_toOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopyEquiv_toOrbit

#check @TopComb.JoinBorel.isNumerablePrincipal_of_free
/--
info: 'TopComb.JoinBorel.isNumerablePrincipal_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isNumerablePrincipal_of_free

#check @TopComb.JoinBorel.isIso_toOrbitPair
/--
info: 'TopComb.JoinBorel.isIso_toOrbitPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_toOrbitPair

#check @TopComb.JoinBorel.orbitClassifyingMap
/--
info: 'TopComb.JoinBorel.orbitClassifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.orbitClassifyingMap

#check @TopComb.JoinBorel.homotopic_orbitClassifyingMap
/--
info: 'TopComb.JoinBorel.homotopic_orbitClassifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.homotopic_orbitClassifyingMap

#check @TopComb.JoinBorel.toOrbitPair_cup
/--
info: 'TopComb.JoinBorel.toOrbitPair_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toOrbitPair_cup

#check @TopComb.MilnorJoin.mapHom_id
/--
info: 'TopComb.MilnorJoin.mapHom_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.mapHom_id

#check @TopComb.MilnorJoin.mapHom_comp
/--
info: 'TopComb.MilnorJoin.mapHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.mapHom_comp

#check @TopComb.JoinBorel.change
/--
info: 'TopComb.JoinBorel.change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.change

#check @TopComb.JoinBorel.change_mk
/--
info: 'TopComb.JoinBorel.change_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.change_mk

#check @TopComb.JoinBorel.proj_comp_change
/--
info: 'TopComb.JoinBorel.proj_comp_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.proj_comp_change

#check @TopComb.JoinBorel.change_id
/--
info: 'TopComb.JoinBorel.change_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.change_id

#check @TopComb.JoinBorel.changePair
/--
info: 'TopComb.JoinBorel.changePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair

#check @TopComb.JoinBorel.changePair_fst
/--
info: 'TopComb.JoinBorel.changePair_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_fst

#check @TopComb.JoinBorel.changePair_snd
/--
info: 'TopComb.JoinBorel.changePair_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_snd

#check @TopComb.JoinBorel.changePair_projHom
/--
info: 'TopComb.JoinBorel.changePair_projHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_projHom

#check @TopComb.JoinBorel.changePair_comp
/--
info: 'TopComb.JoinBorel.changePair_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_comp

#check @TopComb.JoinBorel.changePair_id
/--
info: 'TopComb.JoinBorel.changePair_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_id

#check @TopComb.JoinBorel.changePair_congr
/--
info: 'TopComb.JoinBorel.changePair_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_congr

#check @TopComb.JoinBorel.exists_homotopy_change
/--
info: 'TopComb.JoinBorel.exists_homotopy_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopy_change

#check @TopComb.JoinBorel.singularCohomologyMap_changePair_eq
/--
info: 'TopComb.JoinBorel.singularCohomologyMap_changePair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyMap_changePair_eq

#check @TopComb.JoinBorel.inducedPair
/--
info: 'TopComb.JoinBorel.inducedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inducedPair

#check @TopComb.JoinBorel.inducedPair_fst
/--
info: 'TopComb.JoinBorel.inducedPair_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inducedPair_fst

#check @TopComb.JoinBorel.inducedPair_projHom
/--
info: 'TopComb.JoinBorel.inducedPair_projHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inducedPair_projHom

#check @TopComb.JoinBorel.inducedPair_id
/--
info: 'TopComb.JoinBorel.inducedPair_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inducedPair_id

#check @TopComb.JoinBorel.inducedPair_comp
/--
info: 'TopComb.JoinBorel.inducedPair_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inducedPair_comp

#check @TopComb.JoinBorel.exists_fiberHomotopyEquiv
/--
info: 'TopComb.JoinBorel.exists_fiberHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_fiberHomotopyEquiv

#check @TopComb.JoinBorel.exists_homotopyEquiv_induced
/--
info: 'TopComb.JoinBorel.exists_homotopyEquiv_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopyEquiv_induced

#check @TopComb.JoinBorel.isIso_inducedPair
/--
info: 'TopComb.JoinBorel.isIso_inducedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_inducedPair

#check @TopComb.JoinBorel.subspaceRange
/--
info: 'TopComb.JoinBorel.subspaceRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.subspaceRange

#check @TopComb.JoinBorel.subspaceRange_mono
/--
info: 'TopComb.JoinBorel.subspaceRange_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.subspaceRange_mono

#check @TopComb.JoinBorel.IsExcisive
/--
info: 'TopComb.JoinBorel.IsExcisive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsExcisive

#check @TopComb.JoinBorel.IsExcisiveTriple
/--
info: 'TopComb.JoinBorel.IsExcisiveTriple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsExcisiveTriple

#check @TopComb.JoinBorel.IsExcisive.symm
/--
info: 'TopComb.JoinBorel.IsExcisive.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsExcisive.symm

#check @TopComb.JoinBorel.isExcisive_of_le
/--
info: 'TopComb.JoinBorel.isExcisive_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisive_of_le

#check @TopComb.JoinBorel.isExcisive_of_ge
/--
info: 'TopComb.JoinBorel.isExcisive_of_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisive_of_ge

#check @TopComb.JoinBorel.isExcisiveTriple_self
/--
info: 'TopComb.JoinBorel.isExcisiveTriple_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisiveTriple_self

#check @TopComb.JoinBorel.toRange
/--
info: 'TopComb.JoinBorel.toRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toRange

#check @TopComb.JoinBorel.fromRange
/--
info: 'TopComb.JoinBorel.fromRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fromRange

#check @TopComb.JoinBorel.fromRange_toRange
/--
info: 'TopComb.JoinBorel.fromRange_toRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fromRange_toRange

#check @TopComb.JoinBorel.toRange_fromRange
/--
info: 'TopComb.JoinBorel.toRange_fromRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toRange_fromRange

#check @TopComb.JoinBorel.toRange_naturality
/--
info: 'TopComb.JoinBorel.toRange_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toRange_naturality

#check @TopComb.JoinBorel.fromRange_naturality
/--
info: 'TopComb.JoinBorel.fromRange_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fromRange_naturality

#check @TopComb.JoinBorel.relativeCup
/--
info: 'TopComb.JoinBorel.relativeCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup

#check @TopComb.JoinBorel.relativeCup_apply
/--
info: 'TopComb.JoinBorel.relativeCup_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_apply

#check @TopComb.JoinBorel.relativeCup_naturality
/--
info: 'TopComb.JoinBorel.relativeCup_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_naturality

#check @TopComb.JoinBorel.relativeCup_change
/--
info: 'TopComb.JoinBorel.relativeCup_change' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_change

#check @TopComb.JoinBorel.relOfLE
/--
info: 'TopComb.JoinBorel.relOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relOfLE

#check @TopComb.JoinBorel.relativeCup_relOfLE
/--
info: 'TopComb.JoinBorel.relativeCup_relOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_relOfLE

#check @TopComb.JoinBorel.singularCohomologyπ_toRange
/--
info: 'TopComb.JoinBorel.singularCohomologyπ_toRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyπ_toRange

#check @TopComb.JoinBorel.singularCohomologyπ_fromRange
/--
info: 'TopComb.JoinBorel.singularCohomologyπ_fromRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.singularCohomologyπ_fromRange

#check @TopComb.JoinBorel.fromRange_cup
/--
info: 'TopComb.JoinBorel.fromRange_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fromRange_cup

#check @TopComb.JoinBorel.toRange_cup
/--
info: 'TopComb.JoinBorel.toRange_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toRange_cup

#check @TopComb.JoinBorel.forget_relativeCup
/--
info: 'TopComb.JoinBorel.forget_relativeCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.forget_relativeCup

#check @TopComb.JoinBorel.rel_relativeCup
/--
info: 'TopComb.JoinBorel.rel_relativeCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.rel_relativeCup

#check @TopComb.JoinBorel.relativeCup_of_le
/--
info: 'TopComb.JoinBorel.relativeCup_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_of_le

#check @TopComb.JoinBorel.relativeCup_cup_left
/--
info: 'TopComb.JoinBorel.relativeCup_cup_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_cup_left

#check @TopComb.JoinBorel.relativeCup_comm
/--
info: 'TopComb.JoinBorel.relativeCup_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_comm

#check @TopComb.JoinBorel.relativeCup_assoc
/--
info: 'TopComb.JoinBorel.relativeCup_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_assoc

#check @TopComb.JoinBorel.relativeCup_cup_right
/--
info: 'TopComb.JoinBorel.relativeCup_cup_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.relativeCup_cup_right

#check @TopComb.JoinBorel.traceIn
/--
info: 'TopComb.JoinBorel.traceIn' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.traceIn

#check @TopComb.JoinBorel.mem_traceIn
/--
info: 'TopComb.JoinBorel.mem_traceIn' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mem_traceIn

#check @TopComb.JoinBorel.preimage_incl_subspaceRange
/--
info: 'TopComb.JoinBorel.preimage_incl_subspaceRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.preimage_incl_subspaceRange

#check @TopComb.JoinBorel.isExcisiveFamily_subspaceRange_of_isOpen
/--
info: 'TopComb.JoinBorel.isExcisiveFamily_subspaceRange_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisiveFamily_subspaceRange_of_isOpen

#check @TopComb.JoinBorel.isExcisive_of_isOpen
/--
info: 'TopComb.JoinBorel.isExcisive_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisive_of_isOpen

#check @TopComb.JoinBorel.isExcisiveTriple_of_isOpen
/--
info: 'TopComb.JoinBorel.isExcisiveTriple_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isExcisiveTriple_of_isOpen

#check @TopComb.JoinBorel.baseAct
/--
info: 'TopComb.JoinBorel.baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseAct

#check @TopComb.JoinBorel.baseAct_apply
/--
info: 'TopComb.JoinBorel.baseAct_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseAct_apply

#check @TopComb.JoinBorel.baseAct_one
/--
info: 'TopComb.JoinBorel.baseAct_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseAct_one

#check @TopComb.JoinBorel.baseAct_cup
/--
info: 'TopComb.JoinBorel.baseAct_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseAct_cup

#check @TopComb.JoinBorel.changePair_baseAct
/--
info: 'TopComb.JoinBorel.changePair_baseAct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.changePair_baseAct

#check @TopComb.JoinBorel.restrictSub
/--
info: 'TopComb.JoinBorel.restrictSub' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.restrictSub

#check @TopComb.JoinBorel.restrictionPair
/--
info: 'TopComb.JoinBorel.restrictionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.restrictionPair

#check @TopComb.JoinBorel.subgroupInclusionOfLE
/--
info: 'TopComb.JoinBorel.subgroupInclusionOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.subgroupInclusionOfLE

#check @TopComb.JoinBorel.restrictionPairOfLE
/--
info: 'TopComb.JoinBorel.restrictionPairOfLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.restrictionPairOfLE

#check @TopComb.JoinBorel.restrictionPair_trans
/--
info: 'TopComb.JoinBorel.restrictionPair_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.restrictionPair_trans

#check @TopComb.JoinBorel.isInducedSpace_prod
/--
info: 'TopComb.JoinBorel.isInducedSpace_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isInducedSpace_prod

#check @TopComb.JoinBorel.inductionPair_comp_inducedPair
/--
info: 'TopComb.JoinBorel.inductionPair_comp_inducedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inductionPair_comp_inducedPair

#check @TopComb.smallPair
/--
info: 'TopComb.smallPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPair

#check @TopComb.SSetPair.hom_ext_right
/--
info: 'TopComb.SSetPair.hom_ext_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SSetPair.hom_ext_right

#check @TopComb.smallPairMap
/--
info: 'TopComb.smallPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairMap

#check @TopComb.smallPairMap_right
/--
info: 'TopComb.smallPairMap_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairMap_right

#check @TopComb.mono_subtypeVal
/--
info: 'TopComb.mono_subtypeVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mono_subtypeVal

#check @TopComb.smallSingularSubcomplex_le_range
/--
info: 'TopComb.smallSingularSubcomplex_le_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallSingularSubcomplex_le_range

#check @TopComb.smallSubcomplexTo
/--
info: 'TopComb.smallSubcomplexTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallSubcomplexTo

#check @TopComb.smallSubcomplexTo_comp
/--
info: 'TopComb.smallSubcomplexTo_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallSubcomplexTo_comp

#check @TopComb.smallPairTo
/--
info: 'TopComb.smallPairTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairTo

#check @TopComb.smallPairTo_right
/--
info: 'TopComb.smallPairTo_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairTo_right

#check @TopComb.smallPairMap_comp_smallPairTo
/--
info: 'TopComb.smallPairMap_comp_smallPairTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairMap_comp_smallPairTo

#check @TopComb.pairToSmall
/--
info: 'TopComb.pairToSmall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSmall

#check @TopComb.pairToSmall_right
/--
info: 'TopComb.pairToSmall_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSmall_right

#check @TopComb.pairToSmall_comp_smallPairTo
/--
info: 'TopComb.pairToSmall_comp_smallPairTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairToSmall_comp_smallPairTo

#check @TopComb.smallPairMap_id_comp_smallPairTo
/--
info: 'TopComb.smallPairMap_id_comp_smallPairTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairMap_id_comp_smallPairTo

#check @TopComb.isIso_smallPairMap_id
/--
info: 'TopComb.isIso_smallPairMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_smallPairMap_id

#check @TopComb.smallPairTo_pair
/--
info: 'TopComb.smallPairTo_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallPairTo_pair

#check @TopComb.IsExcisiveFamily
/--
info: 'TopComb.IsExcisiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveFamily

#check @TopComb.isExcisiveFamily_pair_iff
/--
info: 'TopComb.isExcisiveFamily_pair_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_pair_iff

#check @TopComb.IsExcisiveFamily.reindex
/--
info: 'TopComb.IsExcisiveFamily.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveFamily.reindex

#check @TopComb.IsExcisiveFamily.pair_symm
/--
info: 'TopComb.IsExcisiveFamily.pair_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsExcisiveFamily.pair_symm

#check @TopComb.isExcisiveFamily_of_isOpen
/--
info: 'TopComb.isExcisiveFamily_of_isOpen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExcisiveFamily_of_isOpen

#check @TopComb.quasiIso_of_isExcisiveFamily
/--
info: 'TopComb.quasiIso_of_isExcisiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quasiIso_of_isExcisiveFamily

#check @TopComb.isIso_homologyMap_of_isExcisiveFamily
/--
info: 'TopComb.isIso_homologyMap_of_isExcisiveFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_homologyMap_of_isExcisiveFamily

#check @TopComb.JoinBorel.isNumerablePrincipal_subgroup_of_isClosed
/--
info: 'TopComb.JoinBorel.isNumerablePrincipal_subgroup_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isNumerablePrincipal_subgroup_of_isClosed

#check @TopComb.JoinBorel.subgroupJoinMap
/--
info: 'TopComb.JoinBorel.subgroupJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.subgroupJoinMap

#check @TopComb.JoinBorel.exists_inverse_subgroupJoinMap
/--
info: 'TopComb.JoinBorel.exists_inverse_subgroupJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_inverse_subgroupJoinMap

#check @TopComb.JoinBorel.SubgroupSpace
/--
info: 'TopComb.JoinBorel.SubgroupSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.SubgroupSpace

#check @TopComb.JoinBorel.toSubgroupSpace
/--
info: 'TopComb.JoinBorel.toSubgroupSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.toSubgroupSpace

#check @TopComb.JoinBorel.exists_homotopyEquiv_subgroupModel
/--
info: 'TopComb.JoinBorel.exists_homotopyEquiv_subgroupModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopyEquiv_subgroupModel

#check @TopComb.JoinBorel.IsInducedSpace
/--
info: 'TopComb.JoinBorel.IsInducedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace

#check @TopComb.JoinBorel.isInducedSpace_twistedProduct
/--
info: 'TopComb.JoinBorel.isInducedSpace_twistedProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isInducedSpace_twistedProduct

#check @TopComb.JoinBorel.inducedSub
/--
info: 'TopComb.JoinBorel.inducedSub' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.inducedSub

#check @TopComb.JoinBorel.mem_inducedSub
/--
info: 'TopComb.JoinBorel.mem_inducedSub' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mem_inducedSub

#check @TopComb.JoinBorel.IsInducedSpace.mem_inducedSub_iff
/--
info: 'TopComb.JoinBorel.IsInducedSpace.mem_inducedSub_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace.mem_inducedSub_iff

#check @TopComb.JoinBorel.IsInducedSpace.inducedSub
/--
info: 'TopComb.JoinBorel.IsInducedSpace.inducedSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace.inducedSub

#check @TopComb.JoinBorel.IsInducedSpace.exists_homeomorph
/--
info: 'TopComb.JoinBorel.IsInducedSpace.exists_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace.exists_homeomorph

#check @TopComb.JoinBorel.IsInducedSpace.exists_homotopyEquiv
/--
info: 'TopComb.JoinBorel.IsInducedSpace.exists_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace.exists_homotopyEquiv

#check @TopComb.JoinBorel.IsInducedSpace.inductionPair
/--
info: 'TopComb.JoinBorel.IsInducedSpace.inductionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace.inductionPair

#check @TopComb.JoinBorel.IsInducedSpace.isIso_inductionPair
/--
info: 'TopComb.JoinBorel.IsInducedSpace.isIso_inductionPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.IsInducedSpace.isIso_inductionPair

#check @TopComb.JoinBorel.vecProj
/--
info: 'TopComb.JoinBorel.vecProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.vecProj

#check @TopComb.JoinBorel.nonzeroSub
/--
info: 'TopComb.JoinBorel.nonzeroSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonzeroSub

#check @TopComb.JoinBorel.joinNumeration
/--
info: 'TopComb.JoinBorel.joinNumeration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.joinNumeration

#check @TopComb.JoinBorel.vectorBundle
/--
info: 'TopComb.JoinBorel.vectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.vectorBundle

#check @TopComb.JoinBorel.swapHomeomorph
/--
info: 'TopComb.JoinBorel.swapHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.swapHomeomorph

#check @TopComb.JoinBorel.totalSpaceHomeomorph
/--
info: 'TopComb.JoinBorel.totalSpaceHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.totalSpaceHomeomorph

#check @TopComb.JoinBorel.totalSpaceHomeomorph_mk
/--
info: 'TopComb.JoinBorel.totalSpaceHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.totalSpaceHomeomorph_mk

#check @TopComb.JoinBorel.thomPairHom
/--
info: 'TopComb.JoinBorel.thomPairHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.thomPairHom

#check @TopComb.JoinBorel.thomPairIso
/--
info: 'TopComb.JoinBorel.thomPairIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.thomPairIso

#check @TopComb.JoinBorel.thomPairIso_hom_proj
/--
info: 'TopComb.JoinBorel.thomPairIso_hom_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.thomPairIso_hom_proj

#check @TopComb.JoinBorel.bijective_thomMap_vectorBundle
/--
info: 'TopComb.JoinBorel.bijective_thomMap_vectorBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_thomMap_vectorBundle

#check @TopComb.JoinBorel.exists_bijective_thom
/--
info: 'TopComb.JoinBorel.exists_bijective_thom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_bijective_thom

#check @TopComb.JoinBorel.discSub
/--
info: 'TopComb.JoinBorel.discSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discSub

#check @TopComb.JoinBorel.sphereSub
/--
info: 'TopComb.JoinBorel.sphereSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.sphereSub

#check @TopComb.JoinBorel.discProj
/--
info: 'TopComb.JoinBorel.discProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discProj

#check @TopComb.JoinBorel.sphereSub_le
/--
info: 'TopComb.JoinBorel.sphereSub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.sphereSub_le

#check @TopComb.JoinBorel.discInclusion
/--
info: 'TopComb.JoinBorel.discInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discInclusion

#check @TopComb.JoinBorel.exists_homotopyEquiv_disc
/--
info: 'TopComb.JoinBorel.exists_homotopyEquiv_disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopyEquiv_disc

#check @TopComb.JoinBorel.exists_homotopyEquiv_sphere
/--
info: 'TopComb.JoinBorel.exists_homotopyEquiv_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopyEquiv_sphere

#check @TopComb.JoinBorel.isIso_discInclusion
/--
info: 'TopComb.JoinBorel.isIso_discInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_discInclusion

#check @TopComb.JoinBorel.exists_bijective_thom_disc
/--
info: 'TopComb.JoinBorel.exists_bijective_thom_disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_bijective_thom_disc

#check @TopComb.forgetEquiv
/--
info: 'TopComb.forgetEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forgetEquiv

#check @TopComb.forgetEquiv_apply
/--
info: 'TopComb.forgetEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forgetEquiv_apply

#check @TopComb.bijective_forget_of_isEmpty
/--
info: 'TopComb.bijective_forget_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_forget_of_isEmpty

#check @TopComb.exists_absoluteTensorEquiv_of_basis
/--
info: 'TopComb.exists_absoluteTensorEquiv_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_absoluteTensorEquiv_of_basis

#check @TopComb.JoinBorel.nonempty_milnorJoin
/--
info: 'TopComb.JoinBorel.nonempty_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonempty_milnorJoin

#check @TopComb.JoinBorel.fiberIncl
/--
info: 'TopComb.JoinBorel.fiberIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fiberIncl

#check @TopComb.JoinBorel.exists_absoluteExtensionEquiv
/--
info: 'TopComb.JoinBorel.exists_absoluteExtensionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_absoluteExtensionEquiv

#check @TopComb.JoinBorel.trivialProj
/--
info: 'TopComb.JoinBorel.trivialProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialProj

#check @TopComb.JoinBorel.trivialProj_mk
/--
info: 'TopComb.JoinBorel.trivialProj_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialProj_mk

#check @TopComb.JoinBorel.trivialHomeomorph
/--
info: 'TopComb.JoinBorel.trivialHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialHomeomorph

#check @TopComb.JoinBorel.trivialPair
/--
info: 'TopComb.JoinBorel.trivialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialPair

#check @TopComb.JoinBorel.fiberAt_trivialPair
/--
info: 'TopComb.JoinBorel.fiberAt_trivialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.fiberAt_trivialPair

#check @TopComb.JoinBorel.isFiberExtension_trivialPair
/--
info: 'TopComb.JoinBorel.isFiberExtension_trivialPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isFiberExtension_trivialPair

#check @TopComb.JoinBorel.bijective_trivialKunneth
/--
info: 'TopComb.JoinBorel.bijective_trivialKunneth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_trivialKunneth

#check @TopComb.JoinBorel.exists_trivialKunnethEquiv
/--
info: 'TopComb.JoinBorel.exists_trivialKunnethEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_trivialKunnethEquiv

#check @TopComb.JoinBorel.exists_kunnethAlgebraEquiv
/--
info: 'TopComb.JoinBorel.exists_kunnethAlgebraEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_kunnethAlgebraEquiv

#check @TopComb.JoinBorel.trivialIso
/--
info: 'TopComb.JoinBorel.trivialIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.trivialIso

#check @TopComb.JoinBorel.bijective_kunnethCup_trivial
/--
info: 'TopComb.JoinBorel.bijective_kunnethCup_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_kunnethCup_trivial
