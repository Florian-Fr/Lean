module

import TopComb.StageLocalization.SupportedClasses
import TopComb.StageLocalization.Tubes
import TopComb.StageLocalization.Stage
import TopComb.StageLocalization.WeightFunctions
import TopComb.StageLocalization.Nilpotency
import TopComb.StageLocalization.Injectivity
import TopComb.StageLocalization.SphereProducts
import TopComb.StageLocalization.Formula
import TopComb.StageLocalization.Submanifold
import TopComb.StageLocalization.Representations
import TopComb.StageLocalization.IsolatedPoints
import TopComb.StageLocalization.SphereRotation
import TopComb.StageLocalization.SphereMass
import TopComb.StageLocalization.EulerInverse
import TopComb.StageLocalization.SmoothTubes
import TopComb.StageLocalization.FixedSets
import TopComb.StageLocalization.FixedTubes
import TopComb.StageLocalization.WeightSpaces
import TopComb.StageLocalization.WeightFrames
import TopComb.StageLocalization.SubspaceFamilies
import TopComb.StageLocalization.WeightSplitting
import TopComb.StageLocalization.StageBundles
import TopComb.StageLocalization.StageChern
import TopComb.StageLocalization.NormalTubes

/-! # Axiom audit of the library: localization at the fixed points of a circle action

Checks that the results of `TopComb/StageLocalization/` on the localization formula for circle
actions at a finite stage of the Borel construction depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/StageLocalization.lean`. -/

/-- info: 'TopComb.StageLocalization.pull_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_comp

/-- info: 'TopComb.StageLocalization.pull_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_id

/-- info: 'TopComb.StageLocalization.pull_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_eq_of_homotopic

/-- info: 'TopComb.StageLocalization.pull_cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_cup

/-- info: 'TopComb.StageLocalization.mapsTo_compl_of_preimage' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mapsTo_compl_of_preimage

/-- info: 'TopComb.StageLocalization.supportMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportMap_fst

/-- info: 'TopComb.StageLocalization.supportPull_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportPull_comp

/-- info: 'TopComb.StageLocalization.forget_supportPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.forget_supportPull

/-- info: 'TopComb.StageLocalization.pull_forget_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_forget_eq_zero

/-- info: 'TopComb.StageLocalization.supportCup_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportCup_add

/-- info: 'TopComb.StageLocalization.supportCup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportCup_smul

/-- info: 'TopComb.StageLocalization.supportPull_supportCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportPull_supportCup

/-- info: 'TopComb.StageLocalization.forget_supportCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.forget_supportCup

/-- info: 'TopComb.StageLocalization.bijective_supportPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.bijective_supportPull

/-- info: 'TopComb.StageLocalization.Tube.embed_mem_range_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.embed_mem_range_core

/-- info: 'TopComb.StageLocalization.Tube.pull_proj_pull_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_proj_pull_zero

/-- info: 'TopComb.StageLocalization.Tube.pull_zero_pull_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_zero_pull_proj

/-- info: 'TopComb.StageLocalization.Tube.pull_embed_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_embed_eq_zero

/-- info: 'TopComb.StageLocalization.Tube.bijective_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.bijective_restrict

/-- info: 'TopComb.StageLocalization.Tube.supportPull_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.supportPull_extend

/-- info: 'TopComb.StageLocalization.Tube.extend_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.extend_eq

/-- info: 'TopComb.StageLocalization.Tube.push_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.push_apply

/-- info: 'TopComb.StageLocalization.Tube.pull_embed_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_embed_push

/-- info: 'TopComb.StageLocalization.Tube.pull_core_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_core_push

/-- info: 'TopComb.StageLocalization.Tube.pull_push_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_push_eq_zero

/-- info: 'TopComb.StageLocalization.Tube.pull_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.pull_push

/-- info: 'TopComb.StageLocalization.Tube.euler_supportPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.Tube.euler_supportPull

/-- info: 'TopComb.StageLocalization.pull_core_sum_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_core_sum_push

/-- info: 'TopComb.StageLocalization.eq_sum_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.eq_sum_push

/-- info: 'TopComb.StageLocalization.stageMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageMap_mk

/-- info: 'TopComb.StageLocalization.stageMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageMap_comp

/-- info: 'TopComb.StageLocalization.stageMk_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageMk_mem_range

/-- info: 'TopComb.StageLocalization.injective_stageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.injective_stageMap

/-- info: 'TopComb.StageLocalization.isOpenEmbedding_stageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isOpenEmbedding_stageMap

/-- info: 'TopComb.StageLocalization.isClosed_range_stageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isClosed_range_stageMap

/-- info: 'TopComb.StageLocalization.stageMap_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageMap_homotopic

/-- info: 'TopComb.StageLocalization.stageMap_comp_fiberIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageMap_comp_fiberIncl

/-- info: 'TopComb.StageLocalization.EquivariantTube.core_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.core_smul

/-- info: 'TopComb.StageLocalization.EquivariantTube.stage_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.stage_core

/-- info: 'TopComb.StageLocalization.EquivariantTube.stageMk_mem_range_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.stageMk_mem_range_core

/-- info: 'TopComb.StageLocalization.EquivariantTube.stageMk_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.stageMk_mem_support

/-- info: 'TopComb.StageLocalization.EquivariantTube.pull_fiberIncl_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.pull_fiberIncl_push

/-- info: 'TopComb.StageLocalization.continuous_orbitFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.continuous_orbitFunction

/-- info: 'TopComb.StageLocalization.continuous_weightFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.continuous_weightFunction

/-- info: 'TopComb.StageLocalization.exists_toCircle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_toCircle_eq

/-- info: 'TopComb.StageLocalization.weightFunction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.weightFunction_smul

/-- info: 'TopComb.StageLocalization.eq_const_of_fourierCoeff_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.eq_const_of_fourierCoeff_eq_zero

/-- info: 'TopComb.StageLocalization.exists_equivariant_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_equivariant_ne_zero

/-- info: 'TopComb.StageLocalization.exists_finite_weight_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_finite_weight_cover

/-- info: 'TopComb.StageLocalization.VanishesOn.pull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.VanishesOn.pull_eq_zero

/-- info: 'TopComb.StageLocalization.VanishesOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.VanishesOn.mono

/-- info: 'TopComb.StageLocalization.VanishesOn.eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.VanishesOn.eq_zero

/-- info: 'TopComb.StageLocalization.vanishesOn_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.vanishesOn_range

/-- info: 'TopComb.StageLocalization.vanishesOn_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.vanishesOn_iUnion

/-- info: 'TopComb.StageLocalization.VanishesOn.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.VanishesOn.cup

/-- info: 'TopComb.StageLocalization.cupPow_eq_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.cupPow_eq_zero_of_cover

/-- info: 'TopComb.StageLocalization.eq_zero_of_cupPow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.eq_zero_of_cupPow_eq_zero

/-- info: 'TopComb.StageLocalization.stageProj_comp_stageMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageProj_comp_stageMap

/-- info: 'TopComb.StageLocalization.pull_stageClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_stageClass

/-- info: 'TopComb.StageLocalization.nonempty_numeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.nonempty_numeration

/-- info: 'TopComb.StageLocalization.stageClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageClass_eq_zero

/-- info: 'TopComb.StageLocalization.eq_zero_of_cup_stageClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.eq_zero_of_cup_stageClass

/-- info: 'TopComb.StageLocalization.exists_eq_zero_of_pull_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_eq_zero_of_pull_core

/-- info: 'TopComb.StageLocalization.eq_zero_of_topSphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.eq_zero_of_topSphere_prod

/-- info: 'TopComb.StageLocalization.eq_zero_of_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.eq_zero_of_sphere_prod

/-- info: 'TopComb.StageLocalization.pull_fiberIncl_pull_stageProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_fiberIncl_pull_stageProj

/-- info: 'TopComb.StageLocalization.EquivariantTube.integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.integral_eq

/-- info: 'TopComb.StageLocalization.exists_eq_sum_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_eq_sum_push

/-- info: 'TopComb.StageLocalization.exists_sum_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_sum_integral_eq

/-- info: 'TopComb.StageLocalization.exists_sum_integral_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_sum_integral_eq_zero

/-- info: 'TopComb.StageLocalization.exists_sum_submanifold_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_sum_submanifold_eq

/-- info: 'TopComb.StageLocalization.exists_sum_submanifold_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_sum_submanifold_eq_zero

/-- info: 'TopComb.StageLocalization.forget_supportProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.forget_supportProd

/-- info: 'TopComb.StageLocalization.supportPull_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportPull_eq_of_homotopy

/-- info: 'TopComb.StageLocalization.bijective_forget_of_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.bijective_forget_of_univ

/-- info: 'TopComb.StageLocalization.smul_zero_powerRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.smul_zero_powerRep

/-- info: 'TopComb.StageLocalization.smul_zero_circleRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.smul_zero_circleRep

/-- info: 'TopComb.StageLocalization.stageMk_mem_stageSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageMk_mem_stageSet

/-- info: 'TopComb.StageLocalization.isClosed_stageSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isClosed_stageSet

/-- info: 'TopComb.StageLocalization.isOpen_stageSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isOpen_stageSet

/-- info: 'TopComb.StageLocalization.smul_mem_zero_circleRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.smul_mem_zero_circleRep

/-- info: 'TopComb.StageLocalization.smul_mem_zero_powerRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.smul_mem_zero_powerRep

/-- info: 'TopComb.StageLocalization.lineMap_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.lineMap_ne_zero

/-- info: 'TopComb.StageLocalization.lineMap_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.lineMap_mapsTo

/-- info: 'TopComb.StageLocalization.isLineEulerClass_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isLineEulerClass_smul

/-- info: 'TopComb.StageLocalization.forget_lineThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.forget_lineThom

/-- info: 'TopComb.StageLocalization.initMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.initMap_smul

/-- info: 'TopComb.StageLocalization.lastMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.lastMap_smul

/-- info: 'TopComb.StageLocalization.mem_stageSet_zero_of_init_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mem_stageSet_zero_of_init_last

/-- info: 'TopComb.StageLocalization.forget_universalThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.forget_universalThom

/-- info: 'TopComb.StageLocalization.fiberIncl_mem_stageSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fiberIncl_mem_stageSet

/-- info: 'TopComb.StageLocalization.supportPull_fiberIncl_universalThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportPull_fiberIncl_universalThom

/-- info: 'TopComb.StageLocalization.scaleRep_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.scaleRep_smul

/-- info: 'TopComb.StageLocalization.stageBase_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageBase_mem_support

/-- info: 'TopComb.StageLocalization.euler_pointThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.euler_pointThom

/-- info: 'TopComb.StageLocalization.fiberThom_pointThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fiberThom_pointThom

/-- info: 'TopComb.StageLocalization.integral_pointThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.integral_pointThom

/-- info: 'TopComb.StageLocalization.cup_classPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.cup_classPow

/-- info: 'TopComb.StageLocalization.exists_isolated_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_isolated_eq

/-- info: 'TopComb.StageLocalization.exists_isolated_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_isolated_eq_zero

/-- info: 'TopComb.StageLocalization.RotationSphere.continuous_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.continuous_height

/-- info: 'TopComb.StageLocalization.RotationSphere.continuous_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.continuous_disc

/-- info: 'TopComb.StageLocalization.RotationSphere.norm_smul_powerRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.norm_smul_powerRep

/-- info: 'TopComb.StageLocalization.RotationSphere.sign_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.sign_sq

/-- info: 'TopComb.StageLocalization.RotationSphere.factor_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.factor_pos

/-- info: 'TopComb.StageLocalization.RotationSphere.factor_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.factor_sq

/-- info: 'TopComb.StageLocalization.RotationSphere.continuous_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.continuous_factor

/-- info: 'TopComb.StageLocalization.RotationSphere.norm_factor_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.norm_factor_mul

/-- info: 'TopComb.StageLocalization.RotationSphere.factor_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.factor_congr

/-- info: 'TopComb.StageLocalization.RotationSphere.chart_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.chart_smul

/-- info: 'TopComb.StageLocalization.RotationSphere.range_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.range_chart

/-- info: 'TopComb.StageLocalization.RotationSphere.chartInv_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.chartInv_chart

/-- info: 'TopComb.StageLocalization.RotationSphere.isOpenEmbedding_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.isOpenEmbedding_chart

/-- info: 'TopComb.StageLocalization.RotationSphere.pairwise_disjoint_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.pairwise_disjoint_range

/-- info: 'TopComb.StageLocalization.RotationSphere.fixedPoints_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.fixedPoints_subset

/-- info: 'TopComb.StageLocalization.RotationSphere.cohomology_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.cohomology_eq_zero

/-- info: 'TopComb.StageLocalization.rotationMass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.rotationMass_add

/-- info: 'TopComb.StageLocalization.exists_rotation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_rotation_eq

/-- info: 'TopComb.StageLocalization.fiberIncl_mem_stageSet_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fiberIncl_mem_stageSet_line

/-- info: 'TopComb.StageLocalization.exists_eq_smul_lineLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_eq_smul_lineLocal

/-- info: 'TopComb.StageLocalization.supportCup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.supportCup_one

/-- info: 'TopComb.StageLocalization.RotationSphere.contractibleSpace_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.contractibleSpace_ne

/-- info: 'TopComb.StageLocalization.RotationSphere.surjective_forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.surjective_forget

/-- info: 'TopComb.StageLocalization.RotationSphere.poleLineMap_mem_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.poleLineMap_mem_support

/-- info: 'TopComb.StageLocalization.RotationSphere.euler_poleThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.euler_poleThom

/-- info: 'TopComb.StageLocalization.RotationSphere.exists_eq_smul_fiberThom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.RotationSphere.exists_eq_smul_fiberThom

/-- info: 'TopComb.StageLocalization.rotationMass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.rotationMass_ne_zero

/-- info: 'TopComb.StageLocalization.bijective_cup_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.bijective_cup_class

/-- info: 'TopComb.StageLocalization.bijective_cup_classPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.bijective_cup_classPow

/-- info: 'TopComb.StageLocalization.exists_of_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_of_mul_pow

/-- info: 'TopComb.StageLocalization.cohomologyOf_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.cohomologyOf_eq_zero

/-- info: 'TopComb.StageLocalization.bijective_cup_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.bijective_cup_add

/-- info: 'TopComb.StageLocalization.pow_eq_zero_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pow_eq_zero_of_cover

/-- info: 'TopComb.StageLocalization.exists_cover_vanishesOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_cover_vanishesOn

/-- info: 'TopComb.StageLocalization.exists_bijective_cup_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_bijective_cup_euler

/-- info: 'TopComb.StageLocalization.exists_existsUnique_cup_euler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_existsUnique_cup_euler

/-- info: 'TopComb.StageLocalization.fiberScale_circle_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fiberScale_circle_smul

/-- info: 'TopComb.StageLocalization.smoothTube_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.smoothTube_core

/-- info: 'TopComb.StageLocalization.range_smoothTube_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.range_smoothTube_embed

/-- info: 'TopComb.StageLocalization.exists_disjoint_isInvariantTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_disjoint_isInvariantTube

/-- info: 'TopComb.StageLocalization.locallyConnectedSpace_of_isSmoothSubmanifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.locallyConnectedSpace_of_isSmoothSubmanifold

/-- info: 'TopComb.StageLocalization.exists_component_embeddings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_component_embeddings

/-- info: 'TopComb.StageLocalization.isSmoothSubmanifold_fixedPoints_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isSmoothSubmanifold_fixedPoints_finite

/-- info: 'TopComb.StageLocalization.fixedPoints_finite_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fixedPoints_finite_subgroup

/-- info: 'TopComb.StageLocalization.fixedPoints_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fixedPoints_circle

/-- info: 'TopComb.StageLocalization.exists_weightModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_weightModel

/-- info: 'TopComb.StageLocalization.finrank_add_finrank_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.finrank_add_finrank_fiber

/-- info: 'TopComb.StageLocalization.exists_fixedPoint_weightModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_fixedPoint_weightModels

/-- info: 'TopComb.StageLocalization.exists_fixedPoint_tubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_fixedPoint_tubes

/-- info: 'TopComb.StageLocalization.diagonal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.diagonal_apply

/-- info: 'TopComb.StageLocalization.inner_diagonal_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.inner_diagonal_left

/-- info: 'TopComb.StageLocalization.derivative_mem_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.derivative_mem_multipliers

/-- info: 'TopComb.StageLocalization.weightIndicator_mem_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.weightIndicator_mem_multipliers

/-- info: 'TopComb.StageLocalization.I_mem_multipliers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.I_mem_multipliers

/-- info: 'TopComb.StageLocalization.mem_complexSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mem_complexSubspace

/-- info: 'TopComb.StageLocalization.continuousSMul_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.continuousSMul_total

/-- info: 'TopComb.StageLocalization.trivialization_snd_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.trivialization_snd_ne_zero

/-- info: 'TopComb.StageLocalization.exists_isFiberLinear_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_isFiberLinear_ne_zero

/-- info: 'TopComb.StageLocalization.isLinearMap_fourierCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isLinearMap_fourierCoeff

/-- info: 'TopComb.StageLocalization.IsFiberLinear.weightFunction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.IsFiberLinear.weightFunction

/-- info: 'TopComb.StageLocalization.exists_weight_isFiberLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_weight_isFiberLinear

/-- info: 'TopComb.StageLocalization.exists_isCompact_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_isCompact_ray

/-- info: 'TopComb.StageLocalization.exists_weight_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_weight_frame

/-- info: 'TopComb.StageLocalization.realAdjoint_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.realAdjoint_inner

/-- info: 'TopComb.StageLocalization.isUnit_adjoint_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.isUnit_adjoint_comp

/-- info: 'TopComb.StageLocalization.starProjection_eq_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.starProjection_eq_frame

/-- info: 'TopComb.StageLocalization.exists_bundle_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_bundle_of_frames

/-- info: 'TopComb.StageLocalization.diagonal_weightIndicator_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.diagonal_weightIndicator_idem

/-- info: 'TopComb.StageLocalization.mem_fiber_weightPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mem_fiber_weightPart

/-- info: 'TopComb.StageLocalization.exists_image_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_image_bundle

/-- info: 'TopComb.StageLocalization.exists_weight_splitting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_weight_splitting

/-- info: 'TopComb.StageLocalization.tensorAdj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.tensorAdj_smul

/-- info: 'TopComb.StageLocalization.tensorAdj_tensorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.tensorAdj_tensorVec

/-- info: 'TopComb.StageLocalization.sqNorm_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.sqNorm_ne_zero

/-- info: 'TopComb.StageLocalization.conj_sqNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.conj_sqNorm

/-- info: 'TopComb.StageLocalization.inner_tensorVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.inner_tensorVec

/-- info: 'TopComb.StageLocalization.mem_fiber_lineTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mem_fiber_lineTwist

/-- info: 'TopComb.StageLocalization.mem_fiber_piSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mem_fiber_piSum

/-- info: 'TopComb.StageLocalization.hasRank_piSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.hasRank_piSum

/-- info: 'TopComb.StageLocalization.powerCoord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.powerCoord_ne_zero

/-- info: 'TopComb.StageLocalization.tensorVec_powerCoord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.tensorVec_powerCoord_smul

/-- info: 'TopComb.StageLocalization.fiber_lineTwist_powerCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.fiber_lineTwist_powerCoord

/-- info: 'TopComb.StageLocalization.mem_fiber_stageTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.mem_fiber_stageTwist

/-- info: 'TopComb.StageLocalization.tensorVec_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.tensorVec_injective

/-- info: 'TopComb.StageLocalization.hasRank_stageTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.hasRank_stageTwist

/-- info: 'TopComb.StageLocalization.WeightModel.mem_support_of_map_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.mem_support_of_map_eq_zero

/-- info: 'TopComb.StageLocalization.WeightModel.bijective_toBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.bijective_toBundle

/-- info: 'TopComb.StageLocalization.WeightModel.pt_toBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.pt_toBundle

/-- info: 'TopComb.StageLocalization.WeightModel.toBundle_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.toBundle_zero

/-- info: 'TopComb.StageLocalization.WeightModel.mem_support_of_toBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.mem_support_of_toBundle

/-- info: 'TopComb.StageLocalization.WeightModel.euler_thom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.euler_thom

/-- info: 'TopComb.StageLocalization.chernPoly_of_rank_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.chernPoly_of_rank_zero

/-- info: 'TopComb.StageLocalization.chernPoly_piSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.chernPoly_piSum

/-- info: 'TopComb.StageLocalization.hasRank_stageLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.hasRank_stageLine

/-- info: 'TopComb.StageLocalization.stageLineSection_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.stageLineSection_smul

/-- info: 'TopComb.StageLocalization.chernClass_stageLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.chernClass_stageLine

/-- info: 'TopComb.StageLocalization.chernPoly_stageTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.chernPoly_stageTwist

/-- info: 'TopComb.StageLocalization.hasRank_stageBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.hasRank_stageBundle

/-- info: 'TopComb.StageLocalization.chernPoly_stageBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.chernPoly_stageBundle

/-- info: 'TopComb.StageLocalization.evenChern_stageBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.evenChern_stageBundle

/-- info: 'TopComb.StageLocalization.map_const_chernPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.map_const_chernPoly

/-- info: 'TopComb.StageLocalization.evenClass_classPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.evenClass_classPow

/-- info: 'TopComb.StageLocalization.evenMap_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.evenMap_comp_eq

/-- info: 'TopComb.StageLocalization.pull_pointIncl_stageUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_pointIncl_stageUnit

/-- info: 'TopComb.StageLocalization.evenClass_pull_classPow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.evenClass_pull_classPow

/-- info: 'TopComb.StageLocalization.pull_pointIncl_chernClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.pull_pointIncl_chernClass

/-- info: 'TopComb.StageLocalization.classPow_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.classPow_smul

/-- info: 'TopComb.StageLocalization.exists_existsUnique_cup_chernClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.exists_existsUnique_cup_chernClass

/-- info: 'TopComb.StageLocalization.EquivariantTube.fixedTube_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.fixedTube_core

/-- info: 'TopComb.StageLocalization.EquivariantTube.embed_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.EquivariantTube.embed_mem_iff

/-- info: 'TopComb.StageLocalization.forall_pow_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.forall_pow_eq_one_iff

/-- info: 'TopComb.StageLocalization.WeightModel.evenClass_euler_thom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.evenClass_euler_thom

/-- info: 'TopComb.StageLocalization.WeightModel.evenClass_euler_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StageLocalization.WeightModel.evenClass_euler_eq_mul
