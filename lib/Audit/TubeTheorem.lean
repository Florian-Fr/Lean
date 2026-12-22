module

import TopComb.TransformationGroups.TubeTheoremStraightening
import TopComb.TransformationGroups.SpaceOverGluingHomotopy
import TopComb.TransformationGroups.TubeTheoremAssembly

/-! # Axiom audit of the library: the Tube Theorem and the spaces `W(ρ, σ, ψ)`

Prints the statements of the modules `TopComb.TransformationGroups.TubeTheorem*` (the local cross
sections of the proof, the Tube Theorem V.4.2 of Bredon's *Introduction to Compact Transformation
Groups* with the uniqueness of the bundle `X`, and the mapping cylinder of `π ×_S P`) and
`TopComb.TransformationGroups.SpaceOverGluing*` (the `G`-spaces `W(ρ, σ, ψ) = E(ρ) ∪ M_ψ` of Section
V.5 over a space with a collar, and their homotopy invariance) and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/TubeTheorem.lean`. -/

#check @TopComb.balancedProductMapLeft
/-- info: 'TopComb.balancedProductMapLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductMapLeft

#check @TopComb.balancedProductMapLeft_mk
/-- info: 'TopComb.balancedProductMapLeft_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProductMapLeft_mk

#check @TopComb.balancedCylinderInvAt
/-- info: 'TopComb.balancedCylinderInvAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderInvAt

#check @TopComb.balancedCylinderInvAt_mkCyl
/-- info: 'TopComb.balancedCylinderInvAt_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderInvAt_mkCyl

#check @TopComb.balancedCylinderInvAt_mkBase
/-- info: 'TopComb.balancedCylinderInvAt_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderInvAt_mkBase

#check @TopComb.isQuotientMap_sumElim_prodMap
/-- info: 'TopComb.isQuotientMap_sumElim_prodMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_sumElim_prodMap

#check @TopComb.continuous_balancedCylinderInv
/-- info: 'TopComb.continuous_balancedCylinderInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_balancedCylinderInv

#check @TopComb.balancedLevel
/-- info: 'TopComb.balancedLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedLevel

#check @TopComb.balancedBase
/-- info: 'TopComb.balancedBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedBase

#check @TopComb.balancedCylPart
/-- info: 'TopComb.balancedCylPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylPart

#check @TopComb.balancedCylinderMap
/-- info: 'TopComb.balancedCylinderMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderMap

#check @TopComb.balancedCylinderMap_mkCyl
/-- info: 'TopComb.balancedCylinderMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderMap_mkCyl

#check @TopComb.balancedCylinderMap_mkBase
/-- info: 'TopComb.balancedCylinderMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderMap_mkBase

#check @TopComb.balancedCylinderInvAt_smul
/-- info: 'TopComb.balancedCylinderInvAt_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderInvAt_smul

#check @TopComb.balancedCylinderInv
/-- info: 'TopComb.balancedCylinderInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderInv

#check @TopComb.balancedCylinderHomeomorph
/-- info: 'TopComb.balancedCylinderHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph

#check @TopComb.balancedCylinderHomeomorph_mkCyl
/-- info: 'TopComb.balancedCylinderHomeomorph_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_mkCyl

#check @TopComb.balancedCylinderHomeomorph_mkBase
/-- info: 'TopComb.balancedCylinderHomeomorph_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_mkBase

#check @TopComb.balancedCylinderHomeomorph_symm_mk_mkCyl
/-- info: 'TopComb.balancedCylinderHomeomorph_symm_mk_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_symm_mk_mkCyl

#check @TopComb.balancedCylinderHomeomorph_symm_mk_mkBase
/-- info: 'TopComb.balancedCylinderHomeomorph_symm_mk_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_symm_mk_mkBase

#check @TopComb.balancedCylinderHomeomorph_height
/-- info: 'TopComb.balancedCylinderHomeomorph_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_height

#check @TopComb.balancedCylinderHomeomorph_proj
/-- info: 'TopComb.balancedCylinderHomeomorph_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_proj

#check @TopComb.balancedCylinderHomeomorph_smul
/-- info: 'TopComb.balancedCylinderHomeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderHomeomorph_smul

#check @TopComb.PreservesCylinder
/-- info: 'TopComb.PreservesCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder

#check @TopComb.mkCyl_zero_injective
/-- info: 'TopComb.mkCyl_zero_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mkCyl_zero_injective

#check @TopComb.PreservesCylinder.sourceAction
/-- info: 'TopComb.PreservesCylinder.sourceAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.sourceAction

#check @TopComb.PreservesCylinder.targetAction
/-- info: 'TopComb.PreservesCylinder.targetAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.targetAction

#check @TopComb.PreservesCylinder.smul_mkCyl
/-- info: 'TopComb.PreservesCylinder.smul_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.smul_mkCyl

#check @TopComb.PreservesCylinder.smul_mkBase
/-- info: 'TopComb.PreservesCylinder.smul_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.smul_mkBase

#check @TopComb.PreservesCylinder.map_smul
/-- info: 'TopComb.PreservesCylinder.map_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.map_smul

#check @TopComb.PreservesCylinder.smulCommClass_source
/-- info: 'TopComb.PreservesCylinder.smulCommClass_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.smulCommClass_source

#check @TopComb.PreservesCylinder.smulCommClass_target
/-- info: 'TopComb.PreservesCylinder.smulCommClass_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesCylinder.smulCommClass_target

#check @TopComb.continuousConstSMul_balancedProductSMulLeft
/-- info: 'TopComb.continuousConstSMul_balancedProductSMulLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousConstSMul_balancedProductSMulLeft

#check @TopComb.balancedEquivariantMap
/-- info: 'TopComb.balancedEquivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedEquivariantMap

#check @TopComb.balancedEquivariantMap_toContinuousMap
/-- info: 'TopComb.balancedEquivariantMap_toContinuousMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedEquivariantMap_toContinuousMap

#check @TopComb.balancedCylinderEquivariantHomeomorph
/-- info: 'TopComb.balancedCylinderEquivariantHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderEquivariantHomeomorph

#check @TopComb.balancedCylinderEquivariantHomeomorph_apply
/-- info: 'TopComb.balancedCylinderEquivariantHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedCylinderEquivariantHomeomorph_apply

#check @TopComb.preservesCylinder_straighteningSubgroup
/-- info: 'TopComb.preservesCylinder_straighteningSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesCylinder_straighteningSubgroup

#check @TopComb.smulCommClass_straighteningSubgroup
/-- info: 'TopComb.smulCommClass_straighteningSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_straighteningSubgroup

#check @TopComb.TubeTheorem.straighteningSourceAction
/-- info: 'TopComb.TubeTheorem.straighteningSourceAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeTheorem.straighteningSourceAction

#check @TopComb.TubeTheorem.straighteningTargetAction
/-- info: 'TopComb.TubeTheorem.straighteningTargetAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeTheorem.straighteningTargetAction

#check @TopComb.straighteningSubgroup_smul_mkCyl
/-- info: 'TopComb.straighteningSubgroup_smul_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningSubgroup_smul_mkCyl

#check @TopComb.straighteningSubgroup_smul_mkBase
/-- info: 'TopComb.straighteningSubgroup_smul_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningSubgroup_smul_mkBase

#check @TopComb.homogeneousMap_straighteningSubgroup_smul
/-- info: 'TopComb.homogeneousMap_straighteningSubgroup_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousMap_straighteningSubgroup_smul

#check @TopComb.smulCommClass_straighteningSubgroup_source
/-- info: 'TopComb.smulCommClass_straighteningSubgroup_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_straighteningSubgroup_source

#check @TopComb.smulCommClass_straighteningSubgroup_target
/-- info: 'TopComb.smulCommClass_straighteningSubgroup_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_straighteningSubgroup_target

#check @TopComb.straighteningBalancedMap
/-- info: 'TopComb.straighteningBalancedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.straighteningBalancedMap

#check @TopComb.exists_straighteningCylinder
/-- info: 'TopComb.exists_straighteningCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_straighteningCylinder

#check @TopComb.CylinderAttach
/-- info: 'TopComb.CylinderAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach

#check @TopComb.CylinderAttach.toAttach
/-- info: 'TopComb.CylinderAttach.toAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.toAttach

#check @TopComb.CylinderAttach.toAttach_inl
/-- info: 'TopComb.CylinderAttach.toAttach_inl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.toAttach_inl

#check @TopComb.CylinderAttach.toAttach_inr_incl
/-- info: 'TopComb.CylinderAttach.toAttach_inr_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.toAttach_inr_incl

#check @TopComb.CylinderAttach.toAttach_inr_of_notMem
/-- info: 'TopComb.CylinderAttach.toAttach_inr_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.toAttach_inr_of_notMem

#check @TopComb.CylinderAttach.surjective_toAttach
/-- info: 'TopComb.CylinderAttach.surjective_toAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.surjective_toAttach

#check @TopComb.CylinderAttach.isQuotientMap_toAttach
/-- info: 'TopComb.CylinderAttach.isQuotientMap_toAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isQuotientMap_toAttach

#check @TopComb.CylinderAttach.continuous_toAttach
/-- info: 'TopComb.CylinderAttach.continuous_toAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.continuous_toAttach

#check @TopComb.CylinderAttach.inlMap
/-- info: 'TopComb.CylinderAttach.inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.inlMap

#check @TopComb.CylinderAttach.cylMap
/-- info: 'TopComb.CylinderAttach.cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap

#check @TopComb.CylinderAttach.inlMap_apply
/-- info: 'TopComb.CylinderAttach.inlMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.inlMap_apply

#check @TopComb.CylinderAttach.cylMap_apply
/-- info: 'TopComb.CylinderAttach.cylMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_apply

#check @TopComb.CylinderAttach.cylMap_incl
/-- info: 'TopComb.CylinderAttach.cylMap_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_incl

#check @TopComb.CylinderAttach.cylMap_mkCyl_zero
/-- info: 'TopComb.CylinderAttach.cylMap_mkCyl_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_mkCyl_zero

#check @TopComb.CylinderAttach.cylMap_of_notMem
/-- info: 'TopComb.CylinderAttach.cylMap_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_of_notMem

#check @TopComb.CylinderAttach.injective_inlMap
/-- info: 'TopComb.CylinderAttach.injective_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.injective_inlMap

#check @TopComb.CylinderAttach.ind
/-- info: 'TopComb.CylinderAttach.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.ind

#check @TopComb.CylinderAttach.cylMap_ne_inlMap
/-- info: 'TopComb.CylinderAttach.cylMap_ne_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_ne_inlMap

#check @TopComb.CylinderAttach.cylMap_injOn
/-- info: 'TopComb.CylinderAttach.cylMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.cylMap_injOn

#check @TopComb.CylinderAttach.notMem_range_incl_iff
/-- info: 'TopComb.CylinderAttach.notMem_range_incl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.notMem_range_incl_iff

#check @TopComb.CylinderAttach.liftFun
/-- info: 'TopComb.CylinderAttach.liftFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.liftFun

#check @TopComb.CylinderAttach.liftFun_toAttach
/-- info: 'TopComb.CylinderAttach.liftFun_toAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.liftFun_toAttach

#check @TopComb.CylinderAttach.lift
/-- info: 'TopComb.CylinderAttach.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.lift

#check @TopComb.CylinderAttach.lift_inlMap
/-- info: 'TopComb.CylinderAttach.lift_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.lift_inlMap

#check @TopComb.CylinderAttach.lift_cylMap
/-- info: 'TopComb.CylinderAttach.lift_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.lift_cylMap

#check @TopComb.CylinderAttach.hom_ext
/-- info: 'TopComb.CylinderAttach.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.hom_ext

#check @TopComb.CylinderAttach.height
/-- info: 'TopComb.CylinderAttach.height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.height

#check @TopComb.CylinderAttach.height_inlMap
/-- info: 'TopComb.CylinderAttach.height_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.height_inlMap

#check @TopComb.CylinderAttach.height_cylMap
/-- info: 'TopComb.CylinderAttach.height_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.height_cylMap

#check @TopComb.CylinderAttach.isOpen_iff
/-- info: 'TopComb.CylinderAttach.isOpen_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isOpen_iff

#check @TopComb.CylinderAttach.isOpen_image_cylMap
/-- info: 'TopComb.CylinderAttach.isOpen_image_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isOpen_image_cylMap

#check @TopComb.CylinderAttach.isOpen_collar
/-- info: 'TopComb.CylinderAttach.isOpen_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.isOpen_collar

#check @TopComb.CylinderAttach.t2Space
/-- info: 'TopComb.CylinderAttach.t2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.t2Space

#check @TopComb.CylinderAttach.smul_notMem_range_incl
/-- info: 'TopComb.CylinderAttach.smul_notMem_range_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.smul_notMem_range_incl

#check @TopComb.CylinderAttach.smulFun
/-- info: 'TopComb.CylinderAttach.smulFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.smulFun

#check @TopComb.CylinderAttach.instMulAction
/-- info: 'TopComb.CylinderAttach.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.instMulAction

#check @TopComb.CylinderAttach.smul_inlMap
/-- info: 'TopComb.CylinderAttach.smul_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.smul_inlMap

#check @TopComb.CylinderAttach.smul_cylMap
/-- info: 'TopComb.CylinderAttach.smul_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.smul_cylMap

#check @TopComb.CylinderAttach.smul_toAttach
/-- info: 'TopComb.CylinderAttach.smul_toAttach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.smul_toAttach

#check @TopComb.CylinderAttach.stabilizer_mkCyl_of_lt
/-- info: 'TopComb.CylinderAttach.stabilizer_mkCyl_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.stabilizer_mkCyl_of_lt

#check @TopComb.CylinderAttach.stabilizer_mkBase
/-- info: 'TopComb.CylinderAttach.stabilizer_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.stabilizer_mkBase

#check @TopComb.CylinderAttach.stabilizer_inlMap
/-- info: 'TopComb.CylinderAttach.stabilizer_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.stabilizer_inlMap

#check @TopComb.CylinderAttach.stabilizer_cylMap
/-- info: 'TopComb.CylinderAttach.stabilizer_cylMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.stabilizer_cylMap

#check @TopComb.CylinderAttach.continuousSMul
/-- info: 'TopComb.CylinderAttach.continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CylinderAttach.continuousSMul

#check @TopComb.BoundaryCollar
/-- info: 'TopComb.BoundaryCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar

#check @TopComb.BoundaryCollar.unit_subset_Icc
/-- info: 'TopComb.BoundaryCollar.unit_subset_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.unit_subset_Icc

#check @TopComb.BoundaryCollar.onI
/-- info: 'TopComb.BoundaryCollar.onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.onI

#check @TopComb.BoundaryCollar.onI_apply
/-- info: 'TopComb.BoundaryCollar.onI_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.onI_apply

#check @TopComb.BoundaryCollar.isEmbedding_onI
/-- info: 'TopComb.BoundaryCollar.isEmbedding_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isEmbedding_onI

#check @TopComb.BoundaryCollar.injective_onI
/-- info: 'TopComb.BoundaryCollar.injective_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.injective_onI

#check @TopComb.BoundaryCollar.image_onI_lt_one
/-- info: 'TopComb.BoundaryCollar.image_onI_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.image_onI_lt_one

#check @TopComb.BoundaryCollar.isOpen_image_lt_one
/-- info: 'TopComb.BoundaryCollar.isOpen_image_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isOpen_image_lt_one

#check @TopComb.BoundaryCollar.regular
/-- info: 'TopComb.BoundaryCollar.regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.regular

#check @TopComb.BoundaryCollar.isClosed_regular
/-- info: 'TopComb.BoundaryCollar.isClosed_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosed_regular

#check @TopComb.BoundaryCollar.isClosed_range_onI
/-- info: 'TopComb.BoundaryCollar.isClosed_range_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.isClosed_range_onI

#check @TopComb.BoundaryCollar.onI_mem_regular_iff
/-- info: 'TopComb.BoundaryCollar.onI_mem_regular_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.onI_mem_regular_iff

#check @TopComb.BoundaryCollar.top_mem_regular
/-- info: 'TopComb.BoundaryCollar.top_mem_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.top_mem_regular

#check @TopComb.BoundaryCollar.top
/-- info: 'TopComb.BoundaryCollar.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.top

#check @TopComb.BoundaryCollar.mem_range_of_notMem_regular
/-- info: 'TopComb.BoundaryCollar.mem_range_of_notMem_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.mem_range_of_notMem_regular

#check @TopComb.BoundaryCollar.regular_union_range
/-- info: 'TopComb.BoundaryCollar.regular_union_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.regular_union_range

#check @TopComb.topPart
/-- info: 'TopComb.topPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPart

#check @TopComb.topIncl
/-- info: 'TopComb.topIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topIncl

#check @TopComb.GlueSpace
/-- info: 'TopComb.GlueSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GlueSpace

#check @TopComb.cylProj
/-- info: 'TopComb.cylProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylProj

#check @TopComb.cylProj_mkCyl
/-- info: 'TopComb.cylProj_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylProj_mkCyl

#check @TopComb.cylProj_mkBase
/-- info: 'TopComb.cylProj_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylProj_mkBase

#check @TopComb.glueProj
/-- info: 'TopComb.glueProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj

#check @TopComb.glueProj_inlMap
/-- info: 'TopComb.glueProj_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_inlMap

#check @TopComb.glueProj_cylMap_mkCyl
/-- info: 'TopComb.glueProj_cylMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_cylMap_mkCyl

#check @TopComb.glueProj_cylMap_mkBase
/-- info: 'TopComb.glueProj_cylMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_cylMap_mkBase

#check @TopComb.exists_topPart
/-- info: 'TopComb.exists_topPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_topPart

#check @TopComb.exists_smul_eq_of_proj_eq
/-- info: 'TopComb.exists_smul_eq_of_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_proj_eq

#check @TopComb.topIncl_smul
/-- info: 'TopComb.topIncl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topIncl_smul

#check @TopComb.glueProj_smul
/-- info: 'TopComb.glueProj_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_smul

#check @TopComb.isOpenMap_topBase
/-- info: 'TopComb.isOpenMap_topBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_topBase

#check @TopComb.isQuotientMap_topBase
/-- info: 'TopComb.isQuotientMap_topBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_topBase

#check @TopComb.glueOrbitMap
/-- info: 'TopComb.glueOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueOrbitMap

#check @TopComb.continuous_glueOrbitMap
/-- info: 'TopComb.continuous_glueOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_glueOrbitMap

#check @TopComb.collarOrbit
/-- info: 'TopComb.collarOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarOrbit

#check @TopComb.collarOrbit_spec
/-- info: 'TopComb.collarOrbit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collarOrbit_spec

#check @TopComb.continuous_collarOrbit
/-- info: 'TopComb.continuous_collarOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_collarOrbit

#check @TopComb.glueInv
/-- info: 'TopComb.glueInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueInv

#check @TopComb.glueInv_of_mem
/-- info: 'TopComb.glueInv_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueInv_of_mem

#check @TopComb.glueInv_onI
/-- info: 'TopComb.glueInv_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueInv_onI

#check @TopComb.continuous_glueInv
/-- info: 'TopComb.continuous_glueInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_glueInv

#check @TopComb.glueOrbitMap_collarOrbit
/-- info: 'TopComb.glueOrbitMap_collarOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueOrbitMap_collarOrbit

#check @TopComb.glueHomeo
/-- info: 'TopComb.glueHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueHomeo

#check @TopComb.orbitTypeOf_cylMap_mkCyl
/-- info: 'TopComb.orbitTypeOf_cylMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_cylMap_mkCyl

#check @TopComb.orbitTypeOf_glue
/-- info: 'TopComb.orbitTypeOf_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_glue

#check @TopComb.glueSpaceOver
/-- info: 'TopComb.glueSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver

#check @TopComb.glueSpaceOver_proj
/-- info: 'TopComb.glueSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver_proj

#check @TopComb.SpaceOver.Equivalent.trans
/-- info: 'TopComb.SpaceOver.Equivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.Equivalent.trans

#check @TopComb.SpaceOver.transfer
/-- info: 'TopComb.SpaceOver.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.transfer

#check @TopComb.SpaceOver.transfer_proj
/-- info: 'TopComb.SpaceOver.transfer_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.transfer_proj

#check @TopComb.SpaceOver.equivalent_of_map
/-- info: 'TopComb.SpaceOver.equivalent_of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.equivalent_of_map

#check @TopComb.intervalTrivialAction
/-- info: 'TopComb.intervalTrivialAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalTrivialAction

#check @TopComb.intervalTrivialAction_smul
/-- info: 'TopComb.intervalTrivialAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalTrivialAction_smul

#check @TopComb.intervalTrivialAction_continuousConstSMul
/-- info: 'TopComb.intervalTrivialAction_continuousConstSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalTrivialAction_continuousConstSMul

#check @TopComb.intervalTrivialAction_continuousSMul
/-- info: 'TopComb.intervalTrivialAction_continuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalTrivialAction_continuousSMul

#check @TopComb.stabilizer_prodI
/-- info: 'TopComb.stabilizer_prodI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_prodI

#check @TopComb.orbitProdIHomeomorph
/-- info: 'TopComb.orbitProdIHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitProdIHomeomorph

#check @TopComb.prodStructure
/-- info: 'TopComb.prodStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodStructure

#check @TopComb.SpaceOver.prodI
/-- info: 'TopComb.SpaceOver.prodI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.prodI

#check @TopComb.SpaceOver.prodI_proj
/-- info: 'TopComb.SpaceOver.prodI_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceOver.prodI_proj

#check @TopComb.levelZeroSpaceOver
/-- info: 'TopComb.levelZeroSpaceOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelZeroSpaceOver

#check @TopComb.levelZeroSpaceOver_proj
/-- info: 'TopComb.levelZeroSpaceOver_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelZeroSpaceOver_proj

#check @TopComb.BoundaryCollar.prodIRearrange
/-- info: 'TopComb.BoundaryCollar.prodIRearrange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.prodIRearrange

#check @TopComb.BoundaryCollar.prodI
/-- info: 'TopComb.BoundaryCollar.prodI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.prodI

#check @TopComb.BoundaryCollar.prodI_onI
/-- info: 'TopComb.BoundaryCollar.prodI_onI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.prodI_onI

#check @TopComb.BoundaryCollar.mem_regular_prodI
/-- info: 'TopComb.BoundaryCollar.mem_regular_prodI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.mem_regular_prodI

#check @TopComb.BoundaryCollar.regularProdIHomeomorph
/-- info: 'TopComb.BoundaryCollar.regularProdIHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundaryCollar.regularProdIHomeomorph

#check @TopComb.regularProdI
/-- info: 'TopComb.regularProdI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.regularProdI

#check @TopComb.singularProdI
/-- info: 'TopComb.singularProdI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularProdI

#check @TopComb.mem_topPart_prodI
/-- info: 'TopComb.mem_topPart_prodI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_topPart_prodI

#check @TopComb.topPartFst
/-- info: 'TopComb.topPartFst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPartFst

#check @TopComb.topPartFst_smul
/-- info: 'TopComb.topPartFst_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.topPartFst_smul

#check @TopComb.levelPoint
/-- info: 'TopComb.levelPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelPoint

#check @TopComb.continuous_levelPoint
/-- info: 'TopComb.continuous_levelPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_levelPoint

#check @TopComb.levelPoint_smul
/-- info: 'TopComb.levelPoint_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelPoint_smul

#check @TopComb.homotopyMap
/-- info: 'TopComb.homotopyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyMap

#check @TopComb.homotopyMap_levelPoint
/-- info: 'TopComb.homotopyMap_levelPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyMap_levelPoint

#check @TopComb.homotopy_over_zero
/-- info: 'TopComb.homotopy_over_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopy_over_zero

#check @TopComb.homotopy_over_one
/-- info: 'TopComb.homotopy_over_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopy_over_one

#check @TopComb.homotopyMap_over
/-- info: 'TopComb.homotopyMap_over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopyMap_over

#check @TopComb.levelCyl
/-- info: 'TopComb.levelCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelCyl

#check @TopComb.levelMap
/-- info: 'TopComb.levelMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMap

#check @TopComb.levelMap_inlMap
/-- info: 'TopComb.levelMap_inlMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMap_inlMap

#check @TopComb.levelMap_cylMap_mkCyl
/-- info: 'TopComb.levelMap_cylMap_mkCyl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMap_cylMap_mkCyl

#check @TopComb.levelMap_cylMap_mkBase
/-- info: 'TopComb.levelMap_cylMap_mkBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMap_cylMap_mkBase

#check @TopComb.levelMap_smul
/-- info: 'TopComb.levelMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMap_smul

#check @TopComb.glueProj_levelMap
/-- info: 'TopComb.glueProj_levelMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueProj_levelMap

#check @TopComb.glueSpaceOver_equivalent_of_homotopy
/-- info: 'TopComb.glueSpaceOver_equivalent_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.glueSpaceOver_equivalent_of_homotopy

#check @TopComb.trivialMulAction
/-- info: 'TopComb.trivialMulAction' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialMulAction

#check @TopComb.trivialMulAction_smul
/-- info: 'TopComb.trivialMulAction_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialMulAction_smul

#check @TopComb.stabilizer_prod_trivialMulAction
/-- info: 'TopComb.stabilizer_prod_trivialMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_prod_trivialMulAction

#check @TopComb.cosetProdOrbitHomeomorph
/-- info: 'TopComb.cosetProdOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetProdOrbitHomeomorph

#check @TopComb.cosetProdOrbitHomeomorph_mk
/-- info: 'TopComb.cosetProdOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetProdOrbitHomeomorph_mk

#check @TopComb.cosetSectionMap
/-- info: 'TopComb.cosetSectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSectionMap

#check @TopComb.cosetSectionMap_mk
/-- info: 'TopComb.cosetSectionMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetSectionMap_mk

#check @TopComb.exists_section_lift
/-- info: 'TopComb.exists_section_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_lift

#check @TopComb.continuousAt_of_mem_fixedPoints
/-- info: 'TopComb.continuousAt_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousAt_of_mem_fixedPoints

#check @TopComb.stabilizer_eq_smul_trans
/-- info: 'TopComb.stabilizer_eq_smul_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_smul_trans

#check @TopComb.stabilizer_eq_smul_symm
/-- info: 'TopComb.stabilizer_eq_smul_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_smul_symm

#check @TopComb.unitInterval_ne_zero_of_pos
/-- info: 'TopComb.unitInterval_ne_zero_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitInterval_ne_zero_of_pos

#check @TopComb.coe_projIcc_unitInterval
/-- info: 'TopComb.coe_projIcc_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_projIcc_unitInterval

#check @TopComb.exists_smul_eq_of_mem_slice
/-- info: 'TopComb.exists_smul_eq_of_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_mem_slice

#check @TopComb.stabilizer_le_of_mem_slice
/-- info: 'TopComb.stabilizer_le_of_mem_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_le_of_mem_slice

#check @TopComb.stabilizer_eq_of_comap_eq
/-- info: 'TopComb.stabilizer_eq_of_comap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_comap_eq

#check @TopComb.isOpenMap_proj_slice
/-- info: 'TopComb.isOpenMap_proj_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_proj_slice

#check @TopComb.isInducing_proj_slice
/-- info: 'TopComb.isInducing_proj_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInducing_proj_slice

#check @TopComb.sliceOverBase
/-- info: 'TopComb.sliceOverBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceOverBase

#check @TopComb.mem_sliceOverBase
/-- info: 'TopComb.mem_sliceOverBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_sliceOverBase

#check @TopComb.sliceOverBaseHomeomorph
/-- info: 'TopComb.sliceOverBaseHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceOverBaseHomeomorph

#check @TopComb.sliceOverBaseHomeomorph_mk
/-- info: 'TopComb.sliceOverBaseHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sliceOverBaseHomeomorph_mk

#check @TopComb.exists_nhds_stabilizer_eq_smul
/-- info: 'TopComb.exists_nhds_stabilizer_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_stabilizer_eq_smul

#check @TopComb.exists_nhds_forall_stabilizer_eq_smul
/-- info: 'TopComb.exists_nhds_forall_stabilizer_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_forall_stabilizer_eq_smul

#check @TopComb.exists_levelSection
/-- info: 'TopComb.exists_levelSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_levelSection

#check @TopComb.convexComb_mem_Ioo
/-- info: 'TopComb.convexComb_mem_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexComb_mem_Ioo

#check @TopComb.exists_sliceSection
/-- info: 'TopComb.exists_sliceSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sliceSection

#check @TopComb.exists_hasCylinderSectionsAt
/-- info: 'TopComb.exists_hasCylinderSectionsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hasCylinderSectionsAt

#check @TopComb.exists_hasCylinderSections
/-- info: 'TopComb.exists_hasCylinderSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hasCylinderSections

#check @TopComb.reductionBalancedMap
/-- info: 'TopComb.reductionBalancedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionBalancedMap

#check @TopComb.reductionBalancedMap_mk
/-- info: 'TopComb.reductionBalancedMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionBalancedMap_mk

#check @TopComb.bijective_reductionBalancedMap
/-- info: 'TopComb.bijective_reductionBalancedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_reductionBalancedMap

#check @TopComb.reductionBalancedHomeomorph
/-- info: 'TopComb.reductionBalancedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionBalancedHomeomorph

#check @TopComb.reductionBalancedHomeomorph_mk
/-- info: 'TopComb.reductionBalancedHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reductionBalancedHomeomorph_mk

#check @TopComb.t2Space_straighteningGroup
/-- info: 'TopComb.t2Space_straighteningGroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_straighteningGroup

#check @TopComb.isClosed_range_straighteningHom
/-- info: 'TopComb.isClosed_range_straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_range_straighteningHom

#check @TopComb.exists_homotopyEquiv_range_straighteningHom
/-- info: 'TopComb.exists_homotopyEquiv_range_straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_range_straighteningHom

#check @TopComb.smulCommClass_range_straighteningHom
/-- info: 'TopComb.smulCommClass_range_straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_range_straighteningHom

#check @TopComb.preservesCylinder_range_straighteningHom
/-- info: 'TopComb.preservesCylinder_range_straighteningHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesCylinder_range_straighteningHom

#check @TopComb.TubeTheorem.rangeSourceAction
/-- info: 'TopComb.TubeTheorem.rangeSourceAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeTheorem.rangeSourceAction

#check @TopComb.TubeTheorem.rangeTargetAction
/-- info: 'TopComb.TubeTheorem.rangeTargetAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeTheorem.rangeTargetAction

#check @TopComb.cosetProjection_range_smul
/-- info: 'TopComb.cosetProjection_range_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetProjection_range_smul

#check @TopComb.smulCommClass_range_source
/-- info: 'TopComb.smulCommClass_range_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_range_source

#check @TopComb.smulCommClass_range_target
/-- info: 'TopComb.smulCommClass_range_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulCommClass_range_target

#check @TopComb.exists_tubeCylinder
/-- info: 'TopComb.exists_tubeCylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeCylinder

#check @TopComb.balancedProj_tubeTransition
/-- info: 'TopComb.balancedProj_tubeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.balancedProj_tubeTransition

#check @TopComb.tubeTransition
/-- info: 'TopComb.tubeTransition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeTransition

#check @TopComb.exists_tubeReduction_unique
/-- info: 'TopComb.exists_tubeReduction_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeReduction_unique

#check @TopComb.exists_tubeReduction
/-- info: 'TopComb.exists_tubeReduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeReduction

#check @TopComb.exists_tubeTheorem
/-- info: 'TopComb.exists_tubeTheorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeTheorem
