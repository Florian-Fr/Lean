module

import TopComb.Cech.NerveMaps.Main
import TopComb.Cech.NerveMaps.SphereModels

/-! # Axiom audit of the library: maps on nerves and squares of cohomology classes

Prints the statements of `TopComb/Cech/NerveMaps` on compatible maps on the simplices of the nerves
of open coverings, on the Hopf invariant of maps between spheres, and on the degrees of classes with
a nonzero square in mod 2 Čech cohomology (Bredon, *Introduction to Compact Transformation Groups*,
Theorem VII.8.1, p. 410), and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/NerveMaps.lean`. -/

#check TopComb.NerveMaps.IsLayerMap.mono
/-- info: 'TopComb.NerveMaps.IsLayerMap.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.mono

#check TopComb.NerveMaps.IsTuple.mono
/-- info: 'TopComb.NerveMaps.IsTuple.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsTuple.mono

#check TopComb.NerveMaps.IsTuple.comp
/-- info: 'TopComb.NerveMaps.IsTuple.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsTuple.comp

#check TopComb.NerveMaps.IsTuple.succAbove
/-- info: 'TopComb.NerveMaps.IsTuple.succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsTuple.succAbove

#check TopComb.NerveMaps.IsLayerMap.mono_left
/-- info: 'TopComb.NerveMaps.IsLayerMap.mono_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.mono_left

#check TopComb.NerveMaps.IsLayerMap.const
/-- info: 'TopComb.NerveMaps.IsLayerMap.const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.const

#check TopComb.NerveMaps.IsLayerMap.comp_continuousMap
/-- info: 'TopComb.NerveMaps.IsLayerMap.comp_continuousMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.comp_continuousMap

#check TopComb.NerveMaps.IsLayerMap.continuous_layer
/-- info: 'TopComb.NerveMaps.IsLayerMap.continuous_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.continuous_layer

#check TopComb.NerveMaps.IsLayerMap.restrict_comp
/-- info: 'TopComb.NerveMaps.IsLayerMap.restrict_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.restrict_comp

#check TopComb.NerveMaps.IsLayerMap.restrict_comp_facet
/-- info: 'TopComb.NerveMaps.IsLayerMap.restrict_comp_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.restrict_comp_facet

#check TopComb.NerveMaps.eq_of_map_eq
/-- info: 'TopComb.NerveMaps.eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.eq_of_map_eq

#check TopComb.NerveMaps.exists_extension
/-- info: 'TopComb.NerveMaps.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_extension

#check TopComb.NerveMaps.nonempty_boundaryClass
/-- info: 'TopComb.NerveMaps.nonempty_boundaryClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.nonempty_boundaryClass

#check TopComb.NerveMaps.BoundaryClass.fold_eq_zero
/-- info: 'TopComb.NerveMaps.BoundaryClass.fold_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.BoundaryClass.fold_eq_zero

#check TopComb.NerveMaps.BoundaryClass.const_eq_zero
/-- info: 'TopComb.NerveMaps.BoundaryClass.const_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.BoundaryClass.const_eq_zero

#check TopComb.NerveMaps.IsLayerMap.sum_obstruction_eq_zero
/-- info: 'TopComb.NerveMaps.IsLayerMap.sum_obstruction_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.sum_obstruction_eq_zero

#check TopComb.NerveMaps.IsLayerMap.exists_step
/-- info: 'TopComb.NerveMaps.IsLayerMap.exists_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsLayerMap.exists_step

#check TopComb.NerveMaps.PointCovering.isNerveOf
/-- info: 'TopComb.NerveMaps.PointCovering.isNerveOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.PointCovering.isNerveOf

#check TopComb.NerveMaps.PointCovering.nerve_anti
/-- info: 'TopComb.NerveMaps.PointCovering.nerve_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.PointCovering.nerve_anti

#check TopComb.NerveMaps.PointCovering.sets_index
/-- info: 'TopComb.NerveMaps.PointCovering.sets_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.PointCovering.sets_index

#check TopComb.NerveMaps.PointCovering.exists_refines
/-- info: 'TopComb.NerveMaps.PointCovering.exists_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.PointCovering.exists_refines

#check TopComb.NerveMaps.nerveMap_comp
/-- info: 'TopComb.NerveMaps.nerveMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.nerveMap_comp

#check TopComb.NerveMaps.notMem_bot
/-- info: 'TopComb.NerveMaps.notMem_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.notMem_bot

#check TopComb.NerveMaps.IsTuple.exists_cell
/-- info: 'TopComb.NerveMaps.IsTuple.exists_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsTuple.exists_cell

#check TopComb.NerveMaps.isTuple_cell
/-- info: 'TopComb.NerveMaps.isTuple_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.isTuple_cell

#check TopComb.NerveMaps.tupleEval_ofFun
/-- info: 'TopComb.NerveMaps.tupleEval_ofFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.tupleEval_ofFun

#check TopComb.NerveMaps.cochain_eq_of_tupleEval
/-- info: 'TopComb.NerveMaps.cochain_eq_of_tupleEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.cochain_eq_of_tupleEval

#check TopComb.NerveMaps.tupleEval_d_eq_coboundary
/-- info: 'TopComb.NerveMaps.tupleEval_d_eq_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.tupleEval_d_eq_coboundary

#check TopComb.NerveMaps.exists_class
/-- info: 'TopComb.NerveMaps.exists_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_class

#check TopComb.NerveMaps.Represents.congr
/-- info: 'TopComb.NerveMaps.Represents.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.congr

#check TopComb.NerveMaps.Represents.smul
/-- info: 'TopComb.NerveMaps.Represents.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.smul

#check TopComb.NerveMaps.Represents.coboundary_eq_zero
/-- info: 'TopComb.NerveMaps.Represents.coboundary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.coboundary_eq_zero

#check TopComb.NerveMaps.Represents.mono
/-- info: 'TopComb.NerveMaps.Represents.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.mono

#check TopComb.NerveMaps.Represents.eq_zero_of_coboundary
/-- info: 'TopComb.NerveMaps.Represents.eq_zero_of_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.eq_zero_of_coboundary

#check TopComb.NerveMaps.Represents.exists_coboundary
/-- info: 'TopComb.NerveMaps.Represents.exists_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.exists_coboundary

#check TopComb.NerveMaps.Represents.ringCup
/-- info: 'TopComb.NerveMaps.Represents.ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Represents.ringCup

#check TopComb.NerveMaps.exists_represents
/-- info: 'TopComb.NerveMaps.exists_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_represents

#check TopComb.NerveMaps.IsTuple.anti
/-- info: 'TopComb.NerveMaps.IsTuple.anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsTuple.anti

#check TopComb.NerveMaps.IsCoboundaryOn.mono
/-- info: 'TopComb.NerveMaps.IsCoboundaryOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsCoboundaryOn.mono

#check TopComb.NerveMaps.IsCocycleOn.mono
/-- info: 'TopComb.NerveMaps.IsCocycleOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsCocycleOn.mono

#check TopComb.NerveMaps.RepresentsRing.mono
/-- info: 'TopComb.NerveMaps.RepresentsRing.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.mono

#check TopComb.NerveMaps.coboundary_comp
/-- info: 'TopComb.NerveMaps.coboundary_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.coboundary_comp

#check TopComb.NerveMaps.IsCoboundaryOn.isCocycleOn
/-- info: 'TopComb.NerveMaps.IsCoboundaryOn.isCocycleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.IsCoboundaryOn.isCocycleOn

#check TopComb.NerveMaps.RepresentsRing.isCocycleOn
/-- info: 'TopComb.NerveMaps.RepresentsRing.isCocycleOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.isCocycleOn

#check TopComb.NerveMaps.RepresentsRing.congr
/-- info: 'TopComb.NerveMaps.RepresentsRing.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.congr

#check TopComb.NerveMaps.Vanishes.congr
/-- info: 'TopComb.NerveMaps.Vanishes.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Vanishes.congr

#check TopComb.NerveMaps.Vanishes.of_ker
/-- info: 'TopComb.NerveMaps.Vanishes.of_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Vanishes.of_ker

#check TopComb.NerveMaps.Vanishes.of_subsingleton
/-- info: 'TopComb.NerveMaps.Vanishes.of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Vanishes.of_subsingleton

#check TopComb.NerveMaps.Vanishes.of_card_eq_two_pow
/-- info: 'TopComb.NerveMaps.Vanishes.of_card_eq_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.Vanishes.of_card_eq_two_pow

#check TopComb.NerveMaps.exists_lift
/-- info: 'TopComb.NerveMaps.exists_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_lift

#check TopComb.NerveMaps.strictMono_front
/-- info: 'TopComb.NerveMaps.strictMono_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.strictMono_front

#check TopComb.NerveMaps.strictMono_back
/-- info: 'TopComb.NerveMaps.strictMono_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.strictMono_back

#check TopComb.NerveMaps.RepresentsRing.eq_zero_of_isCoboundaryOn
/-- info: 'TopComb.NerveMaps.RepresentsRing.eq_zero_of_isCoboundaryOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.eq_zero_of_isCoboundaryOn

#check TopComb.NerveMaps.RepresentsRing.exists_isCoboundaryOn
/-- info: 'TopComb.NerveMaps.RepresentsRing.exists_isCoboundaryOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.exists_isCoboundaryOn

#check TopComb.NerveMaps.RepresentsRing.smul
/-- info: 'TopComb.NerveMaps.RepresentsRing.smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.smul

#check TopComb.NerveMaps.RepresentsRing.ringCup
/-- info: 'TopComb.NerveMaps.RepresentsRing.ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.RepresentsRing.ringCup

#check TopComb.NerveMaps.exists_representsRing
/-- info: 'TopComb.NerveMaps.exists_representsRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_representsRing

#check TopComb.NerveMaps.vanishes_of_subsingleton
/-- info: 'TopComb.NerveMaps.vanishes_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.vanishes_of_subsingleton

#check TopComb.NerveMaps.fourTwo_surjective
/-- info: 'TopComb.NerveMaps.fourTwo_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.fourTwo_surjective

#check TopComb.NerveMaps.twoFour_fourTwo
/-- info: 'TopComb.NerveMaps.twoFour_fourTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.twoFour_fourTwo

#check TopComb.NerveMaps.twoFour_injective
/-- info: 'TopComb.NerveMaps.twoFour_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.twoFour_injective

#check TopComb.NerveMaps.exists_twoFour_eq
/-- info: 'TopComb.NerveMaps.exists_twoFour_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_twoFour_eq

#check TopComb.NerveMaps.ringCup_self_eq_zero_of_odd
/-- info: 'TopComb.NerveMaps.ringCup_self_eq_zero_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.ringCup_self_eq_zero_of_odd

#check TopComb.NerveMaps.coboundary_cupFun
/-- info: 'TopComb.NerveMaps.coboundary_cupFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.coboundary_cupFun

#check TopComb.NerveMaps.simplexMap_comp
/-- info: 'TopComb.NerveMaps.simplexMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.simplexMap_comp

#check TopComb.NerveMaps.simplexMap_id
/-- info: 'TopComb.NerveMaps.simplexMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.simplexMap_id

#check TopComb.NerveMaps.onTuples_id
/-- info: 'TopComb.NerveMaps.onTuples_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.onTuples_id

#check TopComb.NerveMaps.onTuples_comp
/-- info: 'TopComb.NerveMaps.onTuples_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.onTuples_comp

#check TopComb.NerveMaps.scob_eq
/-- info: 'TopComb.NerveMaps.scob_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scob_eq

#check TopComb.NerveMaps.coboundary_onTuples
/-- info: 'TopComb.NerveMaps.coboundary_onTuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.coboundary_onTuples

#check TopComb.NerveMaps.scob_scob
/-- info: 'TopComb.NerveMaps.scob_scob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scob_scob

#check TopComb.NerveMaps.scob_sub
/-- info: 'TopComb.NerveMaps.scob_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scob_sub

#check TopComb.NerveMaps.scob_spull
/-- info: 'TopComb.NerveMaps.scob_spull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scob_spull

#check TopComb.NerveMaps.onTuples_scup
/-- info: 'TopComb.NerveMaps.onTuples_scup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.onTuples_scup

#check TopComb.NerveMaps.scup_spull
/-- info: 'TopComb.NerveMaps.scup_spull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scup_spull

#check TopComb.NerveMaps.scob_scup_of_right
/-- info: 'TopComb.NerveMaps.scob_scup_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scob_scup_of_right

#check TopComb.NerveMaps.values_scochain
/-- info: 'TopComb.NerveMaps.values_scochain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.values_scochain

#check TopComb.NerveMaps.scochain_scob
/-- info: 'TopComb.NerveMaps.scochain_scob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scochain_scob

#check TopComb.NerveMaps.scochain_spull
/-- info: 'TopComb.NerveMaps.scochain_spull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scochain_spull

#check TopComb.NerveMaps.scochain_scup
/-- info: 'TopComb.NerveMaps.scochain_scup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.scochain_scup

#check TopComb.NerveMaps.exists_sRepresents
/-- info: 'TopComb.NerveMaps.exists_sRepresents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_sRepresents

#check TopComb.NerveMaps.exists_class_of_scob
/-- info: 'TopComb.NerveMaps.exists_class_of_scob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_class_of_scob

#check TopComb.NerveMaps.SRepresents.scob_eq_zero
/-- info: 'TopComb.NerveMaps.SRepresents.scob_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.scob_eq_zero

#check TopComb.NerveMaps.SRepresents.eq_iff
/-- info: 'TopComb.NerveMaps.SRepresents.eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.eq_iff

#check TopComb.NerveMaps.SRepresents.zero
/-- info: 'TopComb.NerveMaps.SRepresents.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.zero

#check TopComb.NerveMaps.SRepresents.eq_zero_iff
/-- info: 'TopComb.NerveMaps.SRepresents.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.eq_zero_iff

#check TopComb.NerveMaps.SRepresents.map
/-- info: 'TopComb.NerveMaps.SRepresents.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.map

#check TopComb.NerveMaps.SRepresents.cup
/-- info: 'TopComb.NerveMaps.SRepresents.cup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.SRepresents.cup

#check TopComb.NerveMaps.layerFace_succAbove
/-- info: 'TopComb.NerveMaps.layerFace_succAbove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.layerFace_succAbove

#check TopComb.NerveMaps.isTuple_top
/-- info: 'TopComb.NerveMaps.isTuple_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.isTuple_top

#check TopComb.NerveMaps.sum_values_eq_zero
/-- info: 'TopComb.NerveMaps.sum_values_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.sum_values_eq_zero

#check TopComb.NerveMaps.exists_valueHom
/-- info: 'TopComb.NerveMaps.exists_valueHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_valueHom

#check TopComb.NerveMaps.exists_change_const
/-- info: 'TopComb.NerveMaps.exists_change_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_change_const

#check TopComb.NerveMaps.exists_finer_step
/-- info: 'TopComb.NerveMaps.exists_finer_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_finer_step

#check TopComb.NerveMaps.exists_extension_of_vanishes
/-- info: 'TopComb.NerveMaps.exists_extension_of_vanishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_extension_of_vanishes

#check TopComb.NerveMaps.ringCup_self_eq_zero_of_values
/-- info: 'TopComb.NerveMaps.ringCup_self_eq_zero_of_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.ringCup_self_eq_zero_of_values

#check TopComb.NerveMaps.exists_cocycle_of_small
/-- info: 'TopComb.NerveMaps.exists_cocycle_of_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_cocycle_of_small

#check TopComb.NerveMaps.layerFace_comp
/-- info: 'TopComb.NerveMaps.layerFace_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.layerFace_comp

#check TopComb.NerveMaps.rimSum_scob
/-- info: 'TopComb.NerveMaps.rimSum_scob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimSum_scob

#check TopComb.NerveMaps.rimMin_le
/-- info: 'TopComb.NerveMaps.rimMin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimMin_le

#check TopComb.NerveMaps.continuous_rimMin
/-- info: 'TopComb.NerveMaps.continuous_rimMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.continuous_rimMin

#check TopComb.NerveMaps.rimExcess_pos
/-- info: 'TopComb.NerveMaps.rimExcess_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimExcess_pos

#check TopComb.NerveMaps.rimPoint_weights
/-- info: 'TopComb.NerveMaps.rimPoint_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimPoint_weights

#check TopComb.NerveMaps.continuous_rimPoint
/-- info: 'TopComb.NerveMaps.continuous_rimPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.continuous_rimPoint

#check TopComb.NerveMaps.rimPoint_mem
/-- info: 'TopComb.NerveMaps.rimPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimPoint_mem

#check TopComb.NerveMaps.weights_facet_zero_succ
/-- info: 'TopComb.NerveMaps.weights_facet_zero_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.weights_facet_zero_succ

#check TopComb.NerveMaps.weights_map_succAbove_self
/-- info: 'TopComb.NerveMaps.weights_map_succAbove_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.weights_map_succAbove_self

#check TopComb.NerveMaps.facet_zero_mem_rimOpen
/-- info: 'TopComb.NerveMaps.facet_zero_mem_rimOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.facet_zero_mem_rimOpen

#check TopComb.NerveMaps.rimRetract_facet
/-- info: 'TopComb.NerveMaps.rimRetract_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimRetract_facet

#check TopComb.NerveMaps.exists_rimSum_ne_zero
/-- info: 'TopComb.NerveMaps.exists_rimSum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_rimSum_ne_zero

#check TopComb.NerveMaps.coboundary_rimTuples
/-- info: 'TopComb.NerveMaps.coboundary_rimTuples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.coboundary_rimTuples

#check TopComb.NerveMaps.rimSum_scup
/-- info: 'TopComb.NerveMaps.rimSum_scup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimSum_scup

#check TopComb.NerveMaps.rimSum_sub
/-- info: 'TopComb.NerveMaps.rimSum_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimSum_sub

#check TopComb.NerveMaps.cohomologyMap_eq_of_homotopic
/-- info: 'TopComb.NerveMaps.cohomologyMap_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.cohomologyMap_eq_of_homotopic

#check TopComb.NerveMaps.cohomologyMap_comp_apply
/-- info: 'TopComb.NerveMaps.cohomologyMap_comp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.cohomologyMap_comp_apply

#check TopComb.NerveMaps.cohomologyMap_id_apply
/-- info: 'TopComb.NerveMaps.cohomologyMap_id_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.cohomologyMap_id_apply

#check TopComb.NerveMaps.cylIncl_homotopic
/-- info: 'TopComb.NerveMaps.cylIncl_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.cylIncl_homotopic

#check TopComb.NerveMaps.subsingleton_cylinder
/-- info: 'TopComb.NerveMaps.subsingleton_cylinder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.subsingleton_cylinder

#check TopComb.NerveMaps.hopf_comp
/-- info: 'TopComb.NerveMaps.hopf_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.hopf_comp

#check TopComb.NerveMaps.hopf_eq_of_homotopic
/-- info: 'TopComb.NerveMaps.hopf_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.hopf_eq_of_homotopic

#check TopComb.NerveMaps.hopf_eq_zero_of_cone
/-- info: 'TopComb.NerveMaps.hopf_eq_zero_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.hopf_eq_zero_of_cone

#check TopComb.NerveMaps.nonempty_rim_homeomorph
/-- info: 'TopComb.NerveMaps.nonempty_rim_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.nonempty_rim_homeomorph

#check TopComb.NerveMaps.subsingleton_sphere
/-- info: 'TopComb.NerveMaps.subsingleton_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.subsingleton_sphere

#check TopComb.NerveMaps.subsingleton_rim
/-- info: 'TopComb.NerveMaps.subsingleton_rim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.subsingleton_rim

#check TopComb.NerveMaps.rim_class_eq
/-- info: 'TopComb.NerveMaps.rim_class_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rim_class_eq

#check TopComb.NerveMaps.rimSum_ne_zero
/-- info: 'TopComb.NerveMaps.rimSum_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.rimSum_ne_zero

#check TopComb.NerveMaps.exists_sRepresents_const_eq_zero
/-- info: 'TopComb.NerveMaps.exists_sRepresents_const_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_sRepresents_const_eq_zero

#check TopComb.NerveMaps.exists_value_ne_zero
/-- info: 'TopComb.NerveMaps.exists_value_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.exists_value_ne_zero

#check TopComb.NerveMaps.ringCup_self_eq_zero
/-- info: 'TopComb.NerveMaps.ringCup_self_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.ringCup_self_eq_zero

#check TopComb.NerveMaps.eq_of_ringCup_self_ne_zero
/-- info: 'TopComb.NerveMaps.eq_of_ringCup_self_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.eq_of_ringCup_self_ne_zero

#check TopComb.NerveMaps.subsingleton_of_basis
/-- info: 'TopComb.NerveMaps.subsingleton_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.subsingleton_of_basis

#check TopComb.NerveMaps.ne_zero_of_basis
/-- info: 'TopComb.NerveMaps.ne_zero_of_basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.ne_zero_of_basis

#check TopComb.NerveMaps.HasSquare.of_projectiveSpace
/-- info: 'TopComb.NerveMaps.HasSquare.of_projectiveSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.HasSquare.of_projectiveSpace

#check TopComb.NerveMaps.HasSquare.of_projectiveSum
/-- info: 'TopComb.NerveMaps.HasSquare.of_projectiveSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.HasSquare.of_projectiveSum

#check TopComb.NerveMaps.involution_sphereProduct_of_hasSquare
/-- info: 'TopComb.NerveMaps.involution_sphereProduct_of_hasSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.involution_sphereProduct_of_hasSquare

#check TopComb.NerveMaps.nonempty_sphereModel
/-- info: 'TopComb.NerveMaps.nonempty_sphereModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.nonempty_sphereModel

#check TopComb.NerveMaps.isConeSquareZero
/-- info: 'TopComb.NerveMaps.isConeSquareZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.isConeSquareZero

#check TopComb.NerveMaps.mem_of_hasSquare
/-- info: 'TopComb.NerveMaps.mem_of_hasSquare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NerveMaps.mem_of_hasSquare
