module

import TopComb.Mackey.OrbitFunctions
import TopComb.Mackey.Green
import TopComb.Mackey.BurnsideGreen
import TopComb.Mackey.InductionSets
import TopComb.Mackey.Hyperelementary

/-!
# Axiom audit for Mackey functors on finite `G`-sets

`Mackey/`: Mackey functors on the category of finite `G`-sets and the Mackey functor of functions
on orbits (T. tom Dieck, *Transformation Groups*, II (9.2), (9.3), (9.8)), Green functors and
induction theory (IV (8.9), (9.5)–(9.7), (9.9)–(9.12): induction sets, the defect set,
hyperelementary induction), the Burnside category `Ω(G)`, and the action of spans on
Mackey functors and the universal Green functor (IV (8.1)–(8.13)). Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.MackeyFunctor.pull_push_of_mono

/--
info: 'TopComb.MackeyFunctor.pull_push_of_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.pull_push_of_mono

#check @TopComb.MackeyFunctor.push_pull_of_isIso

/--
info: 'TopComb.MackeyFunctor.push_pull_of_isIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.push_pull_of_isIso

#check @TopComb.OrbitFunction.fiberCard_mul_card

/--
info: 'TopComb.OrbitFunction.fiberCard_mul_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitFunction.fiberCard_mul_card

#check @TopComb.OrbitFunction.card_div_card_map

/--
info: 'TopComb.OrbitFunction.card_div_card_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitFunction.card_div_card_map

#check @TopComb.OrbitFunction.push_comp

/--
info: 'TopComb.OrbitFunction.push_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitFunction.push_comp

#check @TopComb.OrbitFunction.pull_comp

/--
info: 'TopComb.OrbitFunction.pull_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitFunction.pull_comp

#check @TopComb.OrbitFunction.push_pull_of_isPullback

/--
info: 'TopComb.OrbitFunction.push_pull_of_isPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitFunction.push_pull_of_isPullback

#check @TopComb.OrbitFunction.bijective_pull_pull

/--
info: 'TopComb.OrbitFunction.bijective_pull_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitFunction.bijective_pull_pull

#check @TopComb.MackeyFunctor.orbitFunctions

/--
info: 'TopComb.MackeyFunctor.orbitFunctions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.orbitFunctions

#check @TopComb.GreenModule.push_snd_mul_pull

/--
info: 'TopComb.GreenModule.push_snd_mul_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenModule.push_snd_mul_pull

#check @TopComb.GreenModule.exists_splitting

/--
info: 'TopComb.GreenModule.exists_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenModule.exists_splitting

#check @TopComb.GreenModule.exact_push

/--
info: 'TopComb.GreenModule.exact_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenModule.exact_push

#check @TopComb.BurnsideOver.markOver_spanComp
/--
info: 'TopComb.BurnsideOver.markOver_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.markOver_spanComp

#check @TopComb.BurnsideOver.spanComp_assoc
/--
info: 'TopComb.BurnsideOver.spanComp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.spanComp_assoc

#check @TopComb.BurnsideOver.spanComp_classOver
/--
info: 'TopComb.BurnsideOver.spanComp_classOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.spanComp_classOver

#check @TopComb.BurnsideOver.dual_spanComp
/--
info: 'TopComb.BurnsideOver.dual_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.dual_spanComp

#check @TopComb.BurnsideCat.instPreadditive
/--
info: 'TopComb.BurnsideCat.instPreadditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.instPreadditive

#check @TopComb.BurnsideCat.ordinary_comp
/--
info: 'TopComb.BurnsideCat.ordinary_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.ordinary_comp

#check @TopComb.BurnsideCat.transfer_comp
/--
info: 'TopComb.BurnsideCat.transfer_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.transfer_comp

#check @TopComb.BurnsideCat.classOver_eq_transfer_comp_ordinary
/--
info: 'TopComb.BurnsideCat.classOver_eq_transfer_comp_ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.classOver_eq_transfer_comp_ordinary

#check @TopComb.BurnsideCat.dualFunctor_map_map
/--
info: 'TopComb.BurnsideCat.dualFunctor_map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.dualFunctor_map_map

#check @TopComb.MackeyFunctor.eq_push_pull_add_push_pull
/--
info: 'TopComb.MackeyFunctor.eq_push_pull_add_push_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.eq_push_pull_add_push_pull

#check @TopComb.MackeyFunctor.spanAct_classOver
/--
info: 'TopComb.MackeyFunctor.spanAct_classOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.spanAct_classOver

#check @TopComb.MackeyFunctor.spanAct_spanComp
/--
info: 'TopComb.MackeyFunctor.spanAct_spanComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.spanAct_spanComp

#check @TopComb.MackeyFunctor.spanAct_eq_sum
/--
info: 'TopComb.MackeyFunctor.spanAct_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.spanAct_eq_sum

#check @TopComb.MackeyFunctor.toBurnside
/--
info: 'TopComb.MackeyFunctor.toBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.toBurnside

#check @TopComb.BurnsideCat.toMackey
/--
info: 'TopComb.BurnsideCat.toMackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.toMackey

#check @TopComb.BurnsideCat.transfer_comp_ordinary_of_isPullback
/--
info: 'TopComb.BurnsideCat.transfer_comp_ordinary_of_isPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.transfer_comp_ordinary_of_isPullback

#check @TopComb.MackeyFunctor.push_toMackey_toBurnside
/--
info: 'TopComb.MackeyFunctor.push_toMackey_toBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.push_toMackey_toBurnside

#check @TopComb.MackeyFunctor.pull_toMackey_toBurnside
/--
info: 'TopComb.MackeyFunctor.pull_toMackey_toBurnside' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.pull_toMackey_toBurnside

#check @TopComb.burnsideMackey
/--
info: 'TopComb.burnsideMackey' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideMackey

#check @TopComb.burnsideGreen
/--
info: 'TopComb.burnsideGreen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.burnsideGreen

#check @TopComb.BurnsideCat.delta_mul
/--
info: 'TopComb.BurnsideCat.delta_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.delta_mul

#check @TopComb.BurnsideCat.deltaRingHom
/--
info: 'TopComb.BurnsideCat.deltaRingHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideCat.deltaRingHom

#check @TopComb.MackeyFunctor.burnsideModule
/--
info: 'TopComb.MackeyFunctor.burnsideModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.burnsideModule

#check @TopComb.GreenFunctor.unitMap_mul
/--
info: 'TopComb.GreenFunctor.unitMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.unitMap_mul

#check @TopComb.GreenFunctor.push_unitMap
/--
info: 'TopComb.GreenFunctor.push_unitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.push_unitMap

#check @TopComb.GreenFunctor.pull_unitMap
/--
info: 'TopComb.GreenFunctor.pull_unitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.pull_unitMap

#check @TopComb.MackeyFunctor.range_inductionMap_mono
/--
info: 'TopComb.MackeyFunctor.range_inductionMap_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.range_inductionMap_mono

#check @TopComb.MackeyFunctor.range_push_le_range_inductionMap
/--
info: 'TopComb.MackeyFunctor.range_push_le_range_inductionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MackeyFunctor.range_push_le_range_inductionMap

#check @TopComb.GreenFunctor.mul_mem_range_inductionMap
/--
info: 'TopComb.GreenFunctor.mul_mem_range_inductionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.mul_mem_range_inductionMap

#check @TopComb.GreenFunctor.isInductionSet_refine
/--
info: 'TopComb.GreenFunctor.isInductionSet_refine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.isInductionSet_refine

#check @TopComb.GreenFunctor.exists_isInductionSet_forall_le
/--
info: 'TopComb.GreenFunctor.exists_isInductionSet_forall_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.exists_isInductionSet_forall_le

#check @TopComb.GreenFunctor.existsUnique_defectSet
/--
info: 'TopComb.GreenFunctor.existsUnique_defectSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.existsUnique_defectSet

#check @TopComb.uniqueOfIsTerminal
/--
info: 'TopComb.uniqueOfIsTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.uniqueOfIsTerminal

#check @TopComb.BurnsideOver.exists_intCast_eq_add_sum_push
/--
info: 'TopComb.BurnsideOver.exists_intCast_eq_add_sum_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideOver.exists_intCast_eq_add_sum_push

#check @TopComb.GreenFunctor.exists_zsmul_eq_sum_push
/--
info: 'TopComb.GreenFunctor.exists_zsmul_eq_sum_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.exists_zsmul_eq_sum_push

#check @TopComb.isPHyperelementary_of_primeIdeal_eq
/--
info: 'TopComb.isPHyperelementary_of_primeIdeal_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPHyperelementary_of_primeIdeal_eq

#check @TopComb.GreenFunctor.hyperelementary_induction
/--
info: 'TopComb.GreenFunctor.hyperelementary_induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GreenFunctor.hyperelementary_induction
