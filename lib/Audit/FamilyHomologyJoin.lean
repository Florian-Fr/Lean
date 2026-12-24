module

import TopComb.EquivariantHomotopy.FamilyHomology.UnionPushout
import TopComb.EquivariantHomotopy.FamilyHomology.WeylModels
import TopComb.EquivariantHomotopy.FamilyHomology.CollapseFixedPoints
import TopComb.EquivariantHomotopy.FamilyHomology.NormalizerComponent
import TopComb.EquivariantHomotopy.FamilyHomology.JoinSaturation

/-! # Axiom audit of models and fixed points of classifying spaces of families

Checks for the declarations of `UnionPushout`, `WeylModels`, `CollapseFixedPoints`,
`NormalizerComponent` and `JoinSaturation` in `EquivariantHomotopy/FamilyHomology/` that they
depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/FamilyHomologyJoin.lean`.
-/

#check @TopComb.joinRange
/--
info: 'TopComb.joinRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinRange

#check @TopComb.isClosed_joinRange
/--
info: 'TopComb.isClosed_joinRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_joinRange

#check @TopComb.nonempty_joinRangeEquiv
/--
info: 'TopComb.nonempty_joinRangeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_joinRangeEquiv

#check @TopComb.weight_eq_zero_of_mem_joinRange
/--
info: 'TopComb.weight_eq_zero_of_mem_joinRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weight_eq_zero_of_mem_joinRange

#check @TopComb.mem_joinRange_of_weight_eq_zero
/--
info: 'TopComb.mem_joinRange_of_weight_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_joinRange_of_weight_eq_zero

#check @TopComb.nonempty_traceEquiv
/--
info: 'TopComb.nonempty_traceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_traceEquiv

#check @TopComb.isGCofibration_traceSub
/--
info: 'TopComb.isGCofibration_traceSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCofibration_traceSub

#check @TopComb.exists_union_classifying
/--
info: 'TopComb.exists_union_classifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_union_classifying

#check @TopComb.stabilizer_fixedPoints_quotient
/--
info: 'TopComb.stabilizer_fixedPoints_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_fixedPoints_quotient

#check @TopComb.isFamilyNumerable_weyl_of_normalizer
/--
info: 'TopComb.isFamilyNumerable_weyl_of_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_weyl_of_normalizer

#check @TopComb.IsFamilyNumerable.fixedPoints_weyl
/--
info: 'TopComb.IsFamilyNumerable.fixedPoints_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.fixedPoints_weyl

#check @TopComb.nonempty_fixedPoints_equiv_milnorJoin
/--
info: 'TopComb.nonempty_fixedPoints_equiv_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_equiv_milnorJoin

#check @TopComb.PointedEquivalent
/--
info: 'TopComb.PointedEquivalent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivalent

#check @TopComb.addPointHomotopy
/--
info: 'TopComb.addPointHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addPointHomotopy

#check @TopComb.pointedEquivalent_addPoint
/--
info: 'TopComb.pointedEquivalent_addPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedEquivalent_addPoint

#check @TopComb.pt_mem_fixedPoints
/--
info: 'TopComb.pt_mem_fixedPoints' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pt_mem_fixedPoints

#check @TopComb.exists_collapse_fixedPoints_homeomorph
/--
info: 'TopComb.exists_collapse_fixedPoints_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_collapse_fixedPoints_homeomorph

#check @TopComb.pointedEquivalent_collapse_fixedPoints
/--
info: 'TopComb.pointedEquivalent_collapse_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedEquivalent_collapse_fixedPoints

#check @TopComb.mem_normalizer_of_le_conjPreimage
/--
info: 'TopComb.mem_normalizer_of_le_conjPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_le_conjPreimage

#check @TopComb.exists_coset_neighborhood
/--
info: 'TopComb.exists_coset_neighborhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coset_neighborhood

#check @TopComb.exists_open_mem_normalizer
/--
info: 'TopComb.exists_open_mem_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_mem_normalizer

#check @TopComb.normalizer_coset_mem_fixedPoints
/--
info: 'TopComb.normalizer_coset_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizer_coset_mem_fixedPoints

#check @TopComb.isOpen_singleton_normalizer_coset
/--
info: 'TopComb.isOpen_singleton_normalizer_coset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_singleton_normalizer_coset

#check @TopComb.connectedComponent_normalizer_coset
/--
info: 'TopComb.connectedComponent_normalizer_coset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponent_normalizer_coset

#check @TopComb.eq_zero_of_fixed_of_chart
/--
info: 'TopComb.eq_zero_of_fixed_of_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_fixed_of_chart

#check @TopComb.joinPartition
/--
info: 'TopComb.joinPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPartition

#check @TopComb.half_doldSup_lt_of_joinPartition
/--
info: 'TopComb.half_doldSup_lt_of_joinPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.half_doldSup_lt_of_joinPartition

#check @TopComb.weight_pos_of_joinPartition
/--
info: 'TopComb.weight_pos_of_joinPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weight_pos_of_joinPartition

#check @TopComb.weight_pos_of_mem_tsupport
/--
info: 'TopComb.weight_pos_of_mem_tsupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weight_pos_of_mem_tsupport

#check @TopComb.joinPartition_smul
/--
info: 'TopComb.joinPartition_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPartition_smul

#check @TopComb.exists_common_value_map
/--
info: 'TopComb.exists_common_value_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_value_map

#check @TopComb.weylJoinIncl
/--
info: 'TopComb.weylJoinIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylJoinIncl

#check @TopComb.weylJoinIncl_smul
/--
info: 'TopComb.weylJoinIncl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylJoinIncl_smul

#check @TopComb.weylJoinIncl_mem_fixedPoints
/--
info: 'TopComb.weylJoinIncl_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylJoinIncl_mem_fixedPoints

#check @TopComb.continuous_normalizerQuotientToCoset
/--
info: 'TopComb.continuous_normalizerQuotientToCoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_normalizerQuotientToCoset

#check @TopComb.continuous_weylJoinIncl
/--
info: 'TopComb.continuous_weylJoinIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_weylJoinIncl

#check @TopComb.mem_normalizer_of_coset_mem_fixedPoints
/--
info: 'TopComb.mem_normalizer_of_coset_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_coset_mem_fixedPoints

#check @TopComb.exists_weylJoinIncl_eq
/--
info: 'TopComb.exists_weylJoinIncl_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weylJoinIncl_eq

#check @TopComb.exists_map_near_fixedSaturation
/--
info: 'TopComb.exists_map_near_fixedSaturation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_map_near_fixedSaturation
