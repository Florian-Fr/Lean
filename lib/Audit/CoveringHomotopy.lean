module

import TopComb.TransformationGroups.IntervalProduct
import TopComb.TransformationGroups.ParacompactOrbit
import TopComb.TransformationGroups.CoveringHomotopy

/-! # Axiom audit of the library: the covering homotopy theorem

Prints the results of `TopComb.TransformationGroups.IntervalProduct` (product structures over
`V × J` encoded as level moves, gluing along an interval and over a locally finite partition of
unity), of `TopComb.TransformationGroups.ParacompactOrbit` (perfect preimages of paracompact
spaces, complete regularity of `G`-spaces with paracompact orbit space, hereditary paracompactness)
and of `TopComb.TransformationGroups.CoveringHomotopy` (Theorems II.7.1, II.7.3 and II.7.4 of
Bredon's *Introduction to Compact Transformation Groups*), and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CoveringHomotopy.lean`. -/

#check TopComb.IsLevelMove.mono
/-- info: 'TopComb.IsLevelMove.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.mono

#check TopComb.IsLevelMove.move_eq_self
/-- info: 'TopComb.IsLevelMove.move_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.move_eq_self

#check TopComb.IsLevelMove.move_move'
/-- info: 'TopComb.IsLevelMove.move_move'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.move_move'

#check TopComb.LevelMoveCommutes.mono
/-- info: 'TopComb.LevelMoveCommutes.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LevelMoveCommutes.mono

#check TopComb.continuousOn_if_le
/-- info: 'TopComb.continuousOn_if_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_if_le

#check TopComb.IsLevelMove.glueInterval
/-- info: 'TopComb.IsLevelMove.glueInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.glueInterval

#check TopComb.LevelMoveCommutes.glueInterval
/-- info: 'TopComb.LevelMoveCommutes.glueInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LevelMoveCommutes.glueInterval

#check TopComb.isLevelMove_Icc_self
/-- info: 'TopComb.isLevelMove_Icc_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLevelMove_Icc_self

#check TopComb.exists_isLevelMove_of_forall_mem_Icc
/-- info: 'TopComb.exists_isLevelMove_of_forall_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_of_forall_mem_Icc

#check TopComb.partStep_of_mem
/-- info: 'TopComb.partStep_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partStep_of_mem

#check TopComb.partStep_of_notMem
/-- info: 'TopComb.partStep_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partStep_of_notMem

#check TopComb.partSum_cons
/-- info: 'TopComb.partSum_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partSum_cons

#check TopComb.min_mem_Icc_zero_one
/-- info: 'TopComb.min_mem_Icc_zero_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.min_mem_Icc_zero_one

#check TopComb.partStep_spec
/-- info: 'TopComb.partStep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partStep_spec

#check TopComb.partStep_eq_self
/-- info: 'TopComb.partStep_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partStep_eq_self

#check TopComb.partUp_mem
/-- info: 'TopComb.partUp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partUp_mem

#check TopComb.partDown_mem
/-- info: 'TopComb.partDown_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partDown_mem

#check TopComb.partUp_level
/-- info: 'TopComb.partUp_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partUp_level

#check TopComb.partDown_level
/-- info: 'TopComb.partDown_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partDown_level

#check TopComb.partDown_partUp
/-- info: 'TopComb.partDown_partUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partDown_partUp

#check TopComb.partUp_partDown
/-- info: 'TopComb.partUp_partDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partUp_partDown

#check TopComb.partUp_filter
/-- info: 'TopComb.partUp_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partUp_filter

#check TopComb.partDown_filter
/-- info: 'TopComb.partDown_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partDown_filter

#check TopComb.partStep_smul
/-- info: 'TopComb.partStep_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partStep_smul

#check TopComb.partUp_smul
/-- info: 'TopComb.partUp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partUp_smul

#check TopComb.partDown_smul
/-- info: 'TopComb.partDown_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partDown_smul

#check TopComb.continuousOn_partUp
/-- info: 'TopComb.continuousOn_partUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_partUp

#check TopComb.continuousOn_partDown
/-- info: 'TopComb.continuousOn_partDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_partDown

#check TopComb.partSum_sort
/-- info: 'TopComb.partSum_sort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partSum_sort

#check TopComb.partList_eq_filter
/-- info: 'TopComb.partList_eq_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partList_eq_filter

#check TopComb.partSum_partList
/-- info: 'TopComb.partSum_partList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partSum_partList

#check TopComb.exists_isLevelMove_of_partition
/-- info: 'TopComb.exists_isLevelMove_of_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_of_partition

#check TopComb.IsLevelMove.homeomorph
/-- info: 'TopComb.IsLevelMove.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.homeomorph

#check TopComb.IsLevelMove.homeomorph_apply
/-- info: 'TopComb.IsLevelMove.homeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.homeomorph_apply

#check TopComb.IsLevelMove.homeomorph_symm_apply
/-- info: 'TopComb.IsLevelMove.homeomorph_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLevelMove.homeomorph_symm_apply

#check TopComb.levelMoveOfHomeomorph
/-- info: 'TopComb.levelMoveOfHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMoveOfHomeomorph

#check TopComb.levelMoveOfHomeomorph_of_mem
/-- info: 'TopComb.levelMoveOfHomeomorph_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMoveOfHomeomorph_of_mem

#check TopComb.isLevelMove_of_homeomorph
/-- info: 'TopComb.isLevelMove_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLevelMove_of_homeomorph

#check TopComb.levelMoveCommutes_of_homeomorph
/-- info: 'TopComb.levelMoveCommutes_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelMoveCommutes_of_homeomorph

#check TopComb.exists_isLevelMove_of_forall_nhds
/-- info: 'TopComb.exists_isLevelMove_of_forall_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_of_forall_nhds

#check TopComb.paracompactSpace_of_isProperMap
/-- info: 'TopComb.paracompactSpace_of_isProperMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_of_isProperMap

#check TopComb.paracompactSpace_of_orbitRel_quotient
/-- info: 'TopComb.paracompactSpace_of_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_of_orbitRel_quotient

#check TopComb.completelyRegularSpace_of_orbitRel_quotient
/-- info: 'TopComb.completelyRegularSpace_of_orbitRel_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.completelyRegularSpace_of_orbitRel_quotient

#check TopComb.HereditarilyParacompact.paracompactSpace
/-- info: 'TopComb.HereditarilyParacompact.paracompactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HereditarilyParacompact.paracompactSpace

#check TopComb.HereditarilyParacompact.subtype
/-- info: 'TopComb.HereditarilyParacompact.subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HereditarilyParacompact.subtype

#check TopComb.HereditarilyParacompact.of_homeomorph
/-- info: 'TopComb.HereditarilyParacompact.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HereditarilyParacompact.of_homeomorph

#check TopComb.HereditarilyParacompact.of_metrizableSpace
/-- info: 'TopComb.HereditarilyParacompact.of_metrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HereditarilyParacompact.of_metrizableSpace

#check TopComb.productBase_smul
/-- info: 'TopComb.productBase_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productBase_smul

#check TopComb.productLevel_smul
/-- info: 'TopComb.productLevel_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productLevel_smul

#check TopComb.continuous_productBase
/-- info: 'TopComb.continuous_productBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_productBase

#check TopComb.continuous_productLevel
/-- info: 'TopComb.continuous_productLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_productLevel

#check TopComb.productLevel_mem
/-- info: 'TopComb.productLevel_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productLevel_mem

#check TopComb.mk_productBase_productLevel
/-- info: 'TopComb.mk_productBase_productLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_productBase_productLevel

#check TopComb.mk_pointOver
/-- info: 'TopComb.mk_pointOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_pointOver

#check TopComb.productBase_pointOver
/-- info: 'TopComb.productBase_pointOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productBase_pointOver

#check TopComb.productLevel_pointOver
/-- info: 'TopComb.productLevel_pointOver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.productLevel_pointOver

#check TopComb.mk_eq_of_productBase_eq
/-- info: 'TopComb.mk_eq_of_productBase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_eq_of_productBase_eq

#check TopComb.map_subtype_stabilizer_of_isSlice
/-- info: 'TopComb.map_subtype_stabilizer_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_subtype_stabilizer_of_isSlice

#check TopComb.orbitTypeOf_eq_of_isSlice
/-- info: 'TopComb.orbitTypeOf_eq_of_isSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_eq_of_isSlice

#check TopComb.intervalPieceHomeomorph
/-- info: 'TopComb.intervalPieceHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalPieceHomeomorph

#check TopComb.intervalPieceHomeomorph_apply
/-- info: 'TopComb.intervalPieceHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalPieceHomeomorph_apply

#check TopComb.exists_isLevelMove_of_hasLevelMoves
/-- info: 'TopComb.exists_isLevelMove_of_hasLevelMoves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_of_hasLevelMoves

#check TopComb.mem_fixedPoints_of_orbitTypeOf_eq
/-- info: 'TopComb.mem_fixedPoints_of_orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_of_orbitTypeOf_eq

#check TopComb.continuousWithinAt_of_mem_fixedPoints
/-- info: 'TopComb.continuousWithinAt_of_mem_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousWithinAt_of_mem_fixedPoints

#check TopComb.completelyRegularSpace_of_orbitRel_quotient_prod
/-- info: 'TopComb.completelyRegularSpace_of_orbitRel_quotient_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.completelyRegularSpace_of_orbitRel_quotient_prod

#check TopComb.exists_isLevelMove_of_compl_fixed
/-- info: 'TopComb.exists_isLevelMove_of_compl_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLevelMove_of_compl_fixed

#check TopComb.hasLevelMoves_of_forall_subgroup
/-- info: 'TopComb.hasLevelMoves_of_forall_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLevelMoves_of_forall_subgroup

#check TopComb.hasLevelMoves
/-- info: 'TopComb.hasLevelMoves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasLevelMoves

#check TopComb.mem_levelZero
/-- info: 'TopComb.mem_levelZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_levelZero

#check TopComb.t2Space_of_orbitRel_quotient_prod
/-- info: 'TopComb.t2Space_of_orbitRel_quotient_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_of_orbitRel_quotient_prod

#check TopComb.exists_homeomorph_levelZero_prod
/-- info: 'TopComb.exists_homeomorph_levelZero_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_levelZero_prod

#check TopComb.levelZeroOrbitHomeomorph
/-- info: 'TopComb.levelZeroOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.levelZeroOrbitHomeomorph

#check TopComb.stabilizer_eq_stabilizer_fst
/-- info: 'TopComb.stabilizer_eq_stabilizer_fst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_stabilizer_fst

#check TopComb.exists_homeomorph_pullback
/-- info: 'TopComb.exists_homeomorph_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_pullback

#check TopComb.exists_covering_homotopy
/-- info: 'TopComb.exists_covering_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_covering_homotopy

#check TopComb.exists_homeomorph_of_covering_homotopy
/-- info: 'TopComb.exists_homeomorph_of_covering_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_of_covering_homotopy

#check TopComb.exists_equivariantHomeomorph_pullback_of_homotopy
/-- info: 'TopComb.exists_equivariantHomeomorph_pullback_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_pullback_of_homotopy
