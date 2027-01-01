import TopComb.CrossIndexG.Basic
import TopComb.CrossIndexG.Bounds
import TopComb.CrossIndexG.Join
import TopComb.CrossIndexG.Levels

/-! Public statements of arXiv:2605.12909 (cross-index for a general group, part A) and their
 transitive axioms. -/

#check TopComb.CrossIndexG.xind_le_iff
/--
info: 'TopComb.CrossIndexG.xind_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_iff

#check TopComb.CrossIndexG.xind_eq_natCast_iff
/--
info: 'TopComb.CrossIndexG.xind_eq_natCast_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_eq_natCast_iff

#check TopComb.CrossIndexG.xind_mono
/--
info: 'TopComb.CrossIndexG.xind_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_mono

#check TopComb.CrossIndexG.xind_subMulAction_le
/--
info: 'TopComb.CrossIndexG.xind_subMulAction_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_subMulAction_le

#check TopComb.CrossIndexG.xind_le_zero_iff
/--
info: 'TopComb.CrossIndexG.xind_le_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_zero_iff

#check TopComb.CrossIndexG.xind_eq_top_of_smul_eq
/--
info: 'TopComb.CrossIndexG.xind_eq_top_of_smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_eq_top_of_smul_eq

#check TopComb.CrossIndexG.isFreeAction_of_xind_lt_top
/--
info: 'TopComb.CrossIndexG.isFreeAction_of_xind_lt_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isFreeAction_of_xind_lt_top

#check TopComb.CrossIndexG.Qn.isFreeAction
/--
info: 'TopComb.CrossIndexG.Qn.isFreeAction' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.Qn.isFreeAction

#check TopComb.CrossIndexG.exists_sign
/--
info: 'TopComb.CrossIndexG.exists_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_sign

#check TopComb.CrossIndexG.xind_le_krullDim
/--
info: 'TopComb.CrossIndexG.xind_le_krullDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_krullDim

#check TopComb.CrossIndexG.xind_Qn
/--
info: 'TopComb.CrossIndexG.xind_Qn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_Qn

#check TopComb.CrossIndexG.xind_le_of_forall_finite
/--
info: 'TopComb.CrossIndexG.xind_le_of_forall_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_of_forall_finite

#check TopComb.CrossIndexG.xind_eq_iSup_finite
/--
info: 'TopComb.CrossIndexG.xind_eq_iSup_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_eq_iSup_finite

#check TopComb.CrossIndexG.succ_xind_units_eq_crossLevels
/--
info: 'TopComb.CrossIndexG.succ_xind_units_eq_crossLevels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_units_eq_crossLevels

#check TopComb.CrossIndexG.xind_units_eq_iff_crossIndex
/--
info: 'TopComb.CrossIndexG.xind_units_eq_iff_crossIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_units_eq_iff_crossIndex

#check TopComb.CrossIndexG.isFreeAction_lexSum
/--
info: 'TopComb.CrossIndexG.isFreeAction_lexSum' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isFreeAction_lexSum

#check TopComb.CrossIndexG.GMap.val_inl_lt_val_inr
/--
info: 'TopComb.CrossIndexG.GMap.val_inl_lt_val_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.GMap.val_inl_lt_val_inr

#check TopComb.CrossIndexG.exists_split_of_map
/--
info: 'TopComb.CrossIndexG.exists_split_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_split_of_map

#check TopComb.CrossIndexG.succ_xind_lexSum
/--
info: 'TopComb.CrossIndexG.succ_xind_lexSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.succ_xind_lexSum

#check TopComb.CrossIndexG.xind_lexSum
/--
info: 'TopComb.CrossIndexG.xind_lexSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_lexSum

#check TopComb.CrossIndexG.isXPartition_val
/--
info: 'TopComb.CrossIndexG.isXPartition_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.isXPartition_val

#check TopComb.CrossIndexG.exists_map_of_isXPartition
/--
info: 'TopComb.CrossIndexG.exists_map_of_isXPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_map_of_isXPartition

#check TopComb.CrossIndexG.xind_le_iff_exists_isXPartition
/--
info: 'TopComb.CrossIndexG.xind_le_iff_exists_isXPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_le_iff_exists_isXPartition

#check TopComb.CrossIndexG.xind_eq_iff_isXPartition
/--
info: 'TopComb.CrossIndexG.xind_eq_iff_isXPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.xind_eq_iff_isXPartition

#check TopComb.CrossIndexG.exists_levels_of_map
/--
info: 'TopComb.CrossIndexG.exists_levels_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_levels_of_map

#check TopComb.CrossIndexG.exists_levels
/--
info: 'TopComb.CrossIndexG.exists_levels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CrossIndexG.exists_levels
