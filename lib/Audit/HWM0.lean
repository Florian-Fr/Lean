import TopComb.HW.Statement

/-! The PL Haefliger–Weber theorem (`TopComb/HW/Statement.lean`): definitions, and the public
results with their transitive axioms. `WeberStmt`, `NondegAEStmt` and `FKTStmt` are statements
(`Prop`s) that the library does not prove. -/

#check TopComb.HW.OddSphereMap
#check TopComb.HW.PLEmbeds
#check TopComb.HW.WeberStmt
#check TopComb.HW.NondegAEStmt
#check TopComb.HW.FKTStmt
#check TopComb.HW.pairOf
#check TopComb.HW.sw2
#check TopComb.HW.vertexLinear

#check TopComb.HW.oddSphereMap_of_continuous_injective
/--
info: 'TopComb.HW.oddSphereMap_of_continuous_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oddSphereMap_of_continuous_injective

#check TopComb.HW.oddSphereMap_of_plEmbeds
/--
info: 'TopComb.HW.oddSphereMap_of_plEmbeds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.oddSphereMap_of_plEmbeds

#check TopComb.HW.tupAct_mem_PiK
/--
info: 'TopComb.HW.tupAct_mem_PiK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.tupAct_mem_PiK

#check TopComb.HW.continuous_sw2
/--
info: 'TopComb.HW.continuous_sw2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.continuous_sw2

#check TopComb.HW.sw2_mem_SW
/--
info: 'TopComb.HW.sw2_mem_SW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.sw2_mem_SW

#check TopComb.HW.sw2_neg
/--
info: 'TopComb.HW.sw2_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.sw2_neg

#check TopComb.HW.exists_srMap_PiK_of_oddSphereMap
/--
info: 'TopComb.HW.exists_srMap_PiK_of_oddSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_srMap_PiK_of_oddSphereMap

#check TopComb.HW.plEmbeds_of_two_mul_add_one_le
/--
info: 'TopComb.HW.plEmbeds_of_two_mul_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plEmbeds_of_two_mul_add_one_le

#check TopComb.HW.weber_of
/--
info: 'TopComb.HW.weber_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weber_of

#check TopComb.HW.plEmbeds_iff_oddSphereMap_of_weber
/--
info: 'TopComb.HW.plEmbeds_iff_oddSphereMap_of_weber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plEmbeds_iff_oddSphereMap_of_weber
