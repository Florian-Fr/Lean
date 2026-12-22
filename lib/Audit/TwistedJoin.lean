module

import TopComb.TransformationGroups.TwistedJoinBundle

/-! Milnor joins, equivariant homotopy uniqueness, and the universal twisted bundle
(tom Dieck, *Transformation Groups*, I(6.14), I(8.11)–(8.12)). -/

#check TopComb.MilnorJoin
/--
info: 'TopComb.MilnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin

#check TopComb.MilnorJoin.ext
/--
info: 'TopComb.MilnorJoin.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.ext

#check TopComb.MilnorJoin.exists_pos
/--
info: 'TopComb.MilnorJoin.exists_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.exists_pos

#check TopComb.MilnorJoin.continuous_weight
/--
info: 'TopComb.MilnorJoin.continuous_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.continuous_weight

#check TopComb.MilnorJoin.continuous_label
/--
info: 'TopComb.MilnorJoin.continuous_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.continuous_label

#check TopComb.MilnorJoin.continuous
/--
info: 'TopComb.MilnorJoin.continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.continuous

#check TopComb.MilnorJoin.weight_smul
/--
info: 'TopComb.MilnorJoin.weight_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.weight_smul

#check TopComb.MilnorJoin.label_smul
/--
info: 'TopComb.MilnorJoin.label_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.label_smul

#check TopComb.MilnorJoin.equivariant_homotopy
/--
info: 'TopComb.MilnorJoin.equivariant_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.equivariant_homotopy

#check TopComb.TwistedBundle.JoinTotal
/--
info: 'TopComb.TwistedBundle.JoinTotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.JoinTotal

#check TopComb.TwistedBundle.JoinBase
/--
info: 'TopComb.TwistedBundle.JoinBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.JoinBase

#check TopComb.TwistedBundle.joinProj
/--
info: 'TopComb.TwistedBundle.joinProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.joinProj

#check TopComb.TwistedBundle.joinBaseAction
/--
info: 'TopComb.TwistedBundle.joinBaseAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.joinBaseAction

#check TopComb.TwistedBundle.continuous_joinProj
/--
info: 'TopComb.TwistedBundle.continuous_joinProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_joinProj

#check TopComb.TwistedBundle.joinProj_smul
/--
info: 'TopComb.TwistedBundle.joinProj_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.joinProj_smul

#check TopComb.TwistedBundle.continuous_join_left
/--
info: 'TopComb.TwistedBundle.continuous_join_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_join_left

#check TopComb.TwistedBundle.continuous_join_right
/--
info: 'TopComb.TwistedBundle.continuous_join_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_join_right

#check TopComb.TwistedBundle.continuous_join_base
/--
info: 'TopComb.TwistedBundle.continuous_join_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.continuous_join_base

#check TopComb.TwistedBundle.joinPrincipal
/--
info: 'TopComb.TwistedBundle.joinPrincipal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.joinPrincipal

#check TopComb.TwistedBundle.joinTwisted
/--
info: 'TopComb.TwistedBundle.joinTwisted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.joinTwisted

#check TopComb.TwistedBundle.joinNumerable
/--
info: 'TopComb.TwistedBundle.joinNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.joinNumerable

#check TopComb.TwistedBundle.exists_join_map
/--
info: 'TopComb.TwistedBundle.exists_join_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_join_map

#check TopComb.TwistedBundle.IsJoinMap
/--
info: 'TopComb.TwistedBundle.IsJoinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.IsJoinMap

#check TopComb.TwistedBundle.exists_join_bundle_map
/--
info: 'TopComb.TwistedBundle.exists_join_bundle_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.exists_join_bundle_map

#check TopComb.TwistedBundle.join_homotopy
/--
info: 'TopComb.TwistedBundle.join_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TwistedBundle.join_homotopy
