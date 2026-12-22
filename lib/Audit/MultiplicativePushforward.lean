module

import TopComb.TransformationGroups.MultiplicativePushforward

/-! Axiom audit for multiplicative pushforward of spaces over discrete G-sets,
including equivariance, continuity of the action, and naturality of base change. -/

#check @TopComb.MultiplicativePushforward.smul_apply
/--
info: 'TopComb.MultiplicativePushforward.smul_apply' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.smul_apply

#check @TopComb.MultiplicativePushforward.continuousSMul
/--
info: 'TopComb.MultiplicativePushforward.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.continuousSMul

#check @TopComb.MultiplicativePushforward.continuous_proj
/--
info: 'TopComb.MultiplicativePushforward.continuous_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.continuous_proj

#check @TopComb.MultiplicativePushforward.baseChange
/--
info: 'TopComb.MultiplicativePushforward.baseChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.baseChange

#check @TopComb.MultiplicativePushforward.baseChange_proj
/--
info: 'TopComb.MultiplicativePushforward.baseChange_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.baseChange_proj

#check @TopComb.MultiplicativePushforward.baseChange_apply
/--
info: 'TopComb.MultiplicativePushforward.baseChange_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.baseChange_apply

#check @TopComb.MultiplicativePushforward.baseChange_smul
/--
info: 'TopComb.MultiplicativePushforward.baseChange_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.baseChange_smul

#check @TopComb.MultiplicativePushforward.baseChange_natural
/--
info: 'TopComb.MultiplicativePushforward.baseChange_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MultiplicativePushforward.baseChange_natural
