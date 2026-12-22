module

import TopComb.TransformationGroups.TwistedJoinMetric

/-! Metrizability of the countable Milnor join used for I(8.11)–(8.15). -/

#check TopComb.MilnorJoin.metrizableSpace
/--
info: 'TopComb.MilnorJoin.metrizableSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.metrizableSpace
