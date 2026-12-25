module

import TopComb.Geometry.CirclePartition

/-! # Axiom audit: a partition of three-dimensional space into circles -/

#check TopComb.exists_isPartition_isRoundCircle
/--
info: 'TopComb.exists_isPartition_isRoundCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPartition_isRoundCircle

#check TopComb.exists_pairwiseDisjoint_isRoundCircle
/--
info: 'TopComb.exists_pairwiseDisjoint_isRoundCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pairwiseDisjoint_isRoundCircle

#check TopComb.isRoundCircle_puncturedSphereCircle
/--
info: 'TopComb.isRoundCircle_puncturedSphereCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isRoundCircle_puncturedSphereCircle
