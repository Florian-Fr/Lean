module

import TopComb.TransformationGroups.IntervalMesh

/-! Axiom audit for the invariant step size in interval transport. -/

#check TopComb.exists_invariant_minorant
/--
info: 'TopComb.exists_invariant_minorant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_minorant

#check TopComb.exists_invariant_mesh
/--
info: 'TopComb.exists_invariant_mesh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_mesh
