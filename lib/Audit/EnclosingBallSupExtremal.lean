module

import TopComb.Convex.EnclosingBallSupExtremal

/-! # Axiom audit: extremal sets for enclosing balls in the maximum norm -/

#check TopComb.JungExtremal.apex
/--
info: 'TopComb.JungExtremal.apex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.apex

#check TopComb.JungExtremal.vertex
/--
info: 'TopComb.JungExtremal.vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.vertex

#check TopComb.JungExtremal.mem_convexHull_insert_iff
/--
info: 'TopComb.JungExtremal.mem_convexHull_insert_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.mem_convexHull_insert_iff

#check TopComb.JungExtremal.exists_one_le_dist
/--
info: 'TopComb.JungExtremal.exists_one_le_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.exists_one_le_dist

#check TopComb.JungExtremal.diam_eq
/--
info: 'TopComb.JungExtremal.diam_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.diam_eq

#check TopComb.JungExtremal.exists_center
/--
info: 'TopComb.JungExtremal.exists_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.exists_center

#check TopComb.JungExtremal.exists_simplices
/--
info: 'TopComb.JungExtremal.exists_simplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JungExtremal.exists_simplices

#check TopComb.diam_eq_iff_exists_simplices
/--
info: 'TopComb.diam_eq_iff_exists_simplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diam_eq_iff_exists_simplices
