module

import TopComb.Polytopes.ZonotopeFaces

/-! The faces of zonotopes and of central hyperplane arrangements.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Polytopes.zonotopeMaxFace_subset_iff
/--
info: 'TopComb.Polytopes.zonotopeMaxFace_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.zonotopeMaxFace_subset_iff

#check @TopComb.Polytopes.zonotopeFaceEquiv
/--
info: 'TopComb.Polytopes.zonotopeFaceEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.zonotopeFaceEquiv

#check @TopComb.Polytopes.zonotopeFaceEquiv_subset_iff
/--
info: 'TopComb.Polytopes.zonotopeFaceEquiv_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.zonotopeFaceEquiv_subset_iff

#check @TopComb.Polytopes.ncard_extremePoints_zonotope
/--
info: 'TopComb.Polytopes.ncard_extremePoints_zonotope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.ncard_extremePoints_zonotope
