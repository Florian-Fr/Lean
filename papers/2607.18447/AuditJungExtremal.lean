module

import NormedGH.JungExtremal

/-! # Axiom audit: relative Chebyshev radii in the maximum norm -/

#check NormedGH.closedBoundedConvexSets
/--
info: 'NormedGH.closedBoundedConvexSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.closedBoundedConvexSets

#check NormedGH.toReal_chebyshevRadius_pi
/--
info: 'NormedGH.toReal_chebyshevRadius_pi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.toReal_chebyshevRadius_pi

#check NormedGH.toReal_relChebyshevRadius_pi_le
/--
info: 'NormedGH.toReal_relChebyshevRadius_pi_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.toReal_relChebyshevRadius_pi_le

#check NormedGH.toReal_relChebyshevRadius_eq_one
/--
info: 'NormedGH.toReal_relChebyshevRadius_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.toReal_relChebyshevRadius_eq_one

#check NormedGH.exists_relChebyshevRadius_eq_one
/--
info: 'NormedGH.exists_relChebyshevRadius_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.exists_relChebyshevRadius_eq_one

#check NormedGH.isGreatest_relChebyshevRadius_div_diam
/--
info: 'NormedGH.isGreatest_relChebyshevRadius_div_diam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.isGreatest_relChebyshevRadius_div_diam

#check NormedGH.isGreatest_relChebyshevRadius_div_chebyshevRadius
/--
info: 'NormedGH.isGreatest_relChebyshevRadius_div_chebyshevRadius' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.isGreatest_relChebyshevRadius_div_chebyshevRadius

#check NormedGH.relChebyshevRadius_div_diam_eq_iff
/--
info: 'NormedGH.relChebyshevRadius_div_diam_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedGH.relChebyshevRadius_div_diam_eq_iff
