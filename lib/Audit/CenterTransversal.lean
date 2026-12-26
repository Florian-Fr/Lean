module

import TopComb.CenterTransversal.Overview

/-!
# Axiom audit for center transversals

The modules of `TopComb/CenterTransversal/`. Every guarded axiom list is
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.CenterTransversal.exists_starProjection_eq_zero
/--
info: 'TopComb.CenterTransversal.exists_starProjection_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CenterTransversal.exists_starProjection_eq_zero

#check @TopComb.CenterTransversal.exists_starProjection_eq
/--
info: 'TopComb.CenterTransversal.exists_starProjection_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CenterTransversal.exists_starProjection_eq

#check @TopComb.CenterTransversal.exists_starProjection_eq_of_convex
/--
info: 'TopComb.CenterTransversal.exists_starProjection_eq_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CenterTransversal.exists_starProjection_eq_of_convex

#check @TopComb.CenterTransversal.exists_subspace_forall_le_measureReal
/--
info: 'TopComb.CenterTransversal.exists_subspace_forall_le_measureReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CenterTransversal.exists_subspace_forall_le_measureReal

#check @TopComb.CenterTransversal.exists_affineSubspace
/--
info: 'TopComb.CenterTransversal.exists_affineSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CenterTransversal.exists_affineSubspace

#check @TopComb.CenterTransversal.exists_hyperplane_half_le
/--
info: 'TopComb.CenterTransversal.exists_hyperplane_half_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CenterTransversal.exists_hyperplane_half_le
