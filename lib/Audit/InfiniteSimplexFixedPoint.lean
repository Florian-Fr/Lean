import TopComb.FixedPointTheorems.Schauder

/-! # Axiom audit: fixed points in the infinite-dimensional simplex

D. Rizzolo and F. E. Su, *A fixed point theorem for the infinite-dimensional simplex*
(arXiv:math/0610707), with the fixed point theorems of Schauder and Tychonoff. -/

#check TopComb.mem_infiniteSimplex_iff

/--
info: 'TopComb.mem_infiniteSimplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_infiniteSimplex_iff

#check TopComb.convex_infiniteSimplex

/--
info: 'TopComb.convex_infiniteSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convex_infiniteSimplex

#check TopComb.isCompact_infiniteSimplex

/--
info: 'TopComb.isCompact_infiniteSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompact_infiniteSimplex

#check TopComb.exists_forall_lt_apply_eq

/--
info: 'TopComb.exists_forall_lt_apply_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_lt_apply_eq

#check TopComb.exists_fixedPoint_infiniteSimplex

/--
info: 'TopComb.exists_fixedPoint_infiniteSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoint_infiniteSimplex

#check TopComb.exists_seminorm_sub_apply_le

/--
info: 'TopComb.exists_seminorm_sub_apply_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_seminorm_sub_apply_le

#check TopComb.schauder_fixedPoint

/--
info: 'TopComb.schauder_fixedPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.schauder_fixedPoint

#check TopComb.exists_fixedPoint_of_isCompact_of_convex

/--
info: 'TopComb.exists_fixedPoint_of_isCompact_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fixedPoint_of_isCompact_of_convex

#check TopComb.SpernerInvariance.exists_fixedPoint_simplex

/--
info: 'TopComb.SpernerInvariance.exists_fixedPoint_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerInvariance.exists_fixedPoint_simplex
