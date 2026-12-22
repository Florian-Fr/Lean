module

import TopComb.Algebra.CategoryModules.EIPermutationCount

/-! Axiom audit for weighted counting of equivariant permutation matrices. -/

#check @TopComb.PermutationLift.trace_fibre_card
/--
info: 'TopComb.PermutationLift.trace_fibre_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.trace_fibre_card

#check @TopComb.PermutationLift.orbitBlock
/--
info: 'TopComb.PermutationLift.orbitBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.orbitBlock

#check @TopComb.PermutationLift.sum_orbitBlock
/--
info: 'TopComb.PermutationLift.sum_orbitBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.sum_orbitBlock

#check @TopComb.PermutationLift.trace_translate
/--
info: 'TopComb.PermutationLift.trace_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.trace_translate

#check @TopComb.PermutationLift.orbitBlock_count
/--
info: 'TopComb.PermutationLift.orbitBlock_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.orbitBlock_count

#check @TopComb.PermutationLift.weighted_trace
/--
info: 'TopComb.PermutationLift.weighted_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PermutationLift.weighted_trace
