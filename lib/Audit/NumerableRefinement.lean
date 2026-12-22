module

import TopComb.TransformationGroups.NumerableRefinement

/-! # Axiom audit of Dold's subdivision lemma (tom Dieck I(8.14))

The uniform subdivision, local finiteness of the partition and the general, invariant
and countably indexed forms of the refinement. -/

#check TopComb.DoldRefinement.iUnion_segment
/--
info: 'TopComb.DoldRefinement.iUnion_segment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoldRefinement.iUnion_segment

#check TopComb.DoldRefinement.exists_weight_pos
/--
info: 'TopComb.DoldRefinement.exists_weight_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoldRefinement.exists_weight_pos

#check TopComb.DoldRefinement.locallyFinite_cut
/--
info: 'TopComb.DoldRefinement.locallyFinite_cut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoldRefinement.locallyFinite_cut

#check TopComb.DoldRefinement.tube_subset
/--
info: 'TopComb.DoldRefinement.tube_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoldRefinement.tube_subset

#check TopComb.exists_numerable_tube_refinement
/--
info: 'TopComb.exists_numerable_tube_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_numerable_tube_refinement

#check TopComb.exists_invariant_numerable_tube_refinement
/--
info: 'TopComb.exists_invariant_numerable_tube_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_numerable_tube_refinement

#check TopComb.exists_countable_tube_refinement
/--
info: 'TopComb.exists_countable_tube_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_countable_tube_refinement
