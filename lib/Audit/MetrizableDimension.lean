module

import TopComb.Dimension.MetrizableFrontier

/-! Axiom checks for the decomposition theorem and small frontiers in metrizable spaces. -/

#check @TopComb.hasCoveringDimLE_zero_of_locallyConstant
/--
info: 'TopComb.hasCoveringDimLE_zero_of_locallyConstant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_zero_of_locallyConstant

#check @TopComb.nonempty_refiningSequence
/--
info: 'TopComb.nonempty_refiningSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_refiningSequence

#check @TopComb.hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero
/--
info: 'TopComb.hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLT_iff_exists_cover_hasCoveringDimLE_zero

#check @TopComb.exists_hasCoveringDimLE_zero_compl_lt
/--
info: 'TopComb.exists_hasCoveringDimLE_zero_compl_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_hasCoveringDimLE_zero_compl_lt

#check @TopComb.exists_open_stratified_frontier_of_metrizable
/--
info: 'TopComb.exists_open_stratified_frontier_of_metrizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_stratified_frontier_of_metrizable

#check @TopComb.exists_open_frontier_hasCoveringDimLT
/--
info: 'TopComb.exists_open_frontier_hasCoveringDimLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_frontier_hasCoveringDimLT

#check @TopComb.largeInductiveDimension_eq_coveringDim_of_metrizable
/--
info: 'TopComb.largeInductiveDimension_eq_coveringDim_of_metrizable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.largeInductiveDimension_eq_coveringDim_of_metrizable
