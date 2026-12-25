module

import TopComb.Combinatorics.IndependentTransversal
import TopComb.Combinatorics.IndependentMatchingWidth
import TopComb.Combinatorics.HaxellMatching

/-! # Axiom audit: matchings in hypergraphs, independent transversals and list colorings -/

#check TopComb.exists_rainbow_clique
/--
info: 'TopComb.exists_rainbow_clique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_clique

#check TopComb.isConnBelow_cliqueCx_of_cost
/--
info: 'TopComb.isConnBelow_cliqueCx_of_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_of_cost

#check TopComb.isConnBelow_cliqueCx_of_not_totallyDominated
/--
info: 'TopComb.isConnBelow_cliqueCx_of_not_totallyDominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_of_not_totallyDominated

#check TopComb.exists_independentTransversal_of_not_dominated
/--
info: 'TopComb.exists_independentTransversal_of_not_dominated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_independentTransversal_of_not_dominated

#check TopComb.exists_independentTransversal_of_degree_le
/--
info: 'TopComb.exists_independentTransversal_of_degree_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_independentTransversal_of_degree_le

#check TopComb.exists_listColoring_of_colorDegree_le
/--
info: 'TopComb.exists_listColoring_of_colorDegree_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_listColoring_of_colorDegree_le

#check TopComb.MatchingWidth.isConnBelow_cliqueCx_of_clique_of_isClique
/--
info: 'TopComb.MatchingWidth.isConnBelow_cliqueCx_of_clique_of_isClique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.isConnBelow_cliqueCx_of_clique_of_isClique

#check TopComb.MatchingWidth.isConnBelow_matching_of_independent
/--
info: 'TopComb.MatchingWidth.isConnBelow_matching_of_independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.isConnBelow_matching_of_independent

#check TopComb.MatchingWidth.exists_disjoint_representatives_of_independent
/--
info: 'TopComb.MatchingWidth.exists_disjoint_representatives_of_independent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.exists_disjoint_representatives_of_independent

#check TopComb.MatchingWidth.exists_disjoint_representatives_of_matching_card
/--
info: 'TopComb.MatchingWidth.exists_disjoint_representatives_of_matching_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.exists_disjoint_representatives_of_matching_card

#check TopComb.exists_disjoint_representatives_of_transversal_bound
/--
info: 'TopComb.exists_disjoint_representatives_of_transversal_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_representatives_of_transversal_bound

#check TopComb.exists_matching_of_transversal_bound
/--
info: 'TopComb.exists_matching_of_transversal_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_matching_of_transversal_bound

#check TopComb.not_exists_matching_of_transversal_bound_nonstrict
/--
info: 'TopComb.not_exists_matching_of_transversal_bound_nonstrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_matching_of_transversal_bound_nonstrict
