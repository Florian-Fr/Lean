module

import TopComb.Combinatorics.MatchingWidthPartial

/-! # Axiom audit for Meshulam's connectivity and hypergraph matching theorems -/

#check TopComb.MatchingWidth.isConnBelow_cliqueCx_of_clique
/--
info: 'TopComb.MatchingWidth.isConnBelow_cliqueCx_of_clique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.isConnBelow_cliqueCx_of_clique

#check TopComb.MatchingWidth.isConnBelow_matching
/--
info: 'TopComb.MatchingWidth.isConnBelow_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.isConnBelow_matching

#check TopComb.MatchingWidth.exists_disjoint_representatives
/--
info: 'TopComb.MatchingWidth.exists_disjoint_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.exists_disjoint_representatives

#check TopComb.MatchingWidth.of_matching_card
/--
info: 'TopComb.MatchingWidth.of_matching_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.of_matching_card

#check TopComb.MatchingWidth.of_large_matching
/--
info: 'TopComb.MatchingWidth.of_large_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.of_large_matching

#check TopComb.MatchingWidth.Padding.pad_width
/--
info: 'TopComb.MatchingWidth.Padding.pad_width' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.Padding.pad_width

#check TopComb.MatchingWidth.exists_partial_representatives
/--
info: 'TopComb.MatchingWidth.exists_partial_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatchingWidth.exists_partial_representatives
