module

import TopComb.Combinatorics.RainbowMatching

/-! # Axiom audit: rainbow matchings and transversals in row-Latin rectangles -/

#check TopComb.exists_rainbowMatching_of_sum
/--
info: 'TopComb.exists_rainbowMatching_of_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbowMatching_of_sum

#check TopComb.exists_rainbowMatching_of_monotone
/--
info: 'TopComb.exists_rainbowMatching_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbowMatching_of_monotone

#check TopComb.exists_rainbowMatching_of_card
/--
info: 'TopComb.exists_rainbowMatching_of_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbowMatching_of_card

#check TopComb.exists_transversal_of_rowLatin
/--
info: 'TopComb.exists_transversal_of_rowLatin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_transversal_of_rowLatin

#check TopComb.exists_rowLatin_without_transversal
/--
info: 'TopComb.exists_rowLatin_without_transversal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rowLatin_without_transversal

#check TopComb.IsRainbowMatching.isBipartiteMatching_image
/--
info: 'TopComb.IsRainbowMatching.isBipartiteMatching_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRainbowMatching.isBipartiteMatching_image
