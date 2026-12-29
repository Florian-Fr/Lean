module

import TopComb.Leray.HypergraphComplexes

/-! # Audit of the collapsibility of complexes of hypergraphs

The statements and the axioms of the main results of `TopComb.Leray.ExclusionSequences` and
`TopComb.Leray.HypergraphComplexes` (arXiv:1810.11802).
-/

namespace TopComb.Leray

#check @TopComb.Leray.isCollapsible_coverComplex
/--
info: 'TopComb.Leray.isCollapsible_coverComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_coverComplex

#check @TopComb.Leray.isCollapsible_coverComplex_iff
/--
info: 'TopComb.Leray.isCollapsible_coverComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_coverComplex_iff

#check @TopComb.Leray.isCollapsible_intersectingComplex
/--
info: 'TopComb.Leray.isCollapsible_intersectingComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_intersectingComplex

#check @TopComb.Leray.isCollapsible_intersectingComplex_iff
/--
info: 'TopComb.Leray.isCollapsible_intersectingComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_intersectingComplex_iff

#check @TopComb.Leray.isCollapsible_of_isExclusionSequence_le
/--
info: 'TopComb.Leray.isCollapsible_of_isExclusionSequence_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_of_isExclusionSequence_le

#check @TopComb.Leray.isCollapsible_of_exclusionSequence_length_le
/--
info: 'TopComb.Leray.isCollapsible_of_exclusionSequence_length_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_of_exclusionSequence_length_le

#check @TopComb.Leray.of_mem_exclusionSequenceFrom
/--
info: 'TopComb.Leray.of_mem_exclusionSequenceFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.of_mem_exclusionSequenceFrom

#check @TopComb.Leray.pairwise_exclusionSequenceFrom
/--
info: 'TopComb.Leray.pairwise_exclusionSequenceFrom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.pairwise_exclusionSequenceFrom

#check @TopComb.Leray.card_le_choose_of_skew
/--
info: 'TopComb.Leray.card_le_choose_of_skew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.card_le_choose_of_skew

#check @TopComb.Leray.card_le_choose_of_skew_of_card_le
/--
info: 'TopComb.Leray.card_le_choose_of_skew_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.card_le_choose_of_skew_of_card_le

#check @TopComb.Leray.isCollapsible_indepSets
/--
info: 'TopComb.Leray.isCollapsible_indepSets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_indepSets

#check @TopComb.Leray.isCollapsible_indepSets_half
/--
info: 'TopComb.Leray.isCollapsible_indepSets_half' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_indepSets_half

#check @TopComb.Leray.card_le_two_pow_of_skew
/--
info: 'TopComb.Leray.card_le_two_pow_of_skew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.card_le_two_pow_of_skew

#check @TopComb.Leray.isCollapsible_intersectingComplex_of_partite
/--
info: 'TopComb.Leray.isCollapsible_intersectingComplex_of_partite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_intersectingComplex_of_partite

#check @TopComb.Leray.isCollapsible_intersectingComplex_partite_iff
/--
info: 'TopComb.Leray.isCollapsible_intersectingComplex_partite_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.isCollapsible_intersectingComplex_partite_iff

#check @TopComb.Leray.IsCollapsible.of_vertexDeletion_of_link
/--
info: 'TopComb.Leray.IsCollapsible.of_vertexDeletion_of_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Leray.IsCollapsible.of_vertexDeletion_of_link

end TopComb.Leray
