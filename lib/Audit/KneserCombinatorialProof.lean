module

import TopComb.Kneser.CombinatorialProof
import TopComb.Kneser.TuckerLabelling

/-! # Axiom audit: Kneser's conjecture from Tucker's lemma and from signed sequences -/

#check @TopComb.SignedSequence.removable_cases
/--
info: 'TopComb.SignedSequence.removable_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedSequence.removable_cases

#check @TopComb.SignedSequence.exists_unique_neighbor
/--
info: 'TopComb.SignedSequence.exists_unique_neighbor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedSequence.exists_unique_neighbor

#check @TopComb.SignedSequence.exists_two_neighbors
/--
info: 'TopComb.SignedSequence.exists_two_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedSequence.exists_two_neighbors

#check @TopComb.SignedSequence.exists_opposite_labels
/--
info: 'TopComb.SignedSequence.exists_opposite_labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedSequence.exists_opposite_labels

#check @TopComb.pairLabel_swap
/--
info: 'TopComb.pairLabel_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairLabel_swap

#check @TopComb.exists_disjoint_eq_of_pairLabel_eq_neg
/--
info: 'TopComb.exists_disjoint_eq_of_pairLabel_eq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_eq_of_pairLabel_eq_neg

#check @TopComb.exists_disjoint_eq_of_signedSequence
/--
info: 'TopComb.exists_disjoint_eq_of_signedSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_eq_of_signedSequence

#check @TopComb.not_colorable_kneserGraph_of_signedSequence
/--
info: 'TopComb.not_colorable_kneserGraph_of_signedSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_colorable_kneserGraph_of_signedSequence

#check @TopComb.le_chromaticNumber_kneserGraph_of_signedSequence
/--
info: 'TopComb.le_chromaticNumber_kneserGraph_of_signedSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_chromaticNumber_kneserGraph_of_signedSequence

#check @TopComb.exists_faceLE_eq_neg
/--
info: 'TopComb.exists_faceLE_eq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_faceLE_eq_neg

#check @TopComb.exists_disjoint_eq_of_tucker
/--
info: 'TopComb.exists_disjoint_eq_of_tucker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_eq_of_tucker

#check @TopComb.not_colorable_kneserGraph_of_tucker
/--
info: 'TopComb.not_colorable_kneserGraph_of_tucker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_colorable_kneserGraph_of_tucker
