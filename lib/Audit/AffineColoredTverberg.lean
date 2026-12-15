module

import TopComb.GroupTheory.PrimeCyclicFree
import TopComb.Tverberg.AffineColored

/-! # Axiom audit of the library: prime cyclic actions and the affine colored Tverberg theorem

Prints the principal statements of `TopComb/GroupTheory/PrimeCyclicFree.lean` and
`TopComb/Tverberg/AffineColored.lean` (Observation 6.1.3, Theorems 5.1.3, 6.4.1 and 6.8.1 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*) and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/AffineColoredTverberg.lean`. -/

#check TopComb.isFreeAction_iff_of_prime_card
/-- info: 'TopComb.isFreeAction_iff_of_prime_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeAction_iff_of_prime_card

#check TopComb.isFreeAction_zmod_iff
/-- info: 'TopComb.isFreeAction_zmod_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeAction_zmod_iff

#check TopComb.exists_injective_extend_of_card_le
/-- info: 'TopComb.exists_injective_extend_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_injective_extend_of_card_le

#check TopComb.exists_rainbow_completion
/-- info: 'TopComb.exists_rainbow_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_completion

#check TopComb.exists_tverberg_partition_finset
/-- info: 'TopComb.exists_tverberg_partition_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tverberg_partition_finset

#check TopComb.colored_tverberg_affine
/-- info: 'TopComb.colored_tverberg_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colored_tverberg_affine
