module

import TopComb.Smith.Floyd

/-!
# Axiom audit for Floyd's theorems

Section III.4 of Bredon's *Introduction to Compact Transformation Groups* (`Smith/Floyd.lean`):
the rank inequality III.4.1 with ranks in `ℕ∞`, the Euler characteristic formula III.4.3, and its
face-count proof for finite complexes. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.Smith.rank_smithHomology_add_sum_le

/--
info: 'TopComb.Smith.rank_smithHomology_add_sum_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_smithHomology_add_sum_le

#check @TopComb.Smith.floyd_rank_inequality

/--
info: 'TopComb.Smith.floyd_rank_inequality' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_rank_inequality

#check @TopComb.Smith.rank_quotientSupHomology_le

/--
info: 'TopComb.Smith.rank_quotientSupHomology_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.rank_quotientSupHomology_le

#check @TopComb.Smith.floyd_euler

/--
info: 'TopComb.Smith.floyd_euler' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_euler

#check @TopComb.Smith.floyd_euler_modEq

/--
info: 'TopComb.Smith.floyd_euler_modEq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_euler_modEq

#check @TopComb.Smith.card_add_mul_card_fixedPoints

/--
info: 'TopComb.Smith.card_add_mul_card_fixedPoints' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.card_add_mul_card_fixedPoints

#check @TopComb.Smith.card_relCell_add_mul

/--
info: 'TopComb.Smith.card_relCell_add_mul' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.card_relCell_add_mul

#check @TopComb.Smith.homologyEulerChar_relChainComplex_eq

/--
info: 'TopComb.Smith.homologyEulerChar_relChainComplex_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_relChainComplex_eq

#check @TopComb.Smith.floyd_euler_of_finite

/--
info: 'TopComb.Smith.floyd_euler_of_finite' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.floyd_euler_of_finite

#check @TopComb.Smith.finiteDimensional_of_sum_rankENat_lt_top

/--
info: 'TopComb.Smith.finiteDimensional_of_sum_rankENat_lt_top' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.finiteDimensional_of_sum_rankENat_lt_top

#check @TopComb.Smith.homologyEulerChar_eq_mul_add

/--
info: 'TopComb.Smith.homologyEulerChar_eq_mul_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.homologyEulerChar_eq_mul_add
