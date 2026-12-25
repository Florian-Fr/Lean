module

import TopComb.NumberTheory.PrimePowSix

/-! The smallest integer `≥ 2` that is not a prime power, and a `#print axioms` guard for each
statement.

Each statement is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. -/

#check TopComb.six_le_of_not_isPrimePow
/--
info: 'TopComb.six_le_of_not_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.six_le_of_not_isPrimePow

#check TopComb.not_isPrimePow_six
/--
info: 'TopComb.not_isPrimePow_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPrimePow_six
