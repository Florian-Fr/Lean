module

import TopComb.Cohomology.BorelCofibration

/-! Borel tautness of equivariant cofibrations, tom Dieck III(3.8). -/

#check @TopComb.exists_open_homotopy_retraction
/--
info: 'TopComb.exists_open_homotopy_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_homotopy_retraction

#check @TopComb.exists_open_retraction
/--
info: 'TopComb.exists_open_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_open_retraction

#check @TopComb.isBorelTaut_of_cofibration
/--
info: 'TopComb.isBorelTaut_of_cofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBorelTaut_of_cofibration
