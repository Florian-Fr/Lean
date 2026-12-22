module

import TopComb.GCW.BorelCofibration

/-! Axiom audit for equivariant homotopy extension and the base cofibration. -/

#check @TopComb.RelGCWComplex.exists_equivariant_homotopy_extension
/--
info: 'TopComb.RelGCWComplex.exists_equivariant_homotopy_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_equivariant_homotopy_extension

#check @TopComb.RelGCWComplex.isGCofibration
/--
info: 'TopComb.RelGCWComplex.isGCofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isGCofibration
