module

import TopComb.Kneser.GeneralPositionCover

/-! # Axiom audit: Kneser's conjecture from points in general position -/

#check @TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover_lebesgue
/--
info: 'TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover_lebesgue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_antipodal_mem_of_open_cover_lebesgue

#check @TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed
/--
info: 'TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorsukUlam.exists_antipodal_mem_of_open_or_closed

#check @TopComb.exists_generalPosition_sphere
/--
info: 'TopComb.exists_generalPosition_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_generalPosition_sphere

#check @TopComb.exists_disjoint_eq_of_generalPosition
/--
info: 'TopComb.exists_disjoint_eq_of_generalPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_disjoint_eq_of_generalPosition

#check @TopComb.chromaticNumber_kneserGraph_of_generalPosition
/--
info: 'TopComb.chromaticNumber_kneserGraph_of_generalPosition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_kneserGraph_of_generalPosition
