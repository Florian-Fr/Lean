import TopComb.ColoredTverberg.EqualCoefficients
import TopComb.ColoredTverberg.BalancedRadon

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.exists_universal_center
#check TopComb.exists_tolerant_transversal
#check TopComb.MeetEqually.exists_mem_convexHull
#check TopComb.exists_shift_meetEqually
#check TopComb.exists_equal_coefficients
#check TopComb.exists_not_meetEqually
#check TopComb.le_ncard_equal_coefficients
#check TopComb.exists_equal_coefficients_tolerant
#check TopComb.colored_radon_tolerant
#check TopComb.exists_color_balanced_radon
#check TopComb.exists_equal_card_radon

/-- info: 'TopComb.exists_universal_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_universal_center

/-- info: 'TopComb.exists_tolerant_transversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_tolerant_transversal

/-- info: 'TopComb.MeetEqually.exists_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.MeetEqually.exists_mem_convexHull

/-- info: 'TopComb.exists_shift_meetEqually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_shift_meetEqually

/-- info: 'TopComb.exists_equal_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_equal_coefficients

/-- info: 'TopComb.exists_not_meetEqually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_not_meetEqually

/-- info: 'TopComb.le_ncard_equal_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.le_ncard_equal_coefficients

/-- info: 'TopComb.exists_equal_coefficients_tolerant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_equal_coefficients_tolerant

/-- info: 'TopComb.colored_radon_tolerant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.colored_radon_tolerant

/-- info: 'TopComb.exists_color_balanced_radon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_color_balanced_radon

/-- info: 'TopComb.exists_equal_card_radon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_equal_card_radon
