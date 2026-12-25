import TopComb.Necklace.ManySplittings

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.Necklace.exists_fair_inL
#check TopComb.Necklace.le_card_isFairLabel
#check TopComb.Necklace.exists_perm_of_pattern_eq
#check TopComb.Necklace.many_necklace_patterns
#check TopComb.Necklace.many_necklace_splittings

/-- info: 'TopComb.Necklace.exists_fair_inL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Necklace.exists_fair_inL

/-- info: 'TopComb.Necklace.le_card_isFairLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Necklace.le_card_isFairLabel

/-- info: 'TopComb.Necklace.exists_perm_of_pattern_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Necklace.exists_perm_of_pattern_eq

/-- info: 'TopComb.Necklace.many_necklace_patterns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Necklace.many_necklace_patterns

/-- info: 'TopComb.Necklace.many_necklace_splittings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Necklace.many_necklace_splittings
