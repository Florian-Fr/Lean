import TopComb.Volovikov.JoinRepresentation

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.exists_zero_of_connected
#check TopComb.hasBorsukUlamProperty_of_free
#check TopComb.hasBorsukUlamProperty_of_elementaryAbelian
#check TopComb.finrank_le_of_sphereMap
#check TopComb.exists_zero_of_affine_groupDeletedJoin

/-- info: 'TopComb.exists_zero_of_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_zero_of_connected

/-- info: 'TopComb.hasBorsukUlamProperty_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasBorsukUlamProperty_of_free

/-- info: 'TopComb.hasBorsukUlamProperty_of_elementaryAbelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.hasBorsukUlamProperty_of_elementaryAbelian

/-- info: 'TopComb.finrank_le_of_sphereMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finrank_le_of_sphereMap

/-- info: 'TopComb.exists_zero_of_affine_groupDeletedJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_zero_of_affine_groupDeletedJoin
