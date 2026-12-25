import TopComb.Tverberg.JWiseVanKampenFlores

/-! Check the public statements and reject any axiom beyond Lean's three standard axioms. -/

#check TopComb.exists_jWise_of_topPrescribableAt
#check TopComb.sarkaria_theorem
#check TopComb.sarkaria_jWise
#check TopComb.sarkaria_van_kampen_flores
#check TopComb.topological_tverberg_jWise

/-- info: 'TopComb.exists_jWise_of_topPrescribableAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_jWise_of_topPrescribableAt

/-- info: 'TopComb.sarkaria_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sarkaria_theorem

/-- info: 'TopComb.sarkaria_jWise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sarkaria_jWise

/-- info: 'TopComb.sarkaria_van_kampen_flores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sarkaria_van_kampen_flores

/-- info: 'TopComb.topological_tverberg_jWise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.topological_tverberg_jWise
