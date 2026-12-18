import TopComb.Cohomology.DualityCochainSupports

/-! # Axiom audit of cochain decompositions for two support conditions -/

#check TopComb.exists_cochain_decomposition_of_inf
#check TopComb.exists_cocycle_decomposition_of_inf

/-- info: 'TopComb.exists_cochain_decomposition_of_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cochain_decomposition_of_inf

/-- info: 'TopComb.exists_cocycle_decomposition_of_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cocycle_decomposition_of_inf
