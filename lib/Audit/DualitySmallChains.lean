import TopComb.Cohomology.DualitySmallChains

/-! # Axiom audit of relative cycle representatives for finite covers -/

#check TopComb.exists_relativeHomology_decomposition_of_finite_open_cover

/-- info: 'TopComb.exists_relativeHomology_decomposition_of_finite_open_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relativeHomology_decomposition_of_finite_open_cover
