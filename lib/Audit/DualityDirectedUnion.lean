import TopComb.Cohomology.DualityDirectedUnion

/-! # Axiom audit of directed-open-union duality -/

#check TopComb.bijective_dualityMap_of_directed_open_cover

/-- info: 'TopComb.bijective_dualityMap_of_directed_open_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_dualityMap_of_directed_open_cover
