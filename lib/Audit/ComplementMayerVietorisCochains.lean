import TopComb.Cohomology.ComplementMayerVietorisCochains

/-! # Axiom audit of the complementary-support cochain boundary -/

#check TopComb.simplicialComplementMayerVietorisδ
#check TopComb.simplicialComplementMayerVietorisδ_homologyπ_of_split

/-- info: 'TopComb.simplicialComplementMayerVietorisδ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialComplementMayerVietorisδ

/-- info: 'TopComb.simplicialComplementMayerVietorisδ_homologyπ_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialComplementMayerVietorisδ_homologyπ_of_split
