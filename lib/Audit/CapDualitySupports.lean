import TopComb.Cohomology.CapDualitySupports

/-! # Axiom audit of compact-support duality on small simplicial pairs -/

#check TopComb.isIso_smallSingularPairToComplement_homologyMap
#check TopComb.dualityMap_eq_simplicialRelativeCap_of_fundamental_representative

/-- info: 'TopComb.isIso_smallSingularPairToComplement_homologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_smallSingularPairToComplement_homologyMap

/-- info: 'TopComb.dualityMap_eq_simplicialRelativeCap_of_fundamental_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualityMap_eq_simplicialRelativeCap_of_fundamental_representative
