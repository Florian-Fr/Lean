import TopComb.Cohomology.SingularComplementRepresentative

/-! # Axiom audit of relative connecting cocycle representatives -/

#check TopComb.chainComplexπ_cochainCycle_pullback

#check TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality

#check TopComb.exists_singular_cocycle_decomposition_of_inter

#check TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative

#check TopComb.chainComplexπ_cochainCycle_pullback
/-- info: 'TopComb.chainComplexπ_cochainCycle_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexπ_cochainCycle_pullback

#check TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality
/-- info: 'TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_smallSingularPairToComplement_preimage_naturality

#check TopComb.exists_singular_cocycle_decomposition_of_inter
/-- info: 'TopComb.exists_singular_cocycle_decomposition_of_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singular_cocycle_decomposition_of_inter

#check TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative
/-- info: 'TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singularCohomologyComplMayerVietorisδ_small_representative
