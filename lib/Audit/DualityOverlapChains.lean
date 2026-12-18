import TopComb.Cohomology.CapMayerVietorisChains
import TopComb.Cohomology.DualityOverlapChains
import TopComb.Cohomology.SmallPairExcision

/-! # Axiom audit of overlap chains and the signed cap boundary -/

#check TopComb.isSplitMono_singularChainComplexMap_excisionMap_f
#check TopComb.exists_overlap_relative_cycle_of_split
#check TopComb.exists_overlap_fundamental_cycle_of_split
#check TopComb.simplicial_mayerVietorisδ_homologyπ_of_cap_split
#check TopComb.isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f
#check TopComb.smallSingularPairToComplement_preimage_naturality

/-- info: 'TopComb.isSplitMono_singularChainComplexMap_excisionMap_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSplitMono_singularChainComplexMap_excisionMap_f

/-- info: 'TopComb.exists_overlap_relative_cycle_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_overlap_relative_cycle_of_split

/-- info: 'TopComb.exists_overlap_fundamental_cycle_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_overlap_fundamental_cycle_of_split

/-- info: 'TopComb.simplicial_mayerVietorisδ_homologyπ_of_cap_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicial_mayerVietorisδ_homologyπ_of_cap_split

/-- info: 'TopComb.isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSplitMono_chainComplexMap_smallSingularPairPreimageMap_f

/-- info: 'TopComb.smallSingularPairToComplement_preimage_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smallSingularPairToComplement_preimage_naturality
