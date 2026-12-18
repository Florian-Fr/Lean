import TopComb.Cohomology.CapCoverComparison
import TopComb.Cohomology.DualitySmallOverlap

/-! # Axiom audit of relative cap representatives on an open cover -/

#check TopComb.simplicialCapChain_split_sum_of_vanishing
#check TopComb.exists_relativeHomology_split_of_two_open_members
#check TopComb.homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift
#check TopComb.singular_mayerVietorisδ_relativeCap_of_split

/-- info: 'TopComb.simplicialCapChain_split_sum_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_split_sum_of_vanishing

/-- info: 'TopComb.exists_relativeHomology_split_of_two_open_members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_relativeHomology_split_of_two_open_members

/-- info: 'TopComb.homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyMap_smallSingularPairToComplement_homologyπ_of_same_lift

/-- info: 'TopComb.singular_mayerVietorisδ_relativeCap_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singular_mayerVietorisδ_relativeCap_of_split
