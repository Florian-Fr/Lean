import TopComb.Cohomology.SimplicialRelativeCapExcision
import TopComb.Cohomology.CapBoundarySupports

/-! # Axiom audit of the simplicial relative cap product and the split cap boundary -/

#check TopComb.simplicialRelativeAlexanderWhitneyDiagonal_naturality
#check TopComb.simplicialRelativeCap_homologyπ
#check TopComb.chainComplexπ_simplicialRelativeCapChain
#check TopComb.simplicialRelativeCap_naturality
#check TopComb.simplicialRelativeCap_toSSetPair
#check TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion
#check TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso
#check TopComb.simplicialCapChain_naturality
#check TopComb.simplicialCapChain_vanishes_on
#check TopComb.simplicialCapChain_boundary_of_vanishing
#check TopComb.simplicialCapChain_boundary_split
#check TopComb.simplicialCapChain_boundary_split_in_subobject

/-- info: 'TopComb.simplicialRelativeAlexanderWhitneyDiagonal_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeAlexanderWhitneyDiagonal_naturality

/-- info: 'TopComb.simplicialRelativeCap_homologyπ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_homologyπ

/-- info: 'TopComb.chainComplexπ_simplicialRelativeCapChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chainComplexπ_simplicialRelativeCapChain

/-- info: 'TopComb.simplicialRelativeCap_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_naturality

/-- info: 'TopComb.simplicialRelativeCap_toSSetPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_toSSetPair

/-- info: 'TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion

/-- info: 'TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialRelativeCap_smallSingularSubcomplexPairToUnion_iso

/-- info: 'TopComb.simplicialCapChain_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_naturality

/-- info: 'TopComb.simplicialCapChain_vanishes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_vanishes_on

/-- info: 'TopComb.simplicialCapChain_boundary_of_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_boundary_of_vanishing

/-- info: 'TopComb.simplicialCapChain_boundary_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_boundary_split

/-- info: 'TopComb.simplicialCapChain_boundary_split_in_subobject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialCapChain_boundary_split_in_subobject
