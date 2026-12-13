module

import TopComb.Combinatorics.Pseudomanifold.Sphere
import TopComb.Combinatorics.Pseudomanifold.Subdivision
import TopComb.Polytope.BoundarySphere
import TopComb.Polytope.RainbowFacets

/-! # Axiom audit of the library: boundary complexes of simplicial polytopes as spheres

Prints the principal statements of `TopComb/Combinatorics/Pseudomanifold/Sphere.lean`
(combinatorial spheres are closed pseudomanifolds with connected links),
`TopComb/Combinatorics/Pseudomanifold/Subdivision.lean` (face-carried subdivisions; a
combinatorial sphere subdivides the boundary of a simplex, arXiv:1701.04955, Theorem 4.2),
`TopComb/Polytope/BoundarySphere.lean` (the boundary complex of a simplicial polytope is a
combinatorial sphere) and `TopComb/Polytope/RainbowFacets.lean` (rainbow facets of Sperner colored
triangulations of simplicial polytopes, ibid., Theorem 4.4), and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/PolytopeSphere.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

#check TopComb.Pseudomanifold.isConnectedComplex_of_isPseudomanifold
/-- info: 'TopComb.Pseudomanifold.isConnectedComplex_of_isPseudomanifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.isConnectedComplex_of_isPseudomanifold

#check TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex
/-- info: 'TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCombinatorialSphere.isConnectedComplex

#check TopComb.Pseudomanifold.IsCombinatorialSphere.isClosedPseudomanifold
/-- info: 'TopComb.Pseudomanifold.IsCombinatorialSphere.isClosedPseudomanifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCombinatorialSphere.isClosedPseudomanifold

#check TopComb.Pseudomanifold.IsStacked.exists_isStackingVertex
/-- info: 'TopComb.Pseudomanifold.IsStacked.exists_isStackingVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsStacked.exists_isStackingVertex

#check TopComb.Pseudomanifold.IsFaceCarriedSubdivision.isCarriedSubdivision
/-- info: 'TopComb.Pseudomanifold.IsFaceCarriedSubdivision.isCarriedSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsFaceCarriedSubdivision.isCarriedSubdivision

#check TopComb.Pseudomanifold.IsFaceCarriedSubdivision.faceCarriedSub_singleton_eq
/-- info: 'TopComb.Pseudomanifold.IsFaceCarriedSubdivision.faceCarriedSub_singleton_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsFaceCarriedSubdivision.faceCarriedSub_singleton_eq

#check TopComb.Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion
/-- info: 'TopComb.Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCombinatorialSphere.isCombinatorialBall_deletion

#check TopComb.Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion
/-- info: 'TopComb.Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCombinatorialSphere.pseudomanifoldBoundary_deletion

#check TopComb.Pseudomanifold.isFaceCarriedSubdivision_coneCarrier
/-- info: 'TopComb.Pseudomanifold.isFaceCarriedSubdivision_coneCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.isFaceCarriedSubdivision_coneCarrier

#check TopComb.Pseudomanifold.exists_isFaceCarriedSubdivision_simplexBoundary
/-- info: 'TopComb.Pseudomanifold.exists_isFaceCarriedSubdivision_simplexBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_isFaceCarriedSubdivision_simplexBoundary

#check TopComb.Polytope.map_barycentricSubdivision_boundaryComplex
/-- info: 'TopComb.Polytope.map_barycentricSubdivision_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.map_barycentricSubdivision_boundaryComplex

#check TopComb.Polytope.isCombinatorialSphere_boundaryComplex
/-- info: 'TopComb.Polytope.isCombinatorialSphere_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isCombinatorialSphere_boundaryComplex

#check TopComb.Polytope.isClosedPseudomanifold_boundaryComplex
/-- info: 'TopComb.Polytope.isClosedPseudomanifold_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isClosedPseudomanifold_boundaryComplex

#check TopComb.Polytope.exists_isFaceCarriedSubdivision_boundaryComplex
/-- info: 'TopComb.Polytope.exists_isFaceCarriedSubdivision_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_isFaceCarriedSubdivision_boundaryComplex

#check TopComb.Polytope.numFacets_le_rainbowColorSets
/-- info: 'TopComb.Polytope.numFacets_le_rainbowColorSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.numFacets_le_rainbowColorSets

#check TopComb.Polytope.numFacets_succ_le_rainbowColorSets
/-- info: 'TopComb.Polytope.numFacets_succ_le_rainbowColorSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.numFacets_succ_le_rainbowColorSets

#check TopComb.Polytope.numFacets_le_mul_rainbowColorSets
/-- info: 'TopComb.Polytope.numFacets_le_mul_rainbowColorSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.numFacets_le_mul_rainbowColorSets
