module

import TopComb.Polytope.BoundaryComplex
import TopComb.Polytope.BoundaryBridge

/-! # Axiom audit of the library: triangulations and boundary complexes of polytopes

Prints the principal statements of `TopComb/Polytope/Triangulation.lean` (geometric
triangulations of convex sets are weak pseudomanifolds) and `TopComb/Polytope/BoundaryComplex.lean`
(the boundary of a triangulation of a simplicial polytope is a carried subdivision of its boundary
complex), and checks
that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/PolytopeBoundary.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

#check TopComb.Polytope.Triangulation.isPure
/-- info: 'TopComb.Polytope.Triangulation.isPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.Triangulation.isPure

#check TopComb.Polytope.Triangulation.isWeakPseudomanifold
/-- info: 'TopComb.Polytope.Triangulation.isWeakPseudomanifold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.Triangulation.isWeakPseudomanifold

#check TopComb.Polytope.Triangulation.isBoundaryRidge_iff
/-- info: 'TopComb.Polytope.Triangulation.isBoundaryRidge_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.Triangulation.isBoundaryRidge_iff

#check TopComb.Polytope.Triangulation.space_restrict
/-- info: 'TopComb.Polytope.Triangulation.space_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.Triangulation.space_restrict

#check TopComb.Polytope.isCarriedSubdivision_boundaryComplex
/-- info: 'TopComb.Polytope.isCarriedSubdivision_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isCarriedSubdivision_boundaryComplex

#check TopComb.Polytope.isSpernerColoringWrt_of_faces
/-- info: 'TopComb.Polytope.isSpernerColoringWrt_of_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isSpernerColoringWrt_of_faces

#check TopComb.Polytope.isWeakPseudomanifold_of_space
/-- info: 'TopComb.Polytope.isWeakPseudomanifold_of_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isWeakPseudomanifold_of_space

#check TopComb.Polytope.numFacets_boundaryComplex
/-- info: 'TopComb.Polytope.numFacets_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.numFacets_boundaryComplex

-- The two boundary complexes (Polytope/BoundaryBridge.lean).
#check TopComb.Polytope.image_mem_boundaryComplex_iff
/-- info: 'TopComb.Polytope.image_mem_boundaryComplex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.image_mem_boundaryComplex_iff

#check TopComb.Polytope.exists_image_eq_of_mem_boundaryComplex
/-- info: 'TopComb.Polytope.exists_image_eq_of_mem_boundaryComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_image_eq_of_mem_boundaryComplex

#check TopComb.Polytope.bijOn_image_boundaryCx
/-- info: 'TopComb.Polytope.bijOn_image_boundaryCx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.bijOn_image_boundaryCx
