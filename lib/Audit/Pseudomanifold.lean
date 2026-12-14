module

import TopComb.Combinatorics.Pseudomanifold.Basic
import TopComb.Combinatorics.Pseudomanifold.Carried
import TopComb.Combinatorics.Pseudomanifold.Stacking
import TopComb.Combinatorics.Pseudomanifold.Rainbow
import TopComb.Combinatorics.Pseudomanifold.Barycentric
import TopComb.Combinatorics.Pseudomanifold.KKM
import TopComb.Combinatorics.Pseudomanifold.PathFollowing

/-! # Axiom audit of the library: pseudomanifolds, carried subdivisions and rainbow facets

Prints the principal statements of `TopComb/Combinatorics/Pseudomanifold/` (`Basic.lean`,
`Carried.lean`, `Stacking.lean`, `Rainbow.lean`, `Barycentric.lean`, `KKM.lean`,
`PathFollowing.lean`, `Bridge.lean`: pseudomanifolds with connected links, carried subdivisions
and Sperner colorings, stacking, and the bounds on rainbow facets of arXiv:1701.04955, Section 4)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`
(in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/Pseudomanifold.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

#check TopComb.Pseudomanifold.IsCarriedSubdivision.odd_ncard_rainbow
/-- info: 'TopComb.Pseudomanifold.IsCarriedSubdivision.odd_ncard_rainbow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCarriedSubdivision.odd_ncard_rainbow

#check TopComb.Pseudomanifold.exists_rainbowFacet_superset
/-- info: 'TopComb.Pseudomanifold.exists_rainbowFacet_superset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_rainbowFacet_superset

#check TopComb.Pseudomanifold.IsCarriedSubdivision.isWeakPseudomanifold_carriedSub_restrictTo
/-- info: 'TopComb.Pseudomanifold.IsCarriedSubdivision.isWeakPseudomanifold_carriedSub_restrictTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCarriedSubdivision.isWeakPseudomanifold_carriedSub_restrictTo

#check TopComb.Pseudomanifold.link_eq_simplexBoundary_of_facets
/-- info: 'TopComb.Pseudomanifold.link_eq_simplexBoundary_of_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.link_eq_simplexBoundary_of_facets

#check TopComb.Pseudomanifold.exists_link_eq_simplexBoundary
/-- info: 'TopComb.Pseudomanifold.exists_link_eq_simplexBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_link_eq_simplexBoundary

#check TopComb.Pseudomanifold.exists_degree_eq_of_facets
/-- info: 'TopComb.Pseudomanifold.exists_degree_eq_of_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_degree_eq_of_facets

#check TopComb.Pseudomanifold.IsStacked.isCombinatorialSphere
/-- info: 'TopComb.Pseudomanifold.IsStacked.isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsStacked.isCombinatorialSphere

#check TopComb.Pseudomanifold.isClosedPseudomanifold_unstack
/-- info: 'TopComb.Pseudomanifold.isClosedPseudomanifold_unstack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.isClosedPseudomanifold_unstack

#check TopComb.Pseudomanifold.stellarSubdivision_unstack
/-- info: 'TopComb.Pseudomanifold.stellarSubdivision_unstack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.stellarSubdivision_unstack

#check TopComb.Pseudomanifold.isStackingVertex_of_degree_eq
/-- info: 'TopComb.Pseudomanifold.isStackingVertex_of_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.isStackingVertex_of_degree_eq

#check TopComb.Pseudomanifold.IsCarriedSubdivision.unstack
/-- info: 'TopComb.Pseudomanifold.IsCarriedSubdivision.unstack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCarriedSubdivision.unstack

#check TopComb.Pseudomanifold.numFacets_unstack
/-- info: 'TopComb.Pseudomanifold.numFacets_unstack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.numFacets_unstack

#check TopComb.Pseudomanifold.numFacets_le_of_carriedSubdivision
/-- info: 'TopComb.Pseudomanifold.numFacets_le_of_carriedSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.numFacets_le_of_carriedSubdivision

#check TopComb.Pseudomanifold.succ_numFacets_le_of_not_isCombinatorialSphere
/-- info: 'TopComb.Pseudomanifold.succ_numFacets_le_of_not_isCombinatorialSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.succ_numFacets_le_of_not_isCombinatorialSphere

#check TopComb.Pseudomanifold.isWeakPseudomanifold_chainSubdivision
/-- info: 'TopComb.Pseudomanifold.isWeakPseudomanifold_chainSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.isWeakPseudomanifold_chainSubdivision

#check TopComb.Pseudomanifold.pseudomanifoldBoundary_chainSubdivision
/-- info: 'TopComb.Pseudomanifold.pseudomanifoldBoundary_chainSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.pseudomanifoldBoundary_chainSubdivision

#check TopComb.Pseudomanifold.IsCarriedSubdivision.chainSubdivision
/-- info: 'TopComb.Pseudomanifold.IsCarriedSubdivision.chainSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.IsCarriedSubdivision.chainSubdivision

#check TopComb.Pseudomanifold.numFacets_le_colorful
/-- info: 'TopComb.Pseudomanifold.numFacets_le_colorful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.numFacets_le_colorful

#check TopComb.Pseudomanifold.isCarriedSubdivision_self
/-- info: 'TopComb.Pseudomanifold.isCarriedSubdivision_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.isCarriedSubdivision_self

#check TopComb.Pseudomanifold.exists_isFineSubdivision
/-- info: 'TopComb.Pseudomanifold.exists_isFineSubdivision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_isFineSubdivision

#check TopComb.Pseudomanifold.exists_pos_of_forall_close
/-- info: 'TopComb.Pseudomanifold.exists_pos_of_forall_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_pos_of_forall_close

#check TopComb.Pseudomanifold.numFacets_le_kkm
/-- info: 'TopComb.Pseudomanifold.numFacets_le_kkm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.numFacets_le_kkm

#check TopComb.Pseudomanifold.even_facet
/-- info: 'TopComb.Pseudomanifold.even_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.even_facet

#check TopComb.Pseudomanifold.even_ncard_zeroSet_add_ncard_posBoundarySet
/-- info: 'TopComb.Pseudomanifold.even_ncard_zeroSet_add_ncard_posBoundarySet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.even_ncard_zeroSet_add_ncard_posBoundarySet
