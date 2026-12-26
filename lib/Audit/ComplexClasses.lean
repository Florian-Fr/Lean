module

import TopComb.ComplexClasses.Overview

/-! # Axiom audit of the library: classes of simplicial complexes

Prints the statements of `TopComb/ComplexClasses` (collapses of facets and shellability, shelling
orders, definitions in terms of the dimension, connected links, constructible spheres, PL realizations,
semimodular lattices, examples) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/ComplexClasses.lean`. -/

#check @TopComb.ComplexClasses.IsFacetCollapse.exists_eq_deletion
/--
info: 'TopComb.ComplexClasses.IsFacetCollapse.exists_eq_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.IsFacetCollapse.exists_eq_deletion

#check @TopComb.ComplexClasses.IsFacetCollapse.le
/--
info: 'TopComb.ComplexClasses.IsFacetCollapse.le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.IsFacetCollapse.le

#check @TopComb.ComplexClasses.IsFacetCollapse.dimension_le
/--
info: 'TopComb.ComplexClasses.IsFacetCollapse.dimension_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.IsFacetCollapse.dimension_le

#check @TopComb.ComplexClasses.IsFacetCollapse.collapsesTo
/--
info: 'TopComb.ComplexClasses.IsFacetCollapse.collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.IsFacetCollapse.collapsesTo

#check @TopComb.ComplexClasses.IsFacetCollapse.nonempty_homotopyEquiv
/--
info: 'TopComb.ComplexClasses.IsFacetCollapse.nonempty_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.IsFacetCollapse.nonempty_homotopyEquiv

#check @TopComb.ComplexClasses.IsFacetCollapse.isShellable
/--
info: 'TopComb.ComplexClasses.IsFacetCollapse.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.IsFacetCollapse.isShellable

#check @TopComb.ComplexClasses.isShellable_iff_reflTransGen
/--
info: 'TopComb.ComplexClasses.isShellable_iff_reflTransGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isShellable_iff_reflTransGen

#check @TopComb.ComplexClasses.isShellingOrder_iff_card_inter
/--
info: 'TopComb.ComplexClasses.isShellingOrder_iff_card_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isShellingOrder_iff_card_inter

#check @TopComb.ComplexClasses.mem_boundaryIntersection
/--
info: 'TopComb.ComplexClasses.mem_boundaryIntersection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.mem_boundaryIntersection

#check @TopComb.ComplexClasses.isShellingOrder_iff_boundary
/--
info: 'TopComb.ComplexClasses.isShellingOrder_iff_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isShellingOrder_iff_boundary

#check @TopComb.ComplexClasses.HasDimension.unique
/--
info: 'TopComb.ComplexClasses.HasDimension.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasDimension.unique

#check @TopComb.ComplexClasses.hasDimension_neg_one_iff
/--
info: 'TopComb.ComplexClasses.hasDimension_neg_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.hasDimension_neg_one_iff

#check @TopComb.ComplexClasses.hasDimension_natCast_iff
/--
info: 'TopComb.ComplexClasses.hasDimension_natCast_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.hasDimension_natCast_iff

#check @TopComb.ComplexClasses.exists_hasDimension
/--
info: 'TopComb.ComplexClasses.exists_hasDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.exists_hasDimension

#check @TopComb.IsConstructible.hasDimension
/--
info: 'TopComb.IsConstructible.hasDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.hasDimension

#check @TopComb.ComplexClasses.exists_isConstructible_iff
/--
info: 'TopComb.ComplexClasses.exists_isConstructible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.exists_isConstructible_iff

#check @TopComb.ComplexClasses.isCohenMacaulay_iff_hasDimension
/--
info: 'TopComb.ComplexClasses.isCohenMacaulay_iff_hasDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isCohenMacaulay_iff_hasDimension

#check @TopComb.ComplexClasses.isHomotopyCohenMacaulay_iff_hasDimension
/--
info: 'TopComb.ComplexClasses.isHomotopyCohenMacaulay_iff_hasDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isHomotopyCohenMacaulay_iff_hasDimension

#check @TopComb.ComplexClasses.connectedSpace_poly_iff
/--
info: 'TopComb.ComplexClasses.connectedSpace_poly_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.connectedSpace_poly_iff

#check @TopComb.ComplexClasses.HasConnectedLinks.link
/--
info: 'TopComb.ComplexClasses.HasConnectedLinks.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasConnectedLinks.link

#check @TopComb.ComplexClasses.HasConnectedLinks.reflTransGen
/--
info: 'TopComb.ComplexClasses.HasConnectedLinks.reflTransGen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasConnectedLinks.reflTransGen

#check @TopComb.IsCohenMacaulay.hasConnectedLinks
/--
info: 'TopComb.IsCohenMacaulay.hasConnectedLinks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.hasConnectedLinks

#check @TopComb.ComplexClasses.HasConnectedLinks.card_le_of_maximal
/--
info: 'TopComb.ComplexClasses.HasConnectedLinks.card_le_of_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasConnectedLinks.card_le_of_maximal

#check @TopComb.ComplexClasses.HasConnectedLinks.exists_isPure
/--
info: 'TopComb.ComplexClasses.HasConnectedLinks.exists_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasConnectedLinks.exists_isPure

#check @TopComb.ComplexClasses.HasConnectedLinks.facet_reachable
/--
info: 'TopComb.ComplexClasses.HasConnectedLinks.facet_reachable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.HasConnectedLinks.facet_reachable

#check @TopComb.IsGorensteinStar.encard_incidentFacets
/--
info: 'TopComb.IsGorensteinStar.encard_incidentFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGorensteinStar.encard_incidentFacets

#check @TopComb.ComplexClasses.isCombinatorialSphere_of_homeomorph_sphere
/--
info: 'TopComb.ComplexClasses.isCombinatorialSphere_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isCombinatorialSphere_of_homeomorph_sphere

#check @TopComb.ComplexClasses.isPLSphere_space_iff
/--
info: 'TopComb.ComplexClasses.isPLSphere_space_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isPLSphere_space_iff

#check @TopComb.ComplexClasses.isPLBall_space_iff
/--
info: 'TopComb.ComplexClasses.isPLBall_space_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isPLBall_space_iff

#check @TopComb.ComplexClasses.isPLSphere_space_congr
/--
info: 'TopComb.ComplexClasses.isPLSphere_space_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isPLSphere_space_congr

#check @TopComb.ComplexClasses.isPLBall_space_congr
/--
info: 'TopComb.ComplexClasses.isPLBall_space_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isPLBall_space_congr

#check @TopComb.ComplexClasses.isShellable_orderComplex_of_isUpperModularLattice
/--
info: 'TopComb.ComplexClasses.isShellable_orderComplex_of_isUpperModularLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isShellable_orderComplex_of_isUpperModularLattice

#check @TopComb.ComplexClasses.isHomotopyCohenMacaulay_orderComplex_of_isUpperModularLattice
/--
info: 'TopComb.ComplexClasses.isHomotopyCohenMacaulay_orderComplex_of_isUpperModularLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isHomotopyCohenMacaulay_orderComplex_of_isUpperModularLattice

#check @TopComb.ComplexClasses.isCohenMacaulay_orderComplex_of_isUpperModularLattice
/--
info: 'TopComb.ComplexClasses.isCohenMacaulay_orderComplex_of_isUpperModularLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isCohenMacaulay_orderComplex_of_isUpperModularLattice

#check @TopComb.ComplexClasses.mem_pathFour
/--
info: 'TopComb.ComplexClasses.mem_pathFour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.mem_pathFour

#check @TopComb.ComplexClasses.not_isCone_pathFour
/--
info: 'TopComb.ComplexClasses.not_isCone_pathFour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.not_isCone_pathFour

#check @TopComb.ComplexClasses.isNonevasive_pathFour
/--
info: 'TopComb.ComplexClasses.isNonevasive_pathFour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isNonevasive_pathFour

#check @TopComb.ComplexClasses.contractibleSpace_twoTriangles
/--
info: 'TopComb.ComplexClasses.contractibleSpace_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.contractibleSpace_twoTriangles

#check @TopComb.ComplexClasses.not_isCohenMacaulay_twoTriangles
/--
info: 'TopComb.ComplexClasses.not_isCohenMacaulay_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.not_isCohenMacaulay_twoTriangles

#check @TopComb.ComplexClasses.not_isConstructible_twoTriangles
/--
info: 'TopComb.ComplexClasses.not_isConstructible_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.not_isConstructible_twoTriangles

#check @TopComb.ComplexClasses.forall_isAcyclicBelow_projectivePlaneSix_iff
/--
info: 'TopComb.ComplexClasses.forall_isAcyclicBelow_projectivePlaneSix_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.forall_isAcyclicBelow_projectivePlaneSix_iff

#check @TopComb.ComplexClasses.isCohenMacaulay_projectivePlaneSix_iff
/--
info: 'TopComb.ComplexClasses.isCohenMacaulay_projectivePlaneSix_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexClasses.isCohenMacaulay_projectivePlaneSix_iff
