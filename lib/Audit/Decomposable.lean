module

import TopComb.Evasive.Subdivision
import TopComb.Evasive.DecomposableExamples

/-! Barycentric subdivisions of collapsible complexes; vertex-decomposable, shellable and
constructible complexes. -/

#check TopComb.isNonevasive_fullSub_facets_erase
/--
info: 'TopComb.isNonevasive_fullSub_facets_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_fullSub_facets_erase

#check TopComb.neReducesTo_fullSub_faces
/--
info: 'TopComb.neReducesTo_fullSub_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neReducesTo_fullSub_faces

#check TopComb.map_subdivisionSubcomplex_eq_fullSub
/--
info: 'TopComb.map_subdivisionSubcomplex_eq_fullSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_subdivisionSubcomplex_eq_fullSub

#check TopComb.neReducesTo_barycentricSubdivision
/--
info: 'TopComb.neReducesTo_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.neReducesTo_barycentricSubdivision

#check TopComb.isNonevasive_barycentricSubdivision
/--
info: 'TopComb.isNonevasive_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_barycentricSubdivision

#check TopComb.not_isFreePair_barycentricSubdivision
/--
info: 'TopComb.not_isFreePair_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isFreePair_barycentricSubdivision

#check TopComb.not_collapsible_barycentricSubdivision
/--
info: 'TopComb.not_collapsible_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_collapsible_barycentricSubdivision

#check TopComb.exists_neReducesTo_bingsHouse
/--
info: 'TopComb.exists_neReducesTo_bingsHouse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_neReducesTo_bingsHouse

#check TopComb.IsVertexDecomposable
/--
info: 'TopComb.IsVertexDecomposable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexDecomposable

#check TopComb.isPure_bot
/--
info: 'TopComb.isPure_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_bot

#check TopComb.isShellable_bot
/--
info: 'TopComb.isShellable_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_bot

#check TopComb.IsVertexDecomposable.exists_isPure
/--
info: 'TopComb.IsVertexDecomposable.exists_isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexDecomposable.exists_isPure

#check TopComb.IsVertexDecomposable.of_link_deletion
/--
info: 'TopComb.IsVertexDecomposable.of_link_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexDecomposable.of_link_deletion

#check TopComb.IsVertexDecomposable.induction
/--
info: 'TopComb.IsVertexDecomposable.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexDecomposable.induction

#check TopComb.isVertexDecomposable_iff
/--
info: 'TopComb.isVertexDecomposable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexDecomposable_iff

#check TopComb.isVertexDecomposable_simplex
/--
info: 'TopComb.isVertexDecomposable_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexDecomposable_simplex

#check TopComb.IsConstructible
/--
info: 'TopComb.IsConstructible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible

#check TopComb.IsConstructible.of_simplex
/--
info: 'TopComb.IsConstructible.of_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.of_simplex

#check TopComb.IsConstructible.bot
/--
info: 'TopComb.IsConstructible.bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.bot

#check TopComb.IsConstructible.exists_card_eq
/--
info: 'TopComb.IsConstructible.exists_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.exists_card_eq

#check TopComb.IsConstructible.isPure
/--
info: 'TopComb.IsConstructible.isPure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.isPure

#check TopComb.IsConstructible.finite_faces
/--
info: 'TopComb.IsConstructible.finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.finite_faces

#check TopComb.IsConstructible.eq_bot_of_zero
/--
info: 'TopComb.IsConstructible.eq_bot_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.eq_bot_of_zero

#check TopComb.IsConstructible.ne_bot
/--
info: 'TopComb.IsConstructible.ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConstructible.ne_bot

#check TopComb.isShellable_sup_simplex
/--
info: 'TopComb.isShellable_sup_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_sup_simplex

#check TopComb.IsShellable.induction
/--
info: 'TopComb.IsShellable.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.induction

#check TopComb.coneFaces
/--
info: 'TopComb.coneFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneFaces

#check TopComb.mem_coneFaces
/--
info: 'TopComb.mem_coneFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_coneFaces

#check TopComb.coneFaces_bot
/--
info: 'TopComb.coneFaces_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneFaces_bot

#check TopComb.coneFaces_sup_simplex
/--
info: 'TopComb.coneFaces_sup_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneFaces_sup_simplex

#check TopComb.isShellable_sup_coneFaces
/--
info: 'TopComb.isShellable_sup_coneFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_sup_coneFaces

#check TopComb.deletion_sup_coneFaces_link
/--
info: 'TopComb.deletion_sup_coneFaces_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletion_sup_coneFaces_link

#check TopComb.IsVertexDecomposable.isShellable
/--
info: 'TopComb.IsVertexDecomposable.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsVertexDecomposable.isShellable

#check TopComb.facetUnion
/--
info: 'TopComb.facetUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.facetUnion

#check TopComb.mem_facetUnion
/--
info: 'TopComb.mem_facetUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_facetUnion

#check TopComb.isConstructible_facetUnion
/--
info: 'TopComb.isConstructible_facetUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConstructible_facetUnion

#check TopComb.IsShellable.isConstructible
/--
info: 'TopComb.IsShellable.isConstructible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.isConstructible

#check TopComb.IsShellable.exists_card_inter
/--
info: 'TopComb.IsShellable.exists_card_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.exists_card_inter

#check TopComb.IsShellable.collapsible_of_reducedEulerChar_eq_zero
/--
info: 'TopComb.IsShellable.collapsible_of_reducedEulerChar_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsShellable.collapsible_of_reducedEulerChar_eq_zero

#check TopComb.not_isPure_of_card_lt
/--
info: 'TopComb.not_isPure_of_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPure_of_card_lt

#check TopComb.twoTriangles
/--
info: 'TopComb.twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twoTriangles

#check TopComb.mem_twoTriangles
/--
info: 'TopComb.mem_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_twoTriangles

#check TopComb.isPure_twoTriangles
/--
info: 'TopComb.isPure_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPure_twoTriangles

#check TopComb.isNonevasive_twoTriangles
/--
info: 'TopComb.isNonevasive_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNonevasive_twoTriangles

#check TopComb.not_isShellable_twoTriangles
/--
info: 'TopComb.not_isShellable_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellable_twoTriangles

#check TopComb.not_isVertexDecomposable_twoTriangles
/--
info: 'TopComb.not_isVertexDecomposable_twoTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isVertexDecomposable_twoTriangles

#check TopComb.isVertexDecomposable_twoPoints
/--
info: 'TopComb.isVertexDecomposable_twoPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isVertexDecomposable_twoPoints

#check TopComb.not_isNonevasive_twoPoints
/--
info: 'TopComb.not_isNonevasive_twoPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isNonevasive_twoPoints

#check TopComb.tenTriangles
/--
info: 'TopComb.tenTriangles' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tenTriangles

#check TopComb.isShellable_tenTriangles
/--
info: 'TopComb.isShellable_tenTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_tenTriangles

#check TopComb.not_isVertexDecomposable_tenTriangles
/--
info: 'TopComb.not_isVertexDecomposable_tenTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isVertexDecomposable_tenTriangles

#check TopComb.nineTriangles
/--
info: 'TopComb.nineTriangles' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nineTriangles

#check TopComb.twelveTriangles
/--
info: 'TopComb.twelveTriangles' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.twelveTriangles

#check TopComb.gluedTriangles
/--
info: 'TopComb.gluedTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gluedTriangles

#check TopComb.mem_gluedTriangles
/--
info: 'TopComb.mem_gluedTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_gluedTriangles

#check TopComb.isShellable_nineTriangles
/--
info: 'TopComb.isShellable_nineTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_nineTriangles

#check TopComb.isShellable_twelveTriangles
/--
info: 'TopComb.isShellable_twelveTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isShellable_twelveTriangles

#check TopComb.ofFacets_nineTriangles_inf_ofFacets_twelveTriangles
/--
info: 'TopComb.ofFacets_nineTriangles_inf_ofFacets_twelveTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofFacets_nineTriangles_inf_ofFacets_twelveTriangles

#check TopComb.isConstructible_gluedTriangles
/--
info: 'TopComb.isConstructible_gluedTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConstructible_gluedTriangles

#check TopComb.not_isFreePair_gluedTriangles
/--
info: 'TopComb.not_isFreePair_gluedTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isFreePair_gluedTriangles

#check TopComb.reducedEulerChar_gluedTriangles
/--
info: 'TopComb.reducedEulerChar_gluedTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedEulerChar_gluedTriangles

#check TopComb.not_isShellable_gluedTriangles
/--
info: 'TopComb.not_isShellable_gluedTriangles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isShellable_gluedTriangles
