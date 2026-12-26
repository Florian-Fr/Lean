module

import TopComb.LocalHomology.Overview

/-! # Axiom audit of the library: local homology of polyhedra

Prints the principal statements of `TopComb/LocalHomology` (the theorem of J. Munkres, Buchsbaum and
Gorenstein* complexes) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/LocalHomologyPolyhedra.lean`. -/

#check TopComb.LocalHomology.nonempty_iso_link
/--
info: 'TopComb.LocalHomology.nonempty_iso_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.nonempty_iso_link

#check TopComb.LocalHomology.isZero_of_lt
/--
info: 'TopComb.LocalHomology.isZero_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isZero_of_lt

#check TopComb.LocalHomology.isZero_of_link_ne_bot
/--
info: 'TopComb.LocalHomology.isZero_of_link_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isZero_of_link_ne_bot

#check TopComb.LocalHomology.nonempty_iso_of_link_eq_bot
/--
info: 'TopComb.LocalHomology.nonempty_iso_of_link_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.nonempty_iso_of_link_eq_bot

#check TopComb.LocalHomology.exists_support_eq
/--
info: 'TopComb.LocalHomology.exists_support_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.exists_support_eq

#check TopComb.LocalHomology.isCohenMacaulay_skeleton_iff
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_skeleton_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_skeleton_iff

#check TopComb.LocalHomology.isCohenMacaulay_iff_of_homeomorph
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_iff_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_iff_of_homeomorph

#check TopComb.LocalHomology.localHomology_dimension
/--
info: 'TopComb.LocalHomology.localHomology_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.localHomology_dimension

#check TopComb.LocalHomology.dimension_eq_of_homeomorph
/--
info: 'TopComb.LocalHomology.dimension_eq_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.dimension_eq_of_homeomorph

#check TopComb.LocalHomology.isCohenMacaulay_congr
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_congr

#check TopComb.LocalHomology.ringIsCohenMacaulay_congr
/--
info: 'TopComb.LocalHomology.ringIsCohenMacaulay_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.ringIsCohenMacaulay_congr

#check TopComb.LocalHomology.isCohenMacaulay_of_homologyManifold
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_of_homologyManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_of_homologyManifold

#check TopComb.LocalHomology.isCohenMacaulay_of_homeomorph_closedBall
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_of_homeomorph_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_of_homeomorph_closedBall

#check TopComb.LocalHomology.isCohenMacaulay_subdivision_iff
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_subdivision_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_subdivision_iff

#check TopComb.LocalHomology.isBuchsbaum_iff_of_homeomorph
/--
info: 'TopComb.LocalHomology.isBuchsbaum_iff_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_iff_of_homeomorph

#check TopComb.LocalHomology.isBuchsbaum_congr
/--
info: 'TopComb.LocalHomology.isBuchsbaum_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_congr

#check TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum
/--
info: 'TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum

#check TopComb.LocalHomology.isBuchsbaum_of_homologyManifold
/--
info: 'TopComb.LocalHomology.isBuchsbaum_of_homologyManifold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_of_homologyManifold

#check TopComb.LocalHomology.isBuchsbaum_of_chartedSpace
/--
info: 'TopComb.LocalHomology.isBuchsbaum_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_of_chartedSpace

#check TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace
/--
info: 'TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace

#check TopComb.LocalHomology.isBuchsbaum_subdivision_iff
/--
info: 'TopComb.LocalHomology.isBuchsbaum_subdivision_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_subdivision_iff

#check TopComb.LocalHomology.isGorensteinStar_iff_of_homeomorph
/--
info: 'TopComb.LocalHomology.isGorensteinStar_iff_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isGorensteinStar_iff_of_homeomorph

#check TopComb.LocalHomology.isGorensteinStar_congr
/--
info: 'TopComb.LocalHomology.isGorensteinStar_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isGorensteinStar_congr

#check TopComb.LocalHomology.isGorensteinStar_of_chartedSpace
/--
info: 'TopComb.LocalHomology.isGorensteinStar_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isGorensteinStar_of_chartedSpace

#check TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere
/--
info: 'TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isGorensteinStar_of_homeomorph_sphere

#check TopComb.LocalHomology.isGorensteinStar_subdivision_iff
/--
info: 'TopComb.LocalHomology.isGorensteinStar_subdivision_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isGorensteinStar_subdivision_iff

#check TopComb.LocalHomology.isBuchsbaum_twoEdges
/--
info: 'TopComb.LocalHomology.isBuchsbaum_twoEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isBuchsbaum_twoEdges

#check TopComb.LocalHomology.not_isCohenMacaulay_twoEdges
/--
info: 'TopComb.LocalHomology.not_isCohenMacaulay_twoEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.not_isCohenMacaulay_twoEdges

#check TopComb.LocalHomology.not_isCohenMacaulay_of_homeomorph_twoEdges
/--
info: 'TopComb.LocalHomology.not_isCohenMacaulay_of_homeomorph_twoEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.not_isCohenMacaulay_of_homeomorph_twoEdges

#check TopComb.IsCohenMacaulay.isBuchsbaum
/--
info: 'TopComb.IsCohenMacaulay.isBuchsbaum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCohenMacaulay.isBuchsbaum

#check TopComb.isBuchsbaum_iff_vertex
/--
info: 'TopComb.isBuchsbaum_iff_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isBuchsbaum_iff_vertex

#check TopComb.isGorensteinStar_iff
/--
info: 'TopComb.isGorensteinStar_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGorensteinStar_iff

#check TopComb.IsGorensteinStar.hNumber_sub_eq
/--
info: 'TopComb.IsGorensteinStar.hNumber_sub_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGorensteinStar.hNumber_sub_eq
