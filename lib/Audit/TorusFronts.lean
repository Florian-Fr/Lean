module

import TopComb.HomPlus.TorusFront
import TopComb.HomPlus.TorusFrontCircle
import TopComb.HomPlus.TorusFrontCircular
import TopComb.HomPlus.TorusFrontCohomology
import TopComb.HomPlus.TorusFrontCollapse
import TopComb.HomPlus.TorusFrontComplex
import TopComb.HomPlus.TorusFrontExample
import TopComb.HomPlus.TorusFrontGrinding
import TopComb.HomPlus.TorusFrontPath
import TopComb.HomPlus.TorusFrontSymmetry
import TopComb.HomPlus.TorusFrontThin
import TopComb.HomPlus.TorusFrontWidth

/-!
# Axiom audit for torus fronts

`HomPlus/TorusFront.lean`, `HomPlus/TorusFrontPath.lean`: torus fronts, their flips and the
comparison with grid paths. `HomPlus/TorusFrontComplex.lean`: the cubical complex of torus fronts.
`HomPlus/TorusFrontCircular.lean`, `HomPlus/TorusFrontSymmetry.lean`: the comparison with selections
of points on a circle, and the reflection. `HomPlus/TorusFrontWidth.lean`,
`HomPlus/TorusFrontGrinding.lean`, `HomPlus/TorusFrontCollapse.lean`: the width and the collapse
onto the thin flips. `HomPlus/TorusFrontThin.lean`, `HomPlus/TorusFrontCircle.lean`,
`HomPlus/TorusFrontCohomology.lean`: the garland of the thin flips, its homotopy type and its
cohomology. `HomPlus/TorusFrontExample.lean`: the complex for three northbound and three eastbound
edges.
-/


#check TopComb.TorusFront.GridPath
/--
info: 'TopComb.TorusFront.GridPath' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.GridPath

#check TopComb.TorusFront.GridPath.north
/--
info: 'TopComb.TorusFront.GridPath.north' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.GridPath.north

#check TopComb.TorusFront.GridPath.card_north
/--
info: 'TopComb.TorusFront.GridPath.card_north' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.GridPath.card_north

#check TopComb.TorusFront.Front
/--
info: 'TopComb.TorusFront.Front' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Front

#check TopComb.TorusFront.Front.northEquiv
/--
info: 'TopComb.TorusFront.Front.northEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Front.northEquiv

#check TopComb.TorusFront.Front.existsUnique_representative
/--
info: 'TopComb.TorusFront.Front.existsUnique_representative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Front.existsUnique_representative

#check TopComb.TorusFront.GridPath.exists_flip
/--
info: 'TopComb.TorusFront.GridPath.exists_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.GridPath.exists_flip

#check TopComb.TorusFront.existsUnique_flip
/--
info: 'TopComb.TorusFront.existsUnique_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.existsUnique_flip

#check TopComb.TorusFront.Flip
/--
info: 'TopComb.TorusFront.Flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip

#check TopComb.TorusFront.Flip.members
/--
info: 'TopComb.TorusFront.Flip.members' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.members

#check TopComb.TorusFront.Flip.exists_isLift
/--
info: 'TopComb.TorusFront.Flip.exists_isLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.exists_isLift

#check TopComb.TorusFront.Flip.IsLift.le_iff_of_between
/--
info: 'TopComb.TorusFront.Flip.IsLift.le_iff_of_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.IsLift.le_iff_of_between

#check TopComb.TorusFront.HasLegs
/--
info: 'TopComb.TorusFront.HasLegs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.HasLegs

#check TopComb.TorusFront.hasLegs_iff
/--
info: 'TopComb.TorusFront.hasLegs_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.hasLegs_iff

#check TopComb.TorusFront.IsHeight.hasLegs_iff
/--
info: 'TopComb.TorusFront.IsHeight.hasLegs_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.IsHeight.hasLegs_iff

#check TopComb.TorusFront.frontComplex
/--
info: 'TopComb.TorusFront.frontComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.frontComplex

#check TopComb.TorusFront.isLowerSet_frontComplex
/--
info: 'TopComb.TorusFront.isLowerSet_frontComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isLowerSet_frontComplex

#check TopComb.TorusFront.vertex_mem_frontComplex_iff
/--
info: 'TopComb.TorusFront.vertex_mem_frontComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.vertex_mem_frontComplex_iff

#check TopComb.TorusFront.vertex_le_iff
/--
info: 'TopComb.TorusFront.vertex_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.vertex_le_iff

#check TopComb.TorusFront.Flip.facesIso
/--
info: 'TopComb.TorusFront.Flip.facesIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.facesIso

#check TopComb.TorusFront.collapsesTo_fullSub_of_cellCollapsesTo
/--
info: 'TopComb.TorusFront.collapsesTo_fullSub_of_cellCollapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.collapsesTo_fullSub_of_cellCollapsesTo

#check TopComb.TorusFront.frontWidth
/--
info: 'TopComb.TorusFront.frontWidth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.frontWidth

#check TopComb.TorusFront.millstones_tangential
/--
info: 'TopComb.TorusFront.millstones_tangential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.millstones_tangential

#check TopComb.TorusFront.dist_millstones
/--
info: 'TopComb.TorusFront.dist_millstones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.dist_millstones

#check TopComb.TorusFront.sqrt_two_div_two_le_frontWidth
/--
info: 'TopComb.TorusFront.sqrt_two_div_two_le_frontWidth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.sqrt_two_div_two_le_frontWidth

#check TopComb.TorusFront.frontWidth_eq_sqrt_two_div_two_iff
/--
info: 'TopComb.TorusFront.frontWidth_eq_sqrt_two_div_two_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.frontWidth_eq_sqrt_two_div_two_iff

#check TopComb.TorusFront.IsThinFront
/--
info: 'TopComb.TorusFront.IsThinFront' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.IsThinFront

#check TopComb.TorusFront.IsVeryThin
/--
info: 'TopComb.TorusFront.IsVeryThin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.IsVeryThin

#check TopComb.TorusFront.Flip.width
/--
info: 'TopComb.TorusFront.Flip.width' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.width

#check TopComb.TorusFront.Flip.IsThin
/--
info: 'TopComb.TorusFront.Flip.IsThin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.IsThin

#check TopComb.TorusFront.Flip.width_mono
/--
info: 'TopComb.TorusFront.Flip.width_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.width_mono

#check TopComb.TorusFront.Flip.IsLift.isThin_iff
/--
info: 'TopComb.TorusFront.Flip.IsLift.isThin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.IsLift.isThin_iff

#check TopComb.TorusFront.isNW_of_mem_nwExtreme
/--
info: 'TopComb.TorusFront.isNW_of_mem_nwExtreme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isNW_of_mem_nwExtreme

#check TopComb.TorusFront.isSE_of_mem_seExtreme
/--
info: 'TopComb.TorusFront.isSE_of_mem_seExtreme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isSE_of_mem_seExtreme

#check TopComb.TorusFront.Flip.span_raise
/--
info: 'TopComb.TorusFront.Flip.span_raise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.span_raise

#check TopComb.TorusFront.Flip.span_core
/--
info: 'TopComb.TorusFront.Flip.span_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.span_core

#check TopComb.TorusFront.Flip.raise_mem_frontComplex
/--
info: 'TopComb.TorusFront.Flip.raise_mem_frontComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Flip.raise_mem_frontComplex

#check TopComb.TorusFront.cellCollapsesTo_thin
/--
info: 'TopComb.TorusFront.cellCollapsesTo_thin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.cellCollapsesTo_thin

#check TopComb.TorusFront.isThin_of_mem_frontComplex
/--
info: 'TopComb.TorusFront.isThin_of_mem_frontComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isThin_of_mem_frontComplex

#check TopComb.TorusFront.cellCollapsesTo_thinComplex
/--
info: 'TopComb.TorusFront.cellCollapsesTo_thinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.cellCollapsesTo_thinComplex

#check TopComb.TorusFront.collapsesTo_thinComplex
/--
info: 'TopComb.TorusFront.collapsesTo_thinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.collapsesTo_thinComplex

#check TopComb.TorusFront.exists_homotopyEquiv_thinComplex
/--
info: 'TopComb.TorusFront.exists_homotopyEquiv_thinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.exists_homotopyEquiv_thinComplex

#check TopComb.TorusFront.mem_seExtreme_flipAt_iff
/--
info: 'TopComb.TorusFront.mem_seExtreme_flipAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.mem_seExtreme_flipAt_iff

#check TopComb.TorusFront.mem_nwExtreme_iff_flipAt
/--
info: 'TopComb.TorusFront.mem_nwExtreme_iff_flipAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.mem_nwExtreme_iff_flipAt

#check TopComb.TorusFront.not_adjacent_extreme
/--
info: 'TopComb.TorusFront.not_adjacent_extreme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.not_adjacent_extreme

#check TopComb.TorusFront.exists_adjacent_extreme
/--
info: 'TopComb.TorusFront.exists_adjacent_extreme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.exists_adjacent_extreme

#check TopComb.TorusFront.exists_flip_extreme
/--
info: 'TopComb.TorusFront.exists_flip_extreme' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.exists_flip_extreme

#check TopComb.TorusFront.hasLegs_of_isThinFront
/--
info: 'TopComb.TorusFront.hasLegs_of_isThinFront' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.hasLegs_of_isThinFront

#check TopComb.TorusFront.thinCube
/--
info: 'TopComb.TorusFront.thinCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.thinCube

#check TopComb.TorusFront.thinVertex
/--
info: 'TopComb.TorusFront.thinVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.thinVertex

#check TopComb.TorusFront.dim_thinCube
/--
info: 'TopComb.TorusFront.dim_thinCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.dim_thinCube

#check TopComb.TorusFront.isThin_iff_exists_le_thinCube
/--
info: 'TopComb.TorusFront.isThin_iff_exists_le_thinCube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isThin_iff_exists_le_thinCube

#check TopComb.TorusFront.thinCube_eq_iff
/--
info: 'TopComb.TorusFront.thinCube_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.thinCube_eq_iff

#check TopComb.TorusFront.thinVertex_eq_iff
/--
info: 'TopComb.TorusFront.thinVertex_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.thinVertex_eq_iff

#check TopComb.TorusFront.eq_thinVertex_of_le_of_le
/--
info: 'TopComb.TorusFront.eq_thinVertex_of_le_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.eq_thinVertex_of_le_of_le

#check TopComb.TorusFront.isVeryThin_iff
/--
info: 'TopComb.TorusFront.isVeryThin_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isVeryThin_iff

#check TopComb.TorusFront.exists_garland
/--
info: 'TopComb.TorusFront.exists_garland' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.exists_garland

#check TopComb.TorusFront.ncard_maximal_thinComplex
/--
info: 'TopComb.TorusFront.ncard_maximal_thinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.ncard_maximal_thinComplex

#check TopComb.TorusFront.ncard_isVeryThin
/--
info: 'TopComb.TorusFront.ncard_isVeryThin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.ncard_isVeryThin

#check TopComb.TorusFront.frontWidth_of_isVeryThin
/--
info: 'TopComb.TorusFront.frontWidth_of_isVeryThin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.frontWidth_of_isVeryThin

#check TopComb.TorusFront.map_nervePre_eq_fullSub_garlandSet
/--
info: 'TopComb.TorusFront.map_nervePre_eq_fullSub_garlandSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.map_nervePre_eq_fullSub_garlandSet

#check TopComb.TorusFront.collapsesTo_garlandSet
/--
info: 'TopComb.TorusFront.collapsesTo_garlandSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.collapsesTo_garlandSet

#check TopComb.TorusFront.nonempty_homotopyEquiv_thinComplex
/--
info: 'TopComb.TorusFront.nonempty_homotopyEquiv_thinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.nonempty_homotopyEquiv_thinComplex

#check TopComb.TorusFront.frontComplex_collapsesTo_garlandSet
/--
info: 'TopComb.TorusFront.frontComplex_collapsesTo_garlandSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.frontComplex_collapsesTo_garlandSet

#check TopComb.TorusFront.nonempty_homotopyEquiv_frontComplex
/--
info: 'TopComb.TorusFront.nonempty_homotopyEquiv_frontComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.nonempty_homotopyEquiv_frontComplex

#check TopComb.TorusFront.circDist_eq_one_iff
/--
info: 'TopComb.TorusFront.circDist_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.circDist_eq_one_iff

#check TopComb.TorusFront.hasLegs_iff_circDist
/--
info: 'TopComb.TorusFront.hasLegs_iff_circDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.hasLegs_iff_circDist

#check TopComb.TorusFront.CircularCell
/--
info: 'TopComb.TorusFront.CircularCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.CircularCell

#check TopComb.TorusFront.CircularCell.le_iff
/--
info: 'TopComb.TorusFront.CircularCell.le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.CircularCell.le_iff

#check TopComb.TorusFront.circularIso
/--
info: 'TopComb.TorusFront.circularIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.circularIso

#check TopComb.TorusFront.circularIso_sets
/--
info: 'TopComb.TorusFront.circularIso_sets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.circularIso_sets

#check TopComb.TorusFront.dim_circularIso
/--
info: 'TopComb.TorusFront.dim_circularIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.dim_circularIso

#check TopComb.TorusFront.isEmpty_frontComplex_one
/--
info: 'TopComb.TorusFront.isEmpty_frontComplex_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.isEmpty_frontComplex_one

#check TopComb.TorusFront.reflectIso
/--
info: 'TopComb.TorusFront.reflectIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.reflectIso

#check TopComb.TorusFront.nonempty_circularCell_one_iso
/--
info: 'TopComb.TorusFront.nonempty_circularCell_one_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.nonempty_circularCell_one_iso

#check TopComb.TorusFront.card_frontComplex_of_mul_eq
/--
info: 'TopComb.TorusFront.card_frontComplex_of_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.card_frontComplex_of_mul_eq

#check TopComb.TorusFront.card_circularCell_of_mul_eq
/--
info: 'TopComb.TorusFront.card_circularCell_of_mul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.card_circularCell_of_mul_eq

#check TopComb.TorusFront.cohomology_of_homotopyEquiv_circle
/--
info: 'TopComb.TorusFront.cohomology_of_homotopyEquiv_circle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.cohomology_of_homotopyEquiv_circle

#check TopComb.TorusFront.cohomology_frontComplex
/--
info: 'TopComb.TorusFront.cohomology_frontComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.cohomology_frontComplex

#check TopComb.TorusFront.cohomology_thinComplex
/--
info: 'TopComb.TorusFront.cohomology_thinComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.cohomology_thinComplex

#check TopComb.TorusFront.nonempty_homotopyEquiv_circularCell
/--
info: 'TopComb.TorusFront.nonempty_homotopyEquiv_circularCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.nonempty_homotopyEquiv_circularCell

#check TopComb.TorusFront.cohomology_circularCell
/--
info: 'TopComb.TorusFront.cohomology_circularCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.cohomology_circularCell

#check TopComb.TorusFront.Example.exists_le_cube_or_square
/--
info: 'TopComb.TorusFront.Example.exists_le_cube_or_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Example.exists_le_cube_or_square

#check TopComb.TorusFront.Example.squareVertex_le
/--
info: 'TopComb.TorusFront.Example.squareVertex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Example.squareVertex_le

#check TopComb.TorusFront.Example.not_le
/--
info: 'TopComb.TorusFront.Example.not_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusFront.Example.not_le
