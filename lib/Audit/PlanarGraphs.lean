module

import TopComb.Planar.Drawing
import TopComb.Planar.DrawingExamples
import TopComb.Planar.Euler
import TopComb.Planar.EulerArcs
import TopComb.Planar.EulerComplement
import TopComb.Planar.EulerForests
import TopComb.Planar.EulerMinors
import TopComb.Planar.Faces
import TopComb.Planar.FiveColor
import TopComb.Planar.FiveColorPlane

/-!
# Axiom audit: plane graphs

The statements of the results on drawings of multigraphs in a plane, Euler's formula, the number of
edges of planar graphs and their minors, and the five-colour theorem, and a check that they depend
on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

#check TopComb.components
/--
info: 'TopComb.components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.components

#check TopComb.connectedComponentsEquivComponents
/--
info: 'TopComb.connectedComponentsEquivComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connectedComponentsEquivComponents

#check TopComb.components_image
/--
info: 'TopComb.components_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.components_image

#check TopComb.nonempty_of_mem_components
/--
info: 'TopComb.nonempty_of_mem_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_of_mem_components

#check TopComb.subset_of_mem_components
/--
info: 'TopComb.subset_of_mem_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_of_mem_components

#check TopComb.isPreconnected_of_mem_components
/--
info: 'TopComb.isPreconnected_of_mem_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPreconnected_of_mem_components

#check TopComb.subset_of_mem_components_of_nonempty
/--
info: 'TopComb.subset_of_mem_components_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subset_of_mem_components_of_nonempty

#check TopComb.eq_of_mem_components
/--
info: 'TopComb.eq_of_mem_components' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_mem_components

#check TopComb.mem_components_of_forall
/--
info: 'TopComb.mem_components_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_components_of_forall

#check TopComb.exists_components_superset
/--
info: 'TopComb.exists_components_superset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_components_superset

#check TopComb.mem_components_iff
/--
info: 'TopComb.mem_components_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_components_iff

#check TopComb.edgeGraph
/--
info: 'TopComb.edgeGraph' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeGraph

#check TopComb.edgeGraph_adj
/--
info: 'TopComb.edgeGraph_adj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeGraph_adj

#check TopComb.edgeGraph_mono
/--
info: 'TopComb.edgeGraph_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeGraph_mono

#check TopComb.reachable_of_mem_ends
/--
info: 'TopComb.reachable_of_mem_ends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reachable_of_mem_ends

#check TopComb.GraphDrawing
/--
info: 'TopComb.GraphDrawing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing

#check TopComb.GraphDrawing.support
/--
info: 'TopComb.GraphDrawing.support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.support

#check TopComb.GraphDrawing.regions
/--
info: 'TopComb.GraphDrawing.regions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.regions

#check TopComb.GraphDrawing.interior
/--
info: 'TopComb.GraphDrawing.interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.interior

#check TopComb.GraphDrawing.point_mem_support
/--
info: 'TopComb.GraphDrawing.point_mem_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.point_mem_support

#check TopComb.GraphDrawing.arc_mem_support
/--
info: 'TopComb.GraphDrawing.arc_mem_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.arc_mem_support

#check TopComb.GraphDrawing.support_mono
/--
info: 'TopComb.GraphDrawing.support_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.support_mono

#check TopComb.GraphDrawing.isCompact_support
/--
info: 'TopComb.GraphDrawing.isCompact_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.isCompact_support

#check TopComb.GraphDrawing.mem_Ioo_or
/--
info: 'TopComb.GraphDrawing.mem_Ioo_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.mem_Ioo_or

#check TopComb.GraphDrawing.exists_mem_ends
/--
info: 'TopComb.GraphDrawing.exists_mem_ends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.exists_mem_ends

#check TopComb.GraphDrawing.point_mem_range_arc
/--
info: 'TopComb.GraphDrawing.point_mem_range_arc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.point_mem_range_arc

#check TopComb.GraphDrawing.mem_ends_of_arc_eq
/--
info: 'TopComb.GraphDrawing.mem_ends_of_arc_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.mem_ends_of_arc_eq

#check TopComb.GraphDrawing.range_arc_subset
/--
info: 'TopComb.GraphDrawing.range_arc_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.range_arc_subset

#check TopComb.GraphDrawing.support_eq
/--
info: 'TopComb.GraphDrawing.support_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.support_eq

#check TopComb.GraphDrawing.interior_nonempty
/--
info: 'TopComb.GraphDrawing.interior_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.interior_nonempty

#check TopComb.GraphDrawing.isPreconnected_interior
/--
info: 'TopComb.GraphDrawing.isPreconnected_interior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.isPreconnected_interior

#check TopComb.GraphDrawing.disjoint_interior_support
/--
info: 'TopComb.GraphDrawing.disjoint_interior_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.disjoint_interior_support

#check TopComb.GraphDrawing.support_insert
/--
info: 'TopComb.GraphDrawing.support_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.support_insert

#check TopComb.GraphDrawing.restrict
/--
info: 'TopComb.GraphDrawing.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.restrict

#check TopComb.GraphDrawing.map
/--
info: 'TopComb.GraphDrawing.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.map

#check TopComb.GraphDrawing.support_map
/--
info: 'TopComb.GraphDrawing.support_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.support_map

#check TopComb.GraphDrawing.regions_map
/--
info: 'TopComb.GraphDrawing.regions_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.regions_map

#check TopComb.finite_and_finrank_of_exact
/--
info: 'TopComb.finite_and_finrank_of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_and_finrank_of_exact

#check TopComb.finite_connectedComponents_and_card
/--
info: 'TopComb.finite_connectedComponents_and_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_connectedComponents_and_card

#check TopComb.addInfty
/--
info: 'TopComb.addInfty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addInfty

#check TopComb.isClosed_addInfty
/--
info: 'TopComb.isClosed_addInfty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_addInfty

#check TopComb.addInfty_ne_univ
/--
info: 'TopComb.addInfty_ne_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.addInfty_ne_univ

#check TopComb.subsingleton_cohomology_succ_of_unique
/--
info: 'TopComb.subsingleton_cohomology_succ_of_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_succ_of_unique

#check TopComb.nonempty_cohomology_addInfty_equiv
/--
info: 'TopComb.nonempty_cohomology_addInfty_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomology_addInfty_equiv

#check TopComb.ncard_components_compl
/--
info: 'TopComb.ncard_components_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_components_compl

#check TopComb.nonempty_cohomology_fibres_equiv
/--
info: 'TopComb.nonempty_cohomology_fibres_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomology_fibres_equiv

#check TopComb.nonempty_cohomology_zero_equiv_int
/--
info: 'TopComb.nonempty_cohomology_zero_equiv_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_cohomology_zero_equiv_int

#check TopComb.finite_and_finrank_cohomology_zero
/--
info: 'TopComb.finite_and_finrank_cohomology_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_and_finrank_cohomology_zero

#check TopComb.subsingleton_cohomology_succ_of_fibres
/--
info: 'TopComb.subsingleton_cohomology_succ_of_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_succ_of_fibres

#check TopComb.subsingleton_cohomology_succ_of_finite
/--
info: 'TopComb.subsingleton_cohomology_succ_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_succ_of_finite

#check TopComb.arcEnds
/--
info: 'TopComb.arcEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcEnds

#check TopComb.isClosed_arcEnds
/--
info: 'TopComb.isClosed_arcEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_arcEnds

#check TopComb.ncard_arcEnds
/--
info: 'TopComb.ncard_arcEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_arcEnds

#check TopComb.arcs_cohomology
/--
info: 'TopComb.arcs_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcs_cohomology

#check TopComb.arcs_pair_cohomology
/--
info: 'TopComb.arcs_pair_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcs_pair_cohomology

#check TopComb.finrank_cohomology_one_arcs
/--
info: 'TopComb.finrank_cohomology_one_arcs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_cohomology_one_arcs

#check TopComb.GraphDrawing.Belongs
/--
info: 'TopComb.GraphDrawing.Belongs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.Belongs

#check TopComb.GraphDrawing.exists_belongs
/--
info: 'TopComb.GraphDrawing.exists_belongs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.exists_belongs

#check TopComb.GraphDrawing.Belongs.reachable_point
/--
info: 'TopComb.GraphDrawing.Belongs.reachable_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.Belongs.reachable_point

#check TopComb.GraphDrawing.Belongs.reachable
/--
info: 'TopComb.GraphDrawing.Belongs.reachable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.Belongs.reachable

#check TopComb.GraphDrawing.componentMap
/--
info: 'TopComb.GraphDrawing.componentMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.componentMap

#check TopComb.GraphDrawing.componentMap_eq_of_belongs
/--
info: 'TopComb.GraphDrawing.componentMap_eq_of_belongs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.componentMap_eq_of_belongs

#check TopComb.GraphDrawing.componentMap_point
/--
info: 'TopComb.GraphDrawing.componentMap_point' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.componentMap_point

#check TopComb.GraphDrawing.isClosed_fibre_componentMap
/--
info: 'TopComb.GraphDrawing.isClosed_fibre_componentMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.isClosed_fibre_componentMap

#check TopComb.GraphDrawing.isConnected_fibre_componentMap
/--
info: 'TopComb.GraphDrawing.isConnected_fibre_componentMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.isConnected_fibre_componentMap

#check TopComb.GraphDrawing.ncard_regions_complex
/--
info: 'TopComb.GraphDrawing.ncard_regions_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_regions_complex

#check TopComb.GraphDrawing.ncard_regions
/--
info: 'TopComb.GraphDrawing.ncard_regions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_regions

#check TopComb.GraphDrawing.ncard_regions_of_connected
/--
info: 'TopComb.GraphDrawing.ncard_regions_of_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_regions_of_connected

#check TopComb.GraphDrawing.Borders
/--
info: 'TopComb.GraphDrawing.Borders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.Borders

#check TopComb.GraphDrawing.locallyConnectedSpace_of_homeomorph
/--
info: 'TopComb.GraphDrawing.locallyConnectedSpace_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.locallyConnectedSpace_of_homeomorph

#check TopComb.GraphDrawing.mem_regions_iff
/--
info: 'TopComb.GraphDrawing.mem_regions_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.mem_regions_iff

#check TopComb.GraphDrawing.mem_regions_of_borders
/--
info: 'TopComb.GraphDrawing.mem_regions_of_borders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.mem_regions_of_borders

#check TopComb.GraphDrawing.ncard_regions_le_add_one
/--
info: 'TopComb.GraphDrawing.ncard_regions_le_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_regions_le_add_one

#check TopComb.GraphDrawing.ncard_borders_le_two
/--
info: 'TopComb.GraphDrawing.ncard_borders_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_borders_le_two

#check TopComb.GraphDrawing.mul_ncard_regions_le
/--
info: 'TopComb.GraphDrawing.mul_ncard_regions_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.mul_ncard_regions_le

#check TopComb.numComponents
/--
info: 'TopComb.numComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.numComponents

#check TopComb.rel_of_reachable
/--
info: 'TopComb.rel_of_reachable' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rel_of_reachable

#check TopComb.numComponents_empty
/--
info: 'TopComb.numComponents_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.numComponents_empty

#check TopComb.numComponents_anti
/--
info: 'TopComb.numComponents_anti' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.numComponents_anti

#check TopComb.card_components_insert_lt
/--
info: 'TopComb.card_components_insert_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_components_insert_lt

#check TopComb.forest_insert
/--
info: 'TopComb.forest_insert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forest_insert

#check TopComb.exists_spanning_forest
/--
info: 'TopComb.exists_spanning_forest' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_spanning_forest

#check TopComb.ncard_add_card_components_le_of_lt_egirth
/--
info: 'TopComb.ncard_add_card_components_le_of_lt_egirth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_add_card_components_le_of_lt_egirth

#check TopComb.IsMinorOf
/--
info: 'TopComb.IsMinorOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMinorOf

#check TopComb.isMinorOf_refl
/--
info: 'TopComb.isMinorOf_refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMinorOf_refl

#check TopComb.reachable_of_induce_connected
/--
info: 'TopComb.reachable_of_induce_connected' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reachable_of_induce_connected

#check TopComb.GraphDrawing.one_le_ncard_regions
/--
info: 'TopComb.GraphDrawing.one_le_ncard_regions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.one_le_ncard_regions

#check TopComb.GraphDrawing.ncard_edgeSet_of_isMinorOf
/--
info: 'TopComb.GraphDrawing.ncard_edgeSet_of_isMinorOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_edgeSet_of_isMinorOf

#check TopComb.GraphDrawing.ncard_edgeSet_add_six_le
/--
info: 'TopComb.GraphDrawing.ncard_edgeSet_add_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_edgeSet_add_six_le

#check TopComb.GraphDrawing.ncard_edgeSet_add_four_le
/--
info: 'TopComb.GraphDrawing.ncard_edgeSet_add_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_edgeSet_add_four_le

#check TopComb.induce_union_connected_of_adj
/--
info: 'TopComb.induce_union_connected_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.induce_union_connected_of_adj

#check TopComb.IsMinorOf.of_injective
/--
info: 'TopComb.IsMinorOf.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMinorOf.of_injective

#check TopComb.IsMinorOf.contract_two
/--
info: 'TopComb.IsMinorOf.contract_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMinorOf.contract_two

#check TopComb.colorable_of_coloring_off
/--
info: 'TopComb.colorable_of_coloring_off' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_of_coloring_off

#check TopComb.exists_ncard_neighborSet_le_five
/--
info: 'TopComb.exists_ncard_neighborSet_le_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ncard_neighborSet_le_five

#check TopComb.colorable_five_of_isMinorOf
/--
info: 'TopComb.colorable_five_of_isMinorOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_five_of_isMinorOf

#check TopComb.euclideanPlaneHomeomorph
/--
info: 'TopComb.euclideanPlaneHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanPlaneHomeomorph

#check TopComb.IsPlanar
/--
info: 'TopComb.IsPlanar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanar

#check TopComb.IsPlanarGraph
/--
info: 'TopComb.IsPlanarGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph

#check TopComb.edgeGraph_val_univ
/--
info: 'TopComb.edgeGraph_val_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeGraph_val_univ

#check TopComb.IsPlanar.isPlanarGraph
/--
info: 'TopComb.IsPlanar.isPlanarGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanar.isPlanarGraph

#check TopComb.IsPlanarGraph.of_hom
/--
info: 'TopComb.IsPlanarGraph.of_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.of_hom

#check TopComb.GraphDrawing.three_le_ncard_borders
/--
info: 'TopComb.GraphDrawing.three_le_ncard_borders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.three_le_ncard_borders

#check TopComb.GraphDrawing.three_mul_ncard_regions_le
/--
info: 'TopComb.GraphDrawing.three_mul_ncard_regions_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.three_mul_ncard_regions_le

#check TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_six_le
/--
info: 'TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_six_le

#check TopComb.IsPlanarGraph.ncard_edgeSet_add_six_le
/--
info: 'TopComb.IsPlanarGraph.ncard_edgeSet_add_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.ncard_edgeSet_add_six_le

#check TopComb.IsPlanarGraph.ncard_edgeSet_add_four_le
/--
info: 'TopComb.IsPlanarGraph.ncard_edgeSet_add_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.ncard_edgeSet_add_four_le

#check TopComb.IsPlanarGraph.exists_neighborSet_le_five
/--
info: 'TopComb.IsPlanarGraph.exists_neighborSet_le_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.exists_neighborSet_le_five

#check TopComb.colorable_five_of_forall_finite
/--
info: 'TopComb.colorable_five_of_forall_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.colorable_five_of_forall_finite

#check TopComb.IsPlanarGraph.colorable_five
/--
info: 'TopComb.IsPlanarGraph.colorable_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.colorable_five

#check TopComb.IsPlanar.exists_coloring_five
/--
info: 'TopComb.IsPlanar.exists_coloring_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanar.exists_coloring_five

#check TopComb.not_isMinorOf_completeGraph_five
/--
info: 'TopComb.not_isMinorOf_completeGraph_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isMinorOf_completeGraph_five

#check TopComb.not_isPlanarGraph_completeGraph_five
/--
info: 'TopComb.not_isPlanarGraph_completeGraph_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPlanarGraph_completeGraph_five

#check TopComb.four_le_egirth_of_coloring
/--
info: 'TopComb.four_le_egirth_of_coloring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.four_le_egirth_of_coloring

#check TopComb.not_isPlanarGraph_completeBipartite
/--
info: 'TopComb.not_isPlanarGraph_completeBipartite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isPlanarGraph_completeBipartite

#check TopComb.GraphDrawing.isPlanar
/--
info: 'TopComb.GraphDrawing.isPlanar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.isPlanar

#check TopComb.GraphDrawing.ofSegments
/--
info: 'TopComb.GraphDrawing.ofSegments' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ofSegments

#check TopComb.pointsFour
/--
info: 'TopComb.pointsFour' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsFour

#check TopComb.IsPlanarGraph.completeGraph_four
/--
info: 'TopComb.IsPlanarGraph.completeGraph_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.completeGraph_four

#check TopComb.IsPlanarGraph.of_card_le_four
/--
info: 'TopComb.IsPlanarGraph.of_card_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.of_card_le_four

#check TopComb.isPlanarGraph_star
/--
info: 'TopComb.isPlanarGraph_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPlanarGraph_star

#check TopComb.loopDrawing
/--
info: 'TopComb.loopDrawing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopDrawing

#check TopComb.ncard_regions_loopDrawing
/--
info: 'TopComb.ncard_regions_loopDrawing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_regions_loopDrawing

#check TopComb.GraphDrawing.ncard_regions_isTree
/--
info: 'TopComb.GraphDrawing.ncard_regions_isTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GraphDrawing.ncard_regions_isTree
