module

import TopComb.Combinatorics.HomCompleteCount
import TopComb.CW.SphereWedgeCount
import TopComb.Hom.CoboundarySets
import TopComb.Hom.Complete
import TopComb.Hom.EulerCharacteristic
import TopComb.Polytope.SimplexDifference

/-!
# Axiom audit: Hom complexes of complete graphs

The number of spheres in the Hom complexes of complete graphs, the Euler characteristic of Hom
complexes, deleted products, the polytope of differences of a simplex, and coboundaries of sets of
cells (D. Kozlov, *Combinatorial Algebraic Topology*, Section 19.2).
-/

#check TopComb.homCompleteCount
/--
info: 'TopComb.homCompleteCount' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount

#check TopComb.homCompleteEuler
/--
info: 'TopComb.homCompleteEuler' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler

#check TopComb.homCompleteCount_zero_left
/--
info: 'TopComb.homCompleteCount_zero_left' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_zero_left

#check TopComb.homCompleteCount_zero_right
/--
info: 'TopComb.homCompleteCount_zero_right' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_zero_right

#check TopComb.homCompleteCount_of_lt
/--
info: 'TopComb.homCompleteCount_of_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_of_lt

#check TopComb.homCompleteCount_self
/--
info: 'TopComb.homCompleteCount_self' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_self

#check TopComb.homCompleteCount_succ_succ
/--
info: 'TopComb.homCompleteCount_succ_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_succ_succ

#check TopComb.homCompleteCount_rec
/--
info: 'TopComb.homCompleteCount_rec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_rec

#check TopComb.homCompleteCount_one_left
/--
info: 'TopComb.homCompleteCount_one_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_one_left

#check TopComb.homCompleteCount_two_left
/--
info: 'TopComb.homCompleteCount_two_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_two_left

#check TopComb.homCompleteCount_pos_iff
/--
info: 'TopComb.homCompleteCount_pos_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_pos_iff

#check TopComb.homCompleteEuler_zero_left
/--
info: 'TopComb.homCompleteEuler_zero_left' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_zero_left

#check TopComb.homCompleteEuler_succ_zero
/--
info: 'TopComb.homCompleteEuler_succ_zero' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_succ_zero

#check TopComb.homCompleteEuler_succ_succ
/--
info: 'TopComb.homCompleteEuler_succ_succ' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_succ_succ

#check TopComb.homCompleteEuler_of_lt
/--
info: 'TopComb.homCompleteEuler_of_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_of_lt

#check TopComb.homCompleteEuler_self
/--
info: 'TopComb.homCompleteEuler_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_self

#check TopComb.homCompleteEuler_one_left
/--
info: 'TopComb.homCompleteEuler_one_left' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_one_left

#check TopComb.homCompleteEuler_eq
/--
info: 'TopComb.homCompleteEuler_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_eq

#check TopComb.homCompleteCount_eq
/--
info: 'TopComb.homCompleteCount_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_eq

#check TopComb.homCompleteEuler_eq_sum
/--
info: 'TopComb.homCompleteEuler_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_eq_sum

#check TopComb.sum_neg_one_pow_coveringMaps
/--
info: 'TopComb.sum_neg_one_pow_coveringMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_neg_one_pow_coveringMaps

#check TopComb.stirlingSeries
/--
info: 'TopComb.stirlingSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stirlingSeries

#check TopComb.coeff_stirlingSeries
/--
info: 'TopComb.coeff_stirlingSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_stirlingSeries

#check TopComb.stirlingSeries_zero
/--
info: 'TopComb.stirlingSeries_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stirlingSeries_zero

#check TopComb.stirlingSeries_succ
/--
info: 'TopComb.stirlingSeries_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stirlingSeries_succ

#check TopComb.stirlingSeries_mul_prod
/--
info: 'TopComb.stirlingSeries_mul_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stirlingSeries_mul_prod

#check TopComb.homCompleteSeries
/--
info: 'TopComb.homCompleteSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteSeries

#check TopComb.coeff_homCompleteSeries
/--
info: 'TopComb.coeff_homCompleteSeries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_homCompleteSeries

#check TopComb.homCompleteEuler_succ_sub
/--
info: 'TopComb.homCompleteEuler_succ_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_succ_sub

#check TopComb.homCompleteCount_add
/--
info: 'TopComb.homCompleteCount_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_add

#check TopComb.homCompleteSeries_eq
/--
info: 'TopComb.homCompleteSeries_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteSeries_eq

#check TopComb.homCompleteSeries_one
/--
info: 'TopComb.homCompleteSeries_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteSeries_one

#check TopComb.homCompleteSeries_two
/--
info: 'TopComb.homCompleteSeries_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteSeries_two

#check TopComb.homCompleteEuler_eq_sum_stirling
/--
info: 'TopComb.homCompleteEuler_eq_sum_stirling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteEuler_eq_sum_stirling

#check TopComb.homCompleteCount_eq_sum_stirling
/--
info: 'TopComb.homCompleteCount_eq_sum_stirling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_eq_sum_stirling

#check TopComb.homCompleteCount_eq_sum_choose
/--
info: 'TopComb.homCompleteCount_eq_sum_choose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homCompleteCount_eq_sum_choose

#check TopComb.finite_of_homotopyEquiv_sphereWedge
/--
info: 'TopComb.finite_of_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_of_homotopyEquiv_sphereWedge

#check TopComb.eulerChar_eq_of_homotopyEquiv_sphereBouquet
/--
info: 'TopComb.eulerChar_eq_of_homotopyEquiv_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_eq_of_homotopyEquiv_sphereBouquet

#check TopComb.sphereBouquet_count_unique
/--
info: 'TopComb.sphereBouquet_count_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereBouquet_count_unique

#check TopComb.nonempty_homotopyEquiv_sphereBouquet_iff
/--
info: 'TopComb.nonempty_homotopyEquiv_sphereBouquet_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_sphereBouquet_iff

#check TopComb.ProductComplex.coboundarySet
/--
info: 'TopComb.ProductComplex.coboundarySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coboundarySet

#check TopComb.ProductComplex.mem_coboundarySet
/--
info: 'TopComb.ProductComplex.mem_coboundarySet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.mem_coboundarySet

#check TopComb.ProductComplex.finite_setOf_lt
/--
info: 'TopComb.ProductComplex.finite_setOf_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.finite_setOf_lt

#check TopComb.ProductComplex.ncard_facets
/--
info: 'TopComb.ProductComplex.ncard_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.ncard_facets

#check TopComb.ProductComplex.coboundarySet_singleton
/--
info: 'TopComb.ProductComplex.coboundarySet_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coboundarySet_singleton

#check TopComb.ProductComplex.coboundarySet_symmDiff
/--
info: 'TopComb.ProductComplex.coboundarySet_symmDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coboundarySet_symmDiff

#check TopComb.ProductComplex.coboundarySet_empty
/--
info: 'TopComb.ProductComplex.coboundarySet_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coboundarySet_empty

#check TopComb.ProductComplex.coboundarySet_union_eq
/--
info: 'TopComb.ProductComplex.coboundarySet_union_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coboundarySet_union_eq

#check TopComb.ProductComplex.oddCycleFull
/--
info: 'TopComb.ProductComplex.oddCycleFull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.oddCycleFull

#check TopComb.ProductComplex.oddCycleCover
/--
info: 'TopComb.ProductComplex.oddCycleCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.oddCycleCover

#check TopComb.ProductComplex.coboundarySet_oddCycle
/--
info: 'TopComb.ProductComplex.coboundarySet_oddCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.coboundarySet_oddCycle

#check TopComb.HomComplex.HomSp.cochains_d_indicator
/--
info: 'TopComb.HomComplex.HomSp.cochains_d_indicator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cochains_d_indicator

#check TopComb.deletedProductCells
/--
info: 'TopComb.deletedProductCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletedProductCells

#check TopComb.mem_deletedProductCells
/--
info: 'TopComb.mem_deletedProductCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_deletedProductCells

#check TopComb.deletedProductCells_const
/--
info: 'TopComb.deletedProductCells_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletedProductCells_const

#check TopComb.deletedProductCells_top
/--
info: 'TopComb.deletedProductCells_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.deletedProductCells_top

#check TopComb.ProductComplex.dim_add_card
/--
info: 'TopComb.ProductComplex.dim_add_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.dim_add_card

#check TopComb.HomCell.card_biUnion_complete
/--
info: 'TopComb.HomCell.card_biUnion_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.card_biUnion_complete

#check TopComb.HomCell.dim_add_card_le
/--
info: 'TopComb.HomCell.dim_add_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.dim_add_card_le

#check TopComb.HomCell.ofCoveringMap
/--
info: 'TopComb.HomCell.ofCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.ofCoveringMap

#check TopComb.HomCell.mem_ofCoveringMap
/--
info: 'TopComb.HomCell.mem_ofCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.mem_ofCoveringMap

#check TopComb.HomCell.ofCoveringMap_bijective
/--
info: 'TopComb.HomCell.ofCoveringMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.ofCoveringMap_bijective

#check TopComb.HomCell.dim_ofCoveringMap
/--
info: 'TopComb.HomCell.dim_ofCoveringMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.dim_ofCoveringMap

#check TopComb.HomCell.sum_neg_one_pow_dim_complete
/--
info: 'TopComb.HomCell.sum_neg_one_pow_dim_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.sum_neg_one_pow_dim_complete

#check TopComb.HomCell.dim_eq_zero_of_card_eq
/--
info: 'TopComb.HomCell.dim_eq_zero_of_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.dim_eq_zero_of_card_eq

#check TopComb.HomCell.card_of_card_eq
/--
info: 'TopComb.HomCell.card_of_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomCell.card_of_card_eq

#check TopComb.HomComplex.HomSp.completeHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.completeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.completeHomeomorph

#check TopComb.HomComplex.HomSp.completeHomeomorph_apply_val
/--
info: 'TopComb.HomComplex.HomSp.completeHomeomorph_apply_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.completeHomeomorph_apply_val

#check TopComb.HomComplex.HomSp.connGE_complete
/--
info: 'TopComb.HomComplex.HomSp.connGE_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.connGE_complete

#check TopComb.HomComplex.HomSp.isEmpty_cell_complete
/--
info: 'TopComb.HomComplex.HomSp.isEmpty_cell_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.isEmpty_cell_complete

#check TopComb.HomComplex.HomSp.eulerChar_complete
/--
info: 'TopComb.HomComplex.HomSp.eulerChar_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.eulerChar_complete

#check TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_sphereBouquet_complete
/--
info: 'TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_sphereBouquet_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.nonempty_homotopyEquiv_sphereBouquet_complete

#check TopComb.HomComplex.HomSp.eq_homCompleteCount
/--
info: 'TopComb.HomComplex.HomSp.eq_homCompleteCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.eq_homCompleteCount

#check TopComb.ProductComplex.finsum_neg_one_pow_card_cell
/--
info: 'TopComb.ProductComplex.finsum_neg_one_pow_card_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.finsum_neg_one_pow_card_cell

#check TopComb.ProductComplex.cwEulerChar_eq_sum
/--
info: 'TopComb.ProductComplex.cwEulerChar_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProductComplex.cwEulerChar_eq_sum

#check TopComb.HomComplex.HomSp.finiteCWType
/--
info: 'TopComb.HomComplex.HomSp.finiteCWType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.finiteCWType

#check TopComb.HomComplex.HomSp.cwEulerChar_eq_sum
/--
info: 'TopComb.HomComplex.HomSp.cwEulerChar_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.cwEulerChar_eq_sum

#check TopComb.HomComplex.HomSp.eulerChar_eq_sum
/--
info: 'TopComb.HomComplex.HomSp.eulerChar_eq_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.eulerChar_eq_sum

#check TopComb.Polytope.unitSimplex
/--
info: 'TopComb.Polytope.unitSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.unitSimplex

#check TopComb.Polytope.single_mem_unitSimplex
/--
info: 'TopComb.Polytope.single_mem_unitSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.single_mem_unitSimplex

#check TopComb.Polytope.convex_unitSimplex
/--
info: 'TopComb.Polytope.convex_unitSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.convex_unitSimplex

#check TopComb.Polytope.simplexFace
/--
info: 'TopComb.Polytope.simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexFace

#check TopComb.Polytope.simplexFace_univ
/--
info: 'TopComb.Polytope.simplexFace_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexFace_univ

#check TopComb.Polytope.single_mem_simplexFace
/--
info: 'TopComb.Polytope.single_mem_simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.single_mem_simplexFace

#check TopComb.Polytope.simplexFace_eq_convexHull
/--
info: 'TopComb.Polytope.simplexFace_eq_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexFace_eq_convexHull

#check TopComb.Polytope.simplexDifference
/--
info: 'TopComb.Polytope.simplexDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifference

#check TopComb.Polytope.mem_simplexDifference
/--
info: 'TopComb.Polytope.mem_simplexDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_simplexDifference

#check TopComb.Polytope.isPolytope_simplexDifference
/--
info: 'TopComb.Polytope.isPolytope_simplexDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytope_simplexDifference

#check TopComb.Polytope.neg_simplexDifference
/--
info: 'TopComb.Polytope.neg_simplexDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.neg_simplexDifference

#check TopComb.Polytope.simplexDifferenceFace
/--
info: 'TopComb.Polytope.simplexDifferenceFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace

#check TopComb.Polytope.mem_simplexDifferenceFace
/--
info: 'TopComb.Polytope.mem_simplexDifferenceFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_simplexDifferenceFace

#check TopComb.Polytope.simplexDifferenceFace_eq_convexHull
/--
info: 'TopComb.Polytope.simplexDifferenceFace_eq_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace_eq_convexHull

#check TopComb.Polytope.simplexDifferenceFace_subset
/--
info: 'TopComb.Polytope.simplexDifferenceFace_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace_subset

#check TopComb.Polytope.simplexDifferenceFace_nonempty
/--
info: 'TopComb.Polytope.simplexDifferenceFace_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace_nonempty

#check TopComb.Polytope.neg_simplexDifferenceFace
/--
info: 'TopComb.Polytope.neg_simplexDifferenceFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.neg_simplexDifferenceFace

#check TopComb.Polytope.simplexDifferenceFace_mono
/--
info: 'TopComb.Polytope.simplexDifferenceFace_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace_mono

#check TopComb.Polytope.sum_mul_le_of_isMax
/--
info: 'TopComb.Polytope.sum_mul_le_of_isMax' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.sum_mul_le_of_isMax

#check TopComb.Polytope.setOf_isMax_eq
/--
info: 'TopComb.Polytope.setOf_isMax_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.setOf_isMax_eq

#check TopComb.Polytope.simplexDifferenceFace_mem_properFaces
/--
info: 'TopComb.Polytope.simplexDifferenceFace_mem_properFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace_mem_properFaces

#check TopComb.Polytope.exists_eq_simplexDifferenceFace
/--
info: 'TopComb.Polytope.exists_eq_simplexDifferenceFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_eq_simplexDifferenceFace

#check TopComb.Polytope.simplexDifferenceFace_subset_iff
/--
info: 'TopComb.Polytope.simplexDifferenceFace_subset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.simplexDifferenceFace_subset_iff

#check TopComb.Polytope.disjoint_of_mem_bipCells
/--
info: 'TopComb.Polytope.disjoint_of_mem_bipCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.disjoint_of_mem_bipCells

#check TopComb.Polytope.bipCompleteIso
/--
info: 'TopComb.Polytope.bipCompleteIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.bipCompleteIso

#check TopComb.Polytope.coe_bipCompleteIso
/--
info: 'TopComb.Polytope.coe_bipCompleteIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.coe_bipCompleteIso

#check TopComb.Polytope.bipCompleteIso_flip
/--
info: 'TopComb.Polytope.bipCompleteIso_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.bipCompleteIso_flip

#check TopComb.Polytope.isMin_bipCells_iff
/--
info: 'TopComb.Polytope.isMin_bipCells_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isMin_bipCells_iff

#check TopComb.Polytope.isMax_bipCells_iff
/--
info: 'TopComb.Polytope.isMax_bipCells_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isMax_bipCells_iff

#check TopComb.Polytope.card_isMin_bipCells
/--
info: 'TopComb.Polytope.card_isMin_bipCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.card_isMin_bipCells

#check TopComb.Polytope.card_isMax_bipCells
/--
info: 'TopComb.Polytope.card_isMax_bipCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.card_isMax_bipCells

#check TopComb.Polytope.isEmpty_bipCells_orderIso_dual
/--
info: 'TopComb.Polytope.isEmpty_bipCells_orderIso_dual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isEmpty_bipCells_orderIso_dual

#check TopComb.Polytope.mul_eq_zero_of_homEdge
/--
info: 'TopComb.Polytope.mul_eq_zero_of_homEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mul_eq_zero_of_homEdge

#check TopComb.Polytope.image_sub_closedCell
/--
info: 'TopComb.Polytope.image_sub_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.image_sub_closedCell

#check TopComb.Polytope.intrinsicFrontier_simplexDifference
/--
info: 'TopComb.Polytope.intrinsicFrontier_simplexDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.intrinsicFrontier_simplexDifference

#check TopComb.Polytope.sub_mem_intrinsicFrontier
/--
info: 'TopComb.Polytope.sub_mem_intrinsicFrontier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.sub_mem_intrinsicFrontier

#check TopComb.Polytope.bijective_homEdge
/--
info: 'TopComb.Polytope.bijective_homEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.bijective_homEdge

#check TopComb.Polytope.homEdgeHomeomorph
/--
info: 'TopComb.Polytope.homEdgeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.homEdgeHomeomorph

#check TopComb.Polytope.coe_homEdgeHomeomorph
/--
info: 'TopComb.Polytope.coe_homEdgeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.coe_homEdgeHomeomorph

#check TopComb.Polytope.image_homEdgeHomeomorph_closedCell
/--
info: 'TopComb.Polytope.image_homEdgeHomeomorph_closedCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.image_homEdgeHomeomorph_closedCell

#check TopComb.Polytope.homEdgeHomeomorph_flip
/--
info: 'TopComb.Polytope.homEdgeHomeomorph_flip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.homEdgeHomeomorph_flip
