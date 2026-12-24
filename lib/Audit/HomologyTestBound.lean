module

import TopComb.Homology.DisconnectedIntersection
import TopComb.Homology.ComponentRank
import TopComb.Hom.HomologyTestBound
import TopComb.Hom.PathComponents
import TopComb.Hom.GraphUnion
import TopComb.Hom.DisjointUnionTests

/-!
# Axiom audit: bounds of homology tests, and glued graphs

The bound for the chromatic number given by a homology test, path components of Hom complexes,
unions of graphs that meet in vertices far from each other, disjoint unions of graphs, and the
homology of a space with two open sets whose intersection is not connected (D. Kozlov,
*Combinatorial Algebraic Topology*, Section 19.3.4).
-/

#check TopComb.isZero_reducedHomology_zero_iff
/--
info: 'TopComb.isZero_reducedHomology_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_reducedHomology_zero_iff

#check TopComb.not_isZero_reducedHomology_one_of_isOpen_cover
/--
info: 'TopComb.not_isZero_reducedHomology_one_of_isOpen_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isZero_reducedHomology_one_of_isOpen_cover

#check TopComb.zerothHomotopyEquivOfFibres
/--
info: 'TopComb.zerothHomotopyEquivOfFibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zerothHomotopyEquivOfFibres

#check TopComb.finrank_reducedHomology_zero
/--
info: 'TopComb.finrank_reducedHomology_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_reducedHomology_zero

#check TopComb.HomologyVanishesBelow
/--
info: 'TopComb.HomologyVanishesBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyVanishesBelow

#check TopComb.homologyVanishesBelow_zero_iff
/--
info: 'TopComb.homologyVanishesBelow_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyVanishesBelow_zero_iff

#check TopComb.homologyVanishesBelow_succ_iff
/--
info: 'TopComb.homologyVanishesBelow_succ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyVanishesBelow_succ_iff

#check TopComb.homologyVanishesBelow_one_iff
/--
info: 'TopComb.homologyVanishesBelow_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyVanishesBelow_one_iff

#check TopComb.HomologyVanishesBelow.mono
/--
info: 'TopComb.HomologyVanishesBelow.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyVanishesBelow.mono

#check TopComb.HomologyVanishesBelow.of_homotopyEquiv
/--
info: 'TopComb.HomologyVanishesBelow.of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomologyVanishesBelow.of_homotopyEquiv

#check TopComb.homologyVanishesBelow_of_connGE
/--
info: 'TopComb.homologyVanishesBelow_of_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyVanishesBelow_of_connGE

#check TopComb.homologyVanishesBelow_cases
/--
info: 'TopComb.homologyVanishesBelow_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homologyVanishesBelow_cases

#check TopComb.HomComplex.homologyTestBound
/--
info: 'TopComb.HomComplex.homologyTestBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound

#check TopComb.HomComplex.le_homologyTestBound
/--
info: 'TopComb.HomComplex.le_homologyTestBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.le_homologyTestBound

#check TopComb.HomComplex.homologyTestBound_eq
/--
info: 'TopComb.HomComplex.homologyTestBound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_eq

#check TopComb.HomComplex.homologyTestBound_of_isEmpty
/--
info: 'TopComb.HomComplex.homologyTestBound_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_of_isEmpty

#check TopComb.HomComplex.homologyTestBound_eq_top
/--
info: 'TopComb.HomComplex.homologyTestBound_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_eq_top

#check TopComb.HomComplex.homologyTestBound_cases
/--
info: 'TopComb.HomComplex.homologyTestBound_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_cases

#check TopComb.HomComplex.homologyTestBound_congr
/--
info: 'TopComb.HomComplex.homologyTestBound_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_congr

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_le
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_le

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.exists_homologyTestBound_eq
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.exists_homologyTestBound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.exists_homologyTestBound_eq

#check TopComb.HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_eq_chromaticNumber
/--
info: 'TopComb.HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_eq_chromaticNumber'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsStiefelWhitneyTestGraph.homologyTestBound_eq_chromaticNumber

#check TopComb.HomComplex.homologyTestBound_of_not_pathConnectedSpace
/--
info: 'TopComb.HomComplex.homologyTestBound_of_not_pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_of_not_pathConnectedSpace

#check TopComb.HomComplex.homologyTestBound_of_pathConnectedSpace
/--
info: 'TopComb.HomComplex.homologyTestBound_of_pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_of_pathConnectedSpace

#check TopComb.HomComplex.HomSp.single_mem_homRelSet
/--
info: 'TopComb.HomComplex.HomSp.single_mem_homRelSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.single_mem_homRelSet

#check TopComb.HomComplex.HomSp.ofRelHom
/--
info: 'TopComb.HomComplex.HomSp.ofRelHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRelHom

#check TopComb.HomComplex.HomSp.pt_ofRelHom_ne_zero
/--
info: 'TopComb.HomComplex.HomSp.pt_ofRelHom_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pt_ofRelHom_ne_zero

#check TopComb.HomComplex.HomSp.eq_ofRelHom
/--
info: 'TopComb.HomComplex.HomSp.eq_ofRelHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.eq_ofRelHom

#check TopComb.HomComplex.HomSp.ofRelHom_injective
/--
info: 'TopComb.HomComplex.HomSp.ofRelHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofRelHom_injective

#check TopComb.HomComplex.HomSp.exists_path_of_rel
/--
info: 'TopComb.HomComplex.HomSp.exists_path_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_path_of_rel

#check TopComb.HomComplex.HomSp.joined_of_rel
/--
info: 'TopComb.HomComplex.HomSp.joined_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_of_rel

#check TopComb.HomComplex.HomSp.joined_ofRelHom
/--
info: 'TopComb.HomComplex.HomSp.joined_ofRelHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_ofRelHom

#check TopComb.HomComplex.HomSp.exists_joined_ofRelHom
/--
info: 'TopComb.HomComplex.HomSp.exists_joined_ofRelHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_joined_ofRelHom

#check TopComb.HomComplex.HomSp.joined_ofRelHom_of_rel
/--
info: 'TopComb.HomComplex.HomSp.joined_ofRelHom_of_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_ofRelHom_of_rel

#check TopComb.HomComplex.HomSp.joined_ofRelHom_of_eq_off
/--
info: 'TopComb.HomComplex.HomSp.joined_ofRelHom_of_eq_off' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_ofRelHom_of_eq_off

#check TopComb.HomComplex.HomSp.pathConnectedSpace_of_ofRelHom
/--
info: 'TopComb.HomComplex.HomSp.pathConnectedSpace_of_ofRelHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pathConnectedSpace_of_ofRelHom

#check TopComb.HomComplex.HomSp.ofAdj
/--
info: 'TopComb.HomComplex.HomSp.ofAdj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.ofAdj

#check TopComb.HomComplex.HomSp.exists_ofAdj_eq
/--
info: 'TopComb.HomComplex.HomSp.exists_ofAdj_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.exists_ofAdj_eq

#check TopComb.HomComplex.HomSp.joined_ofAdj_right
/--
info: 'TopComb.HomComplex.HomSp.joined_ofAdj_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_ofAdj_right

#check TopComb.HomComplex.HomSp.joined_ofAdj_left
/--
info: 'TopComb.HomComplex.HomSp.joined_ofAdj_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_ofAdj_left

#check TopComb.HomComplex.HomSp.joined_ofAdj_symm
/--
info: 'TopComb.HomComplex.HomSp.joined_ofAdj_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.joined_ofAdj_symm

#check TopComb.HomComplex.HomSp.pathConnectedSpace_edge
/--
info: 'TopComb.HomComplex.HomSp.pathConnectedSpace_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.pathConnectedSpace_edge

#check TopComb.HomComplex.HomSp.map_surjective_of_factor
/--
info: 'TopComb.HomComplex.HomSp.map_surjective_of_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.map_surjective_of_factor

#check TopComb.HomComplex.HomSp.mapHomeomorph
/--
info: 'TopComb.HomComplex.HomSp.mapHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mapHomeomorph

#check TopComb.HomComplex.HomSp.mapHomeomorph_apply
/--
info: 'TopComb.HomComplex.HomSp.mapHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.HomSp.mapHomeomorph_apply

#check TopComb.HomComplex.IsFarUnion
/--
info: 'TopComb.HomComplex.IsFarUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion

#check TopComb.HomComplex.IsFarUnion.adj_iff
/--
info: 'TopComb.HomComplex.IsFarUnion.adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.adj_iff

#check TopComb.HomComplex.IsFarUnion.symm
/--
info: 'TopComb.HomComplex.IsFarUnion.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.symm

#check TopComb.HomComplex.IsFarUnion.homLeft
/--
info: 'TopComb.HomComplex.IsFarUnion.homLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.homLeft

#check TopComb.HomComplex.IsFarUnion.mem_range_of_adj
/--
info: 'TopComb.HomComplex.IsFarUnion.mem_range_of_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.mem_range_of_adj

#check TopComb.HomComplex.IsFarUnion.not_adj
/--
info: 'TopComb.HomComplex.IsFarUnion.not_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.not_adj

#check TopComb.HomComplex.IsFarUnion.eq_of_adj_adj
/--
info: 'TopComb.HomComplex.IsFarUnion.eq_of_adj_adj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.eq_of_adj_adj

#check TopComb.HomComplex.IsFarUnion.eq_of_mixed
/--
info: 'TopComb.HomComplex.IsFarUnion.eq_of_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.eq_of_mixed

#check TopComb.HomComplex.IsFarUnion.connected
/--
info: 'TopComb.HomComplex.IsFarUnion.connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.connected

#check TopComb.HomComplex.IsFarUnion.not_colorable_two
/--
info: 'TopComb.HomComplex.IsFarUnion.not_colorable_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.not_colorable_two

#check TopComb.HomComplex.IsFarUnion.exists_factor_triangle
/--
info: 'TopComb.HomComplex.IsFarUnion.exists_factor_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.exists_factor_triangle

#check TopComb.HomComplex.IsFarUnion.homeomorphTriangle
/--
info: 'TopComb.HomComplex.IsFarUnion.homeomorphTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.homeomorphTriangle

#check TopComb.HomComplex.IsFarUnion.homologyTestBound_triangle
/--
info: 'TopComb.HomComplex.IsFarUnion.homologyTestBound_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.homologyTestBound_triangle

#check TopComb.HomComplex.IsFarUnion.edgeRegion
/--
info: 'TopComb.HomComplex.IsFarUnion.edgeRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.edgeRegion

#check TopComb.HomComplex.IsFarUnion.isOpen_edgeRegion
/--
info: 'TopComb.HomComplex.IsFarUnion.isOpen_edgeRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.isOpen_edgeRegion

#check TopComb.HomComplex.IsFarUnion.isPathConnected_edgeRegion
/--
info: 'TopComb.HomComplex.IsFarUnion.isPathConnected_edgeRegion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.isPathConnected_edgeRegion

#check TopComb.HomComplex.IsFarUnion.exists_concentrated
/--
info: 'TopComb.HomComplex.IsFarUnion.exists_concentrated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.exists_concentrated

#check TopComb.HomComplex.IsFarUnion.not_isZero_reducedHomology_one
/--
info: 'TopComb.HomComplex.IsFarUnion.not_isZero_reducedHomology_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.not_isZero_reducedHomology_one

#check TopComb.HomComplex.IsFarUnion.homologyTestBound_edge
/--
info: 'TopComb.HomComplex.IsFarUnion.homologyTestBound_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.IsFarUnion.homologyTestBound_edge

#check TopComb.HomComplex.glueInr
/--
info: 'TopComb.HomComplex.glueInr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.glueInr

#check TopComb.HomComplex.glueGraph
/--
info: 'TopComb.HomComplex.glueGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.glueGraph

#check TopComb.HomComplex.glueInr_apply
/--
info: 'TopComb.HomComplex.glueInr_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.glueInr_apply

#check TopComb.HomComplex.glueInr_of_notMem
/--
info: 'TopComb.HomComplex.glueInr_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.glueInr_of_notMem

#check TopComb.HomComplex.range_inl_inter_range_glueInr
/--
info: 'TopComb.HomComplex.range_inl_inter_range_glueInr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.range_inl_inter_range_glueInr

#check TopComb.HomComplex.isFarUnion_glueGraph
/--
info: 'TopComb.HomComplex.isFarUnion_glueGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isFarUnion_glueGraph

#check TopComb.HomComplex.sumGraphIso
/--
info: 'TopComb.HomComplex.sumGraphIso' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.sumGraphIso

#check TopComb.HomComplex.homeomorphGraphSum
/--
info: 'TopComb.HomComplex.homeomorphGraphSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homeomorphGraphSum

#check TopComb.HomComplex.homologyTestBound_sum
/--
info: 'TopComb.HomComplex.homologyTestBound_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_sum

#check TopComb.HomComplex.homeomorphGraphSumOfIsEmpty
/--
info: 'TopComb.HomComplex.homeomorphGraphSumOfIsEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homeomorphGraphSumOfIsEmpty

#check TopComb.HomComplex.homologyTestBound_sum_of_isEmpty
/--
info: 'TopComb.HomComplex.homologyTestBound_sum_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.homologyTestBound_sum_of_isEmpty

#check TopComb.HomComplex.isEmpty_homSp_complete
/--
info: 'TopComb.HomComplex.isEmpty_homSp_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.isEmpty_homSp_complete

#check TopComb.HomComplex.exists_eq_ofRelHom_complete
/--
info: 'TopComb.HomComplex.exists_eq_ofRelHom_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.exists_eq_ofRelHom_complete

#check TopComb.HomComplex.nonempty_homeomorph_complete_self
/--
info: 'TopComb.HomComplex.nonempty_homeomorph_complete_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomComplex.nonempty_homeomorph_complete_self
