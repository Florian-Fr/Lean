import TopComb.CubeComplexes.Overview

/-!
# Median graphs and cube complexes: statement and axiom audit

Results on median graphs, posets with inconsistent pairs, pocsets, cubical complexes with flag
links, and right-angled Artin and Coxeter groups, after H.-J. Bandelt and V. Chepoi, V. Chepoi,
F. Ardila, M. Owen and S. Sullivant (arXiv:1101.2428), and M. Roller (arXiv:1607.07747).
-/

#check @TopComb.CubeComplexes.MedianAlgebra
/--
info: 'TopComb.CubeComplexes.MedianAlgebra' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.MedianAlgebra

#check @TopComb.CubeComplexes.eq_med_of_mem
/--
info: 'TopComb.CubeComplexes.eq_med_of_mem' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.eq_med_of_mem

#check @TopComb.CubeComplexes.exists_mem_forall_of_pairwise_inter
/--
info: 'TopComb.CubeComplexes.exists_mem_forall_of_pairwise_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.exists_mem_forall_of_pairwise_inter

#check @TopComb.CubeComplexes.exists_isMedHalfspace_of_disjoint
/--
info: 'TopComb.CubeComplexes.exists_isMedHalfspace_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.exists_isMedHalfspace_of_disjoint

#check @TopComb.CubeComplexes.IsMedConvex.eq_sInter
/--
info: 'TopComb.CubeComplexes.IsMedConvex.eq_sInter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedConvex.eq_sInter

#check @TopComb.CubeComplexes.halfspaceEmbedding_injective
/--
info: 'TopComb.CubeComplexes.halfspaceEmbedding_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.halfspaceEmbedding_injective

#check @TopComb.CubeComplexes.halfspaceEmbedding_med
/--
info: 'TopComb.CubeComplexes.halfspaceEmbedding_med' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.halfspaceEmbedding_med

#check @TopComb.CubeComplexes.medianAlgebraOfDistribLattice
/--
info: 'TopComb.CubeComplexes.medianAlgebraOfDistribLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.medianAlgebraOfDistribLattice

#check @TopComb.CubeComplexes.med_eq_inf_sup
/--
info: 'TopComb.CubeComplexes.med_eq_inf_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.med_eq_inf_sup

#check @TopComb.CubeComplexes.IsMedianGraph
/--
info: 'TopComb.CubeComplexes.IsMedianGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph

#check @TopComb.CubeComplexes.IsHalfspace
/--
info: 'TopComb.CubeComplexes.IsHalfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsHalfspace

#check @TopComb.CubeComplexes.IsMedianGraph.quadrangle
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.quadrangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.quadrangle

#check @TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_of_local
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_of_local

#check @TopComb.CubeComplexes.IsMedianGraph.isHalfspace_side
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.isHalfspace_side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.isHalfspace_side

#check @TopComb.CubeComplexes.IsMedianGraph.eq_side
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.eq_side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.eq_side

#check @TopComb.CubeComplexes.IsMedianGraph.finite_separating
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.finite_separating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.finite_separating

#check @TopComb.CubeComplexes.IsMedianGraph.ncard_separating
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.ncard_separating' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.ncard_separating

#check @TopComb.CubeComplexes.IsMedianGraph.eq_of_forall_mem_iff
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.eq_of_forall_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.eq_of_forall_mem_iff

#check @TopComb.CubeComplexes.IsMedianGraph.medianAlgebra
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.medianAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.medianAlgebra

#check @TopComb.CubeComplexes.IsMedianGraph.isMedConvex_iff
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.isMedConvex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.isMedConvex_iff

#check @TopComb.CubeComplexes.IsMedianGraph.exists_mem_forall_of_pairwise_inter
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.exists_mem_forall_of_pairwise_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.exists_mem_forall_of_pairwise_inter

#check @TopComb.CubeComplexes.IsMedianGraph.exists_isHalfspace_of_disjoint
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.exists_isHalfspace_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.exists_isHalfspace_of_disjoint

#check @TopComb.CubeComplexes.IsMedianGraph.exists_gate
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.exists_gate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.exists_gate

#check @TopComb.CubeComplexes.IsMedianGraph.parallel_iff_side_eq
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.parallel_iff_side_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.parallel_iff_side_eq

#check @TopComb.CubeComplexes.connected_and_dist_eq_card_symmDiff
/--
info: 'TopComb.CubeComplexes.connected_and_dist_eq_card_symmDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.connected_and_dist_eq_card_symmDiff

#check @TopComb.CubeComplexes.isMedianGraph_of_finset
/--
info: 'TopComb.CubeComplexes.isMedianGraph_of_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_of_finset

#check @TopComb.CubeComplexes.isMedianGraph_hammingGraph_bool
/--
info: 'TopComb.CubeComplexes.isMedianGraph_hammingGraph_bool' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_hammingGraph_bool

#check @TopComb.CubeComplexes.isMedianGraph_medGraph
/--
info: 'TopComb.CubeComplexes.isMedianGraph_medGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_medGraph

#check @TopComb.CubeComplexes.IsMedianGraph.medGraph_eq
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.medGraph_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.medGraph_eq

#check @TopComb.CubeComplexes.median_isMedianGraph_medGraph
/--
info: 'TopComb.CubeComplexes.median_isMedianGraph_medGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.median_isMedianGraph_medGraph

#check @TopComb.CubeComplexes.IsMedianGraph.of_iso
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.of_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.of_iso

#check @TopComb.CubeComplexes.isMedianGraph_of_isTree
/--
info: 'TopComb.CubeComplexes.isMedianGraph_of_isTree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_of_isTree

#check @TopComb.CubeComplexes.IsMedianGraph.boxProd
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.boxProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.boxProd

#check @TopComb.CubeComplexes.isMedianGraph_hasse
/--
info: 'TopComb.CubeComplexes.isMedianGraph_hasse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_hasse

#check @TopComb.CubeComplexes.isMedianGraph_grid
/--
info: 'TopComb.CubeComplexes.isMedianGraph_grid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_grid

#check @TopComb.CubeComplexes.isMedianGraph_of_quadrangle
/--
info: 'TopComb.CubeComplexes.isMedianGraph_of_quadrangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_of_quadrangle

#check @TopComb.CubeComplexes.PosetWithInconsistentPairs
/--
info: 'TopComb.CubeComplexes.PosetWithInconsistentPairs' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.PosetWithInconsistentPairs

#check @TopComb.CubeComplexes.ConsistentIdeal
/--
info: 'TopComb.CubeComplexes.ConsistentIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.ConsistentIdeal

#check @TopComb.CubeComplexes.idealGraph
/--
info: 'TopComb.CubeComplexes.idealGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.idealGraph

#check @TopComb.CubeComplexes.isMedianGraph_idealGraph
/--
info: 'TopComb.CubeComplexes.isMedianGraph_idealGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_idealGraph

#check @TopComb.CubeComplexes.dist_idealGraph
/--
info: 'TopComb.CubeComplexes.dist_idealGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.dist_idealGraph

#check @TopComb.CubeComplexes.RootedHalfspace
/--
info: 'TopComb.CubeComplexes.RootedHalfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.RootedHalfspace

#check @TopComb.CubeComplexes.rootedIso
/--
info: 'TopComb.CubeComplexes.rootedIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.rootedIso

#check @TopComb.CubeComplexes.rootedIso_root
/--
info: 'TopComb.CubeComplexes.rootedIso_root' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.rootedIso_root

#check @TopComb.CubeComplexes.orderIsoRootedHalfspace
/--
info: 'TopComb.CubeComplexes.orderIsoRootedHalfspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.orderIsoRootedHalfspace

#check @TopComb.CubeComplexes.inconsistent_halfspaceOfElem_iff
/--
info: 'TopComb.CubeComplexes.inconsistent_halfspaceOfElem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.inconsistent_halfspaceOfElem_iff

#check @TopComb.CubeComplexes.exists_iso_iff_exists_orderIso
/--
info: 'TopComb.CubeComplexes.exists_iso_iff_exists_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.exists_iso_iff_exists_orderIso

#check @TopComb.CubeComplexes.Pocset
/--
info: 'TopComb.CubeComplexes.Pocset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.Pocset

#check @TopComb.CubeComplexes.PocsetUltrafilter
/--
info: 'TopComb.CubeComplexes.PocsetUltrafilter' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.PocsetUltrafilter

#check @TopComb.CubeComplexes.exists_pocsetUltrafilter
/--
info: 'TopComb.CubeComplexes.exists_pocsetUltrafilter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.exists_pocsetUltrafilter

#check @TopComb.CubeComplexes.dualGraph
/--
info: 'TopComb.CubeComplexes.dualGraph' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.dualGraph

#check @TopComb.CubeComplexes.isMedianGraph_dualGraph
/--
info: 'TopComb.CubeComplexes.isMedianGraph_dualGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_dualGraph

#check @TopComb.CubeComplexes.halfspaceDualIso
/--
info: 'TopComb.CubeComplexes.halfspaceDualIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.halfspaceDualIso

#check @TopComb.CubeComplexes.halfspaceDualIso_apply
/--
info: 'TopComb.CubeComplexes.halfspaceDualIso_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.halfspaceDualIso_apply

#check @TopComb.CubeComplexes.pocsetDualEquiv
/--
info: 'TopComb.CubeComplexes.pocsetDualEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.pocsetDualEquiv

#check @TopComb.CubeComplexes.pocsetDualEquiv_opp
/--
info: 'TopComb.CubeComplexes.pocsetDualEquiv_opp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.pocsetDualEquiv_opp

#check @TopComb.CubeComplexes.CubicalComplex
/--
info: 'TopComb.CubeComplexes.CubicalComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex

#check @TopComb.CubeComplexes.CubicalComplex.HasFlagLinks
/--
info: 'TopComb.CubeComplexes.CubicalComplex.HasFlagLinks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.HasFlagLinks

#check @TopComb.CubeComplexes.CubicalComplex.hasFlagLinks_iff
/--
info: 'TopComb.CubeComplexes.CubicalComplex.hasFlagLinks_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.hasFlagLinks_iff

#check @TopComb.CubeComplexes.CubicalComplex.Realization
/--
info: 'TopComb.CubeComplexes.CubicalComplex.Realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.Realization

#check @TopComb.CubeComplexes.IsMedianGraph.cubicalComplex
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.cubicalComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.cubicalComplex

#check @TopComb.CubeComplexes.IsMedianGraph.graph_cubicalComplex
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.graph_cubicalComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.graph_cubicalComplex

#check @TopComb.CubeComplexes.IsMedianGraph.hasFlagLinks
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.hasFlagLinks' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.hasFlagLinks

#check @TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_of_mem_cubesOf
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_of_mem_cubesOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.isGeodConvex_of_mem_cubesOf

#check @TopComb.CubeComplexes.IsMedianGraph.collapsible
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.collapsible

#check @TopComb.CubeComplexes.IsMedianGraph.contractibleSpace_realization
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.contractibleSpace_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.contractibleSpace_realization

#check @TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube

#check @TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube_of_finite
/--
info: 'TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsMedianGraph.exists_invariant_cube_of_finite

#check @TopComb.CubeComplexes.SquareComplex
/--
info: 'TopComb.CubeComplexes.SquareComplex' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex

#check @TopComb.CubeComplexes.SquareComplex.IsNonpositivelyCurved
/--
info: 'TopComb.CubeComplexes.SquareComplex.IsNonpositivelyCurved' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.IsNonpositivelyCurved

#check @TopComb.CubeComplexes.SquareComplex.IsReduced.flipEquiv_of_pathHomotopic
/--
info: 'TopComb.CubeComplexes.SquareComplex.IsReduced.flipEquiv_of_pathHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.IsReduced.flipEquiv_of_pathHomotopic

#check @TopComb.CubeComplexes.SquareComplex.IsReduced.length_le
/--
info: 'TopComb.CubeComplexes.SquareComplex.IsReduced.length_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.IsReduced.length_le

#check @TopComb.CubeComplexes.SquareComplex.IsSimplyConnected
/--
info: 'TopComb.CubeComplexes.SquareComplex.IsSimplyConnected' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.IsSimplyConnected

#check @TopComb.CubeComplexes.SquareComplex.IsReduced.length_eq_dist
/--
info: 'TopComb.CubeComplexes.SquareComplex.IsReduced.length_eq_dist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.IsReduced.length_eq_dist

#check @TopComb.CubeComplexes.SquareComplex.isMedianGraph_skeleton
/--
info: 'TopComb.CubeComplexes.SquareComplex.isMedianGraph_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.isMedianGraph_skeleton

#check @TopComb.CubeComplexes.CubicalComplex.squareComplex
/--
info: 'TopComb.CubeComplexes.CubicalComplex.squareComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.squareComplex

#check @TopComb.CubeComplexes.CubicalComplex.skeleton_squareComplex
/--
info: 'TopComb.CubeComplexes.CubicalComplex.skeleton_squareComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.skeleton_squareComplex

#check @TopComb.CubeComplexes.CubicalComplex.isNonpositivelyCurved
/--
info: 'TopComb.CubeComplexes.CubicalComplex.isNonpositivelyCurved' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.isNonpositivelyCurved

#check @TopComb.CubeComplexes.CubicalComplex.isSimplyConnected_squareComplex
/--
info: 'TopComb.CubeComplexes.CubicalComplex.isSimplyConnected_squareComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.isSimplyConnected_squareComplex

#check @TopComb.CubeComplexes.CubicalComplex.isMedianGraph_graph
/--
info: 'TopComb.CubeComplexes.CubicalComplex.isMedianGraph_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.isMedianGraph_graph

#check @TopComb.CubeComplexes.CubicalComplex.cubes_eq_cubesOf
/--
info: 'TopComb.CubeComplexes.CubicalComplex.cubes_eq_cubesOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.cubes_eq_cubesOf

#check @TopComb.CubeComplexes.CubicalComplex.eq_cubicalComplex
/--
info: 'TopComb.CubeComplexes.CubicalComplex.eq_cubicalComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.eq_cubicalComplex

#check @TopComb.CubeComplexes.CubicalComplex.contractibleSpace_realization
/--
info: 'TopComb.CubeComplexes.CubicalComplex.contractibleSpace_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CubicalComplex.contractibleSpace_realization

#check @TopComb.CubeComplexes.isMedianGraph_iff_exists_cubicalComplex
/--
info: 'TopComb.CubeComplexes.isMedianGraph_iff_exists_cubicalComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_iff_exists_cubicalComplex

#check @TopComb.CubeComplexes.SquareComplex.WordGroup
/--
info: 'TopComb.CubeComplexes.SquareComplex.WordGroup' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.WordGroup

#check @TopComb.CubeComplexes.SquareComplex.WordGroup.lift
/--
info: 'TopComb.CubeComplexes.SquareComplex.WordGroup.lift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.WordGroup.lift

#check @TopComb.CubeComplexes.SquareComplex.WordGroup.ofWord_eq_iff_of_isReduced
/--
info: 'TopComb.CubeComplexes.SquareComplex.WordGroup.ofWord_eq_iff_of_isReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.WordGroup.ofWord_eq_iff_of_isReduced

#check @TopComb.CubeComplexes.SquareComplex.cayley_isSimplyConnected
/--
info: 'TopComb.CubeComplexes.SquareComplex.cayley_isSimplyConnected' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.cayley_isSimplyConnected

#check @TopComb.CubeComplexes.SquareComplex.isMedianGraph_cayley
/--
info: 'TopComb.CubeComplexes.SquareComplex.isMedianGraph_cayley' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.isMedianGraph_cayley

#check @TopComb.CubeComplexes.SquareComplex.exists_cubeMap_of_finite
/--
info: 'TopComb.CubeComplexes.SquareComplex.exists_cubeMap_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.exists_cubeMap_of_finite

#check @TopComb.CubeComplexes.CommutationRelation
/--
info: 'TopComb.CubeComplexes.CommutationRelation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CommutationRelation

#check @TopComb.CubeComplexes.CommutationRelation.isNonpositivelyCurved
/--
info: 'TopComb.CubeComplexes.CommutationRelation.isNonpositivelyCurved'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CommutationRelation.isNonpositivelyCurved

#check @TopComb.CubeComplexes.CommutationRelation.exists_labels
/--
info: 'TopComb.CubeComplexes.CommutationRelation.exists_labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CommutationRelation.exists_labels

#check @TopComb.CubeComplexes.CommutationRelation.exists_conj_mem_closure
/--
info: 'TopComb.CubeComplexes.CommutationRelation.exists_conj_mem_closure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CommutationRelation.exists_conj_mem_closure

#check @TopComb.CubeComplexes.CommutationRelation.ofWord_eq_iff
/--
info: 'TopComb.CubeComplexes.CommutationRelation.ofWord_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.CommutationRelation.ofWord_eq_iff

#check @TopComb.CubeComplexes.SquareComplex.isMedianGraph_mulCayley
/--
info: 'TopComb.CubeComplexes.SquareComplex.isMedianGraph_mulCayley' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.SquareComplex.isMedianGraph_mulCayley

#check @TopComb.CubeComplexes.RightAngledArtinGroup
/--
info: 'TopComb.CubeComplexes.RightAngledArtinGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.RightAngledArtinGroup

#check @TopComb.CubeComplexes.RightAngledArtinGroup.wordGroupEquiv
/--
info: 'TopComb.CubeComplexes.RightAngledArtinGroup.wordGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.RightAngledArtinGroup.wordGroupEquiv

#check @TopComb.CubeComplexes.RightAngledArtinGroup.isMedianGraph_mulCayley
/--
info: 'TopComb.CubeComplexes.RightAngledArtinGroup.isMedianGraph_mulCayley' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.RightAngledArtinGroup.isMedianGraph_mulCayley

#check @TopComb.CubeComplexes.RightAngledArtinGroup.eq_one_of_isOfFinOrder
/--
info: 'TopComb.CubeComplexes.RightAngledArtinGroup.eq_one_of_isOfFinOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.RightAngledArtinGroup.eq_one_of_isOfFinOrder

#check @TopComb.CubeComplexes.IsRightAngled
/--
info: 'TopComb.CubeComplexes.IsRightAngled' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.IsRightAngled

#check @TopComb.CubeComplexes.coxeterWordGroupEquiv
/--
info: 'TopComb.CubeComplexes.coxeterWordGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.coxeterWordGroupEquiv

#check @TopComb.CubeComplexes.isMedianGraph_mulCayley_coxeter
/--
info: 'TopComb.CubeComplexes.isMedianGraph_mulCayley_coxeter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.isMedianGraph_mulCayley_coxeter

#check @TopComb.CubeComplexes.exists_conj_mem_closure_of_finite
/--
info: 'TopComb.CubeComplexes.exists_conj_mem_closure_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.exists_conj_mem_closure_of_finite

#check @TopComb.CubeComplexes.contractibleSpace_gridComplex
/--
info: 'TopComb.CubeComplexes.contractibleSpace_gridComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.contractibleSpace_gridComplex

#check @TopComb.CubeComplexes.unitSquare_mem_gridComplex
/--
info: 'TopComb.CubeComplexes.unitSquare_mem_gridComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.unitSquare_mem_gridComplex

#check @TopComb.CubeComplexes.not_isMedianGraph_completeGraph
/--
info: 'TopComb.CubeComplexes.not_isMedianGraph_completeGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CubeComplexes.not_isMedianGraph_completeGraph
