import TopComb.Probability.RandomGraph.NewmanFlagPhaseFull

/-! Exact standard-axiom guards for the complete first-phase proof and all new public endpoints. -/

/-- info: 'TopComb.RandomGraph.allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.allCliqueFaces

/-- info: 'TopComb.RandomGraph.mem_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_allCliqueFaces

/-- info: 'TopComb.RandomGraph.allCliqueFaces_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.allCliqueFaces_downward

/-- info: 'TopComb.RandomGraph.mem_induced_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.toNonemptyComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.toNonemptyComplex

/-- info: 'TopComb.RandomGraph.mem_toNonemptyComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_toNonemptyComplex

/-- info: 'TopComb.RandomGraph.toNonemptyComplex_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.toNonemptyComplex_allCliqueFaces

/-- info: 'TopComb.RandomGraph.FreePair.toNonemptyComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FreePair.toNonemptyComplex

/-- info: 'TopComb.RandomGraph.HighCollapses.toNonemptyComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.toNonemptyComplex

/-- info: 'TopComb.RandomGraph.RidgePeelTerminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeelTerminal

/-- info: 'TopComb.RandomGraph.exists_terminal_ridgePeels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_terminal_ridgePeels

/-- info: 'TopComb.RandomGraph.DFace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DFace

/-- info: 'TopComb.RandomGraph.DRidge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DRidge

/-- info: 'TopComb.RandomGraph.dFaceIncident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceIncident

/-- info: 'TopComb.RandomGraph.DFace.toHighFace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DFace.toHighFace

/-- info: 'TopComb.RandomGraph.dFaceDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual

/-- info: 'TopComb.RandomGraph.dFaceDual_adj_iff_card_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_adj_iff_card_inter

/-- info: 'TopComb.RandomGraph.freePair_of_unique_dFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.freePair_of_unique_dFace

/-- info: 'TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces

/-- info: 'TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces_ambient

/-- info: 'TopComb.RandomGraph.dFaceDual_reachable_of_ridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_reachable_of_ridge

/-- info: 'TopComb.RandomGraph.dFaceDual_reachable_inside_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_reachable_inside_face

/-- info: 'TopComb.RandomGraph.exists_dFace_inside_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_dFace_inside_high

/-- info: 'TopComb.RandomGraph.highFaceDFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highFaceDFace

/-- info: 'TopComb.RandomGraph.highFaceDFace_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highFaceDFace_subset

/-- info: 'TopComb.RandomGraph.highFaceDFace_reachable_of_ridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highFaceDFace_reachable_of_ridge

/-- info: 'TopComb.RandomGraph.dFaceDual_reachable_iff_same_strongBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_reachable_iff_same_strongBlock

/-- info: 'TopComb.RandomGraph.mem_strongBlock_iff_dFaceDual_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_strongBlock_iff_dFaceDual_reachable

/-- info: 'TopComb.RandomGraph.blockSupport_eq_dualSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.blockSupport_eq_dualSupport

/-- info: 'TopComb.RandomGraph.toNonemptyComplex_induced_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.toNonemptyComplex_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.RidgePeels.almostHighCollapsible_of_local_dual_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.almostHighCollapsible_of_local_dual_support

/-- info: 'TopComb.RandomGraph.graph_collapses_of_local_dual_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_collapses_of_local_dual_support

/-- info: 'TopComb.RandomGraph.DFace.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DFace.mono

/-- info: 'TopComb.RandomGraph.DFace.corePath_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DFace.corePath_of_reachable

/-- info: 'TopComb.RandomGraph.cliqueReachWithin_of_dualWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin_of_dualWalk

/-- info: 'TopComb.RandomGraph.cliqueReachWithin_iff_dualWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin_iff_dualWalk

/-- info: 'TopComb.RandomGraph.dualLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel

/-- info: 'TopComb.RandomGraph.dualLevel_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_root

/-- info: 'TopComb.RandomGraph.dualLevel_le_iff_cliqueReachWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_le_iff_cliqueReachWithin

/-- info: 'TopComb.RandomGraph.dualLevel_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_compatible

/-- info: 'TopComb.RandomGraph.dualLevel_subset_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_subset_arrived

/-- info: 'TopComb.RandomGraph.RidgePeels.dualSupport_subset_arrived_of_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.dualSupport_subset_arrived_of_localization

/-- info: 'TopComb.RandomGraph.partialCrossFacet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet

/-- info: 'TopComb.RandomGraph.partialCrossFacet_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_nil

/-- info: 'TopComb.RandomGraph.partialCrossFacet_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_cons

/-- info: 'TopComb.RandomGraph.notMem_partialCrossFacet_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.notMem_partialCrossFacet_axis

/-- info: 'TopComb.RandomGraph.partialCrossFacet_update_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_update_of_notMem

/-- info: 'TopComb.RandomGraph.crossCycleList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleList

/-- info: 'TopComb.RandomGraph.bd_crossCycleList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bd_crossCycleList

/-- info: 'TopComb.RandomGraph.crossCycleList_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleList_support

/-- info: 'TopComb.RandomGraph.crossCycleList_coeff_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleList_coeff_unit

/-- info: 'TopComb.RandomGraph.actualCrossCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actualCrossCycle

/-- info: 'TopComb.RandomGraph.partialCrossFacet_finRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_finRange

/-- info: 'TopComb.RandomGraph.bd_actualCrossCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bd_actualCrossCycle

/-- info: 'TopComb.RandomGraph.actualCrossCycle_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actualCrossCycle_support

/-- info: 'TopComb.RandomGraph.actualCrossCycle_coeff_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actualCrossCycle_coeff_unit

/-- info: 'TopComb.RandomGraph.crossFacet_axis_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_axis_sign

/-- info: 'TopComb.RandomGraph.crossFacet_subset_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_subset_range

/-- info: 'TopComb.RandomGraph.crossFacet_update_eq_insert_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_update_eq_insert_erase

/-- info: 'TopComb.RandomGraph.cycle_zero_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cycle_zero_flip

/-- info: 'TopComb.RandomGraph.cycle_eq_zero_of_base_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cycle_eq_zero_of_base_zero

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_base

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_support

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_mem_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_mem_cycles

/-- info: 'TopComb.RandomGraph.crossCycleEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleEvaluation

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_other_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_other_base

/-- info: 'TopComb.RandomGraph.crossCycleLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleLinearEquiv

/-- info: 'TopComb.RandomGraph.crossTopRedHomLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossTopRedHomLinearEquiv

/-- info: 'TopComb.RandomGraph.graphCrossEdgeSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCrossEdgeSets

/-- info: 'TopComb.RandomGraph.terminalCrossCopiesEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.terminalCrossCopiesEquiv

/-- info: 'TopComb.RandomGraph.graph_singularHomology_equiv_crossEdgeSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_singularHomology_equiv_crossEdgeSets

/-- info: 'TopComb.RandomGraph.graphCrossEdgeSets_eq_crossCopies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCrossEdgeSets_eq_crossCopies

/-- info: 'TopComb.RandomGraph.graph_singularHomology_finrank_eq_crossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_singularHomology_finrank_eq_crossCount

/-- info: 'TopComb.RandomGraph.whp_singularHomology_rank_of_whp_almostHighCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_singularHomology_rank_of_whp_almostHighCollapsible

/-- info: 'TopComb.RandomGraph.crossCopy_of_all_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCopy_of_all_facets

/-- info: 'TopComb.RandomGraph.mem_crosspolytopeFacet_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_crosspolytopeFacet_axis

/-- info: 'TopComb.RandomGraph.crossFacet_exists_eq_of_crossEdges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_exists_eq_of_crossEdges_eq

/-- info: 'TopComb.RandomGraph.coe_crossSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.coe_crossSupport

/-- info: 'TopComb.RandomGraph.CrosspolytopeTopFamily.vertexDisjoint_of_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrosspolytopeTopFamily.vertexDisjoint_of_clean

/-- info: 'TopComb.RandomGraph.no_freePair_upper_crossFacet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.no_freePair_upper_crossFacet

/-- info: 'TopComb.RandomGraph.HighCollapses.crossFacets_survive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.crossFacets_survive

/-- info: 'TopComb.RandomGraph.crossFacet_maximal_of_no_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_maximal_of_no_extension

/-- info: 'TopComb.RandomGraph.graph_almostVertexDisjointHighCollapsible_of_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_almostVertexDisjointHighCollapsible_of_clean

/-- info: 'TopComb.RandomGraph.graph_collapses_to_disjoint_crosspolytope_of_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_collapses_to_disjoint_crosspolytope_of_clean

/-- info: 'TopComb.RandomGraph.isFlagFaces_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.isFlagFaces_allCliqueFaces

/-- info: 'TopComb.RandomGraph.isFlagFaces_induced_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.isFlagFaces_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.graphOnSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphOnSupport

/-- info: 'TopComb.RandomGraph.newmanNeighbors_induced_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanNeighbors_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.graphOnSupport_edges_subset_pairsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphOnSupport_edges_subset_pairsIn

/-- info: 'TopComb.RandomGraph.graphOnSupport_edges_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphOnSupport_edges_present

/-- info: 'TopComb.RandomGraph.sum_newmanDegree_induced_allCliqueFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.sum_newmanDegree_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.inducedFaces_inducedFaces_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedFaces_inducedFaces_of_subset

/-- info: 'TopComb.RandomGraph.newmanDegreeDensity_of_no_dense_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanDegreeDensity_of_no_dense_support

/-- info: 'TopComb.RandomGraph.whp_newmanDegreeDensity_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newmanDegreeDensity_critical

/-- info: 'TopComb.RandomGraph.topBoundaries_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.topBoundaries_eq_bot

/-- info: 'TopComb.RandomGraph.free_topRedHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.free_topRedHom

/-- info: 'TopComb.RandomGraph.highCollapseTerminalAbstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highCollapseTerminalAbstract

/-- info: 'TopComb.RandomGraph.homotopyEquiv_of_abstract_collapses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.homotopyEquiv_of_abstract_collapses

/-- info: 'TopComb.RandomGraph.free_topSingularHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.free_topSingularHomology

/-- info: 'TopComb.RandomGraph.graph_free_singularHomology_of_almostHighCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_free_singularHomology_of_almostHighCollapsible

/-- info: 'TopComb.RandomGraph.ArrivalRanks.noBush_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.noBush_cast

/-- info: 'TopComb.RandomGraph.rootBushBad_has_bush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootBushBad_has_bush

/-- info: 'TopComb.RandomGraph.ActualOnlineBushWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ActualOnlineBushWitness

/-- info: 'TopComb.RandomGraph.real_rootBushBad_le_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_rootBushBad_le_of_witness

/-- info: 'TopComb.RandomGraph.FiniteCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.exists_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.exists_cut

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_one

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_lt_iff

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.cell

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.measurableSet_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.measurableSet_cell

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_eq_iff_mem_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_eq_iff_mem_cell

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.real_volume_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.real_volume_cell

/-- info: 'TopComb.RandomGraph.FiniteCountCDF.quantile_le_of_cdf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteCountCDF.quantile_le_of_cdf_le

/-- info: 'TopComb.RandomGraph.conditionalCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.conditionalCountCDF

/-- info: 'TopComb.RandomGraph.real_volume_conditional_cell_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_volume_conditional_cell_mul

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.Path' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.Path

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.pathFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.pathFintype

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.actualPath' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.actualPath

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.pathResult' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.pathResult

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.actualEvent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.actualEvent

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.mem_actualEvent_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.mem_actualEvent_iff

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.FreshAddresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.FreshAddresses

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledEvent

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.mem_sampledEvent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.mem_sampledEvent_iff

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.addressMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.addressMeasure

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_real_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_real_rectangle

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_insert_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.addressMeasure_insert_rectangle

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledEvent_rectangle_and_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledEvent_rectangle_and_law

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath_law

/-- info: 'TopComb.RandomGraph.AddressedRidgeRecord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeRecord

/-- info: 'TopComb.RandomGraph.AddressedRidgeState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeState

/-- info: 'TopComb.RandomGraph.AddressedRidgePolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgePolicy

/-- info: 'TopComb.RandomGraph.ridgeResultCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeResultCount

/-- info: 'TopComb.RandomGraph.ridgeResultCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeResultCount_le

/-- info: 'TopComb.RandomGraph.ridgeResultCount_eval_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeResultCount_eval_test

/-- info: 'TopComb.RandomGraph.AddressedRidgeState.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeState.valid

/-- info: 'TopComb.RandomGraph.AddressedRidgeState.after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedRidgeState.after

/-- info: 'TopComb.RandomGraph.runAddressedRidgeTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeTree

/-- info: 'TopComb.RandomGraph.runAddressedRidgeTree_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeTree_fresh

/-- info: 'TopComb.RandomGraph.runAddressedRidgeTree_poissonBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeTree_poissonBounded

/-- info: 'TopComb.RandomGraph.runAddressedRidgeActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runAddressedRidgeActual

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.eval

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.eval_eq_pathResult' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.eval_eq_pathResult

/-- info: 'TopComb.RandomGraph.pathResult_runAddressedRidgeTree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.pathResult_runAddressedRidgeTree

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.evalDominated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.evalDominated

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.evalDominated_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.evalDominated_iff

/-- info: 'TopComb.RandomGraph.actual_log_count_le_of_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actual_log_count_le_of_dominated

/-- info: 'TopComb.RandomGraph.RidgeAddressScheme' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeAddressScheme

/-- info: 'TopComb.RandomGraph.AddressedBreadthData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedBreadthData

/-- info: 'TopComb.RandomGraph.addressedPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedPending

/-- info: 'TopComb.RandomGraph.AddressedBreadthData.nextPending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedBreadthData.nextPending

/-- info: 'TopComb.RandomGraph.AddressedBreadthData.nextRemaining' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AddressedBreadthData.nextRemaining

/-- info: 'TopComb.RandomGraph.addressedBreadthPolicy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadthPolicy

/-- info: 'TopComb.RandomGraph.addressedBreadthInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadthInitial

/-- info: 'TopComb.RandomGraph.addressedPending_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedPending_actual

/-- info: 'TopComb.RandomGraph.addressedBreadth_choose_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadth_choose_cons

/-- info: 'TopComb.RandomGraph.addressedBreadth_after_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedBreadth_after_actual

/-- info: 'TopComb.RandomGraph.addressedRidge_valid_of_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedRidge_valid_of_actual

/-- info: 'TopComb.RandomGraph.real_addressed_graph_event_le_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_addressed_graph_event_le_regular

/-- info: 'TopComb.RandomGraph.taggedSubtreeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.taggedSubtreeEmbedding

/-- info: 'TopComb.RandomGraph.card_seededSubtreeRoots_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_seededSubtreeRoots_le

/-- info: 'TopComb.RandomGraph.hits_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hits_candidateBatch

/-- info: 'TopComb.RandomGraph.hits_singletonBatch_eq_card_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.hits_singletonBatch_eq_card_filter

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_cast

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_initial

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_new

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors_insert_old

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_insert

/-- info: 'TopComb.RandomGraph.ArrivalRanks.introduce_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.introduce_exists

/-- info: 'TopComb.RandomGraph.ArrivalRanks.test_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.test_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRanks.testList_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.testList_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRanks.runCliqueBreadth_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.runCliqueBreadth_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors_sum_eq_internal_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors_sum_eq_internal_edges

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_add_prescribed_eq_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_add_prescribed_eq_edges

/-- info: 'TopComb.RandomGraph.ArrivalRanks.extraTotal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.extraTotal_eq

/-- info: 'TopComb.RandomGraph.ArrivalRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks

/-- info: 'TopComb.RandomGraph.ArrivalRanks.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.initial

/-- info: 'TopComb.RandomGraph.ArrivalRanks.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.insert

/-- info: 'TopComb.RandomGraph.clique_insert_of_candidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.clique_insert_of_candidate

/-- info: 'TopComb.RandomGraph.ArrivalRanks.test_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.test_exists

/-- info: 'TopComb.RandomGraph.discoveredRidges_card_clique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_card_clique

/-- info: 'TopComb.RandomGraph.ArrivalRanks.testList_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.testList_exists

/-- info: 'TopComb.RandomGraph.arrivalRanks_runCliqueBreadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalRanks_runCliqueBreadth

/-- info: 'TopComb.RandomGraph.bernoulliTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail

/-- info: 'TopComb.RandomGraph.bernoulliTail_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_nonneg

/-- info: 'TopComb.RandomGraph.bernoulliTail_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_le_one

/-- info: 'TopComb.RandomGraph.bernoulliTail_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_succ_le

/-- info: 'TopComb.RandomGraph.bundleSuccessCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccessCount

/-- info: 'TopComb.RandomGraph.real_bundleSuccessCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_bundleSuccessCount_le

/-- info: 'TopComb.RandomGraph.poissonTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail

/-- info: 'TopComb.RandomGraph.poissonTail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_zero

/-- info: 'TopComb.RandomGraph.poissonTail_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_succ_le

/-- info: 'TopComb.RandomGraph.poissonTail_add_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_add_lower

/-- info: 'TopComb.RandomGraph.bernoulliTail_le_poissonTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bernoulliTail_le_poissonTail

/-- info: 'TopComb.RandomGraph.ridgeBundle_disjoint_of_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeBundle_disjoint_of_outside

/-- info: 'TopComb.RandomGraph.rootEdgeSet_disjoint_ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet_disjoint_ridgeBundle

/-- info: 'TopComb.RandomGraph.bundleSuccessCount_ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleSuccessCount_ridgeBundle

/-- info: 'TopComb.RandomGraph.real_ridgeArrivals_le_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_ridgeArrivals_le_poisson

/-- info: 'TopComb.RandomGraph.checkedBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.checkedBlock

/-- info: 'TopComb.RandomGraph.checkedBlock_poissonBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.checkedBlock_poissonBounded

/-- info: 'TopComb.RandomGraph.checkedBlock_freshAddresses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.checkedBlock_freshAddresses

/-- info: 'TopComb.RandomGraph.BundleProgram.Path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.Path

/-- info: 'TopComb.RandomGraph.BundleProgram.pathFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathFintype

/-- info: 'TopComb.RandomGraph.BundleProgram.actualPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.actualPath

/-- info: 'TopComb.RandomGraph.BundleProgram.pathResult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathResult

/-- info: 'TopComb.RandomGraph.BundleProgram.pathTranscript' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathTranscript

/-- info: 'TopComb.RandomGraph.BundleProgram.pathResult_actualPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathResult_actualPath

/-- info: 'TopComb.RandomGraph.BundleProgram.pathTranscript_actualPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathTranscript_actualPath

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_path_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_path_event

/-- info: 'TopComb.RandomGraph.BundleProgram.pathNonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathNonempty

/-- info: 'TopComb.RandomGraph.BundleProgram.pathIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathIndex

/-- info: 'TopComb.RandomGraph.BundleProgram.pathEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.pathEquiv

/-- info: 'TopComb.RandomGraph.BundleProgram.observePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observePath

/-- info: 'TopComb.RandomGraph.BundleProgram.observePath_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observePath_eq_iff

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_observe_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_observe_event

/-- info: 'TopComb.RandomGraph.BundleProgram.observeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeCount

/-- info: 'TopComb.RandomGraph.BundleProgram.observeBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeBlock

/-- info: 'TopComb.RandomGraph.BundleProgram.observeBlock_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeBlock_event

/-- info: 'TopComb.RandomGraph.BundleProgram.observeBlock_event_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.observeBlock_event_empty

/-- info: 'TopComb.RandomGraph.ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeBundle

/-- info: 'TopComb.RandomGraph.mem_bundleSuccess_ridgeBundle_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_bundleSuccess_ridgeBundle_iff

/-- info: 'TopComb.RandomGraph.card_ridgeBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_ridgeBundle

/-- info: 'TopComb.RandomGraph.ridgeBundle_loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeBundle_loopless

/-- info: 'TopComb.RandomGraph.ridgeArrivals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeArrivals

/-- info: 'TopComb.RandomGraph.mem_ridgeArrivals_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_ridgeArrivals_iff

/-- info: 'TopComb.RandomGraph.ridgeArrivals_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeArrivals_disjoint

/-- info: 'TopComb.RandomGraph.CliqueBreadthState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.initial

/-- info: 'TopComb.RandomGraph.discoveredFacets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredFacets

/-- info: 'TopComb.RandomGraph.mem_discoveredFacets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_discoveredFacets_iff

/-- info: 'TopComb.RandomGraph.discoveredRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges

/-- info: 'TopComb.RandomGraph.discoveredRidges_subset_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_subset_arrived

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_subset_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_subset_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.tested_subset_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.tested_subset_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.card_arrived_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.card_arrived_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_initial

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.clique_subset_arrived_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.clique_subset_arrived_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_test

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_subset_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_subset_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.tested_subset_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.tested_subset_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.mem_tested_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.mem_tested_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_testList

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.pending

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_subset_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_subset_round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.covered_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.covered_round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.mem_tested_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.mem_tested_round

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.arrived_round_of_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.arrived_round_of_adjacent

/-- info: 'TopComb.RandomGraph.runCliqueBreadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runCliqueBreadth

/-- info: 'TopComb.RandomGraph.runCliqueBreadth_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runCliqueBreadth_covered

/-- info: 'TopComb.RandomGraph.cliqueReachWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin

/-- info: 'TopComb.RandomGraph.cliqueReachWithin_subset_runCliqueBreadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin_subset_runCliqueBreadth

/-- info: 'TopComb.RandomGraph.candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.candidateBatch

/-- info: 'TopComb.RandomGraph.eval_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_candidateBatch

/-- info: 'TopComb.RandomGraph.eval_candidateBatch_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_candidateBatch_outside

/-- info: 'TopComb.RandomGraph.knownInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal

/-- info: 'TopComb.RandomGraph.mem_knownInternal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_knownInternal_iff

/-- info: 'TopComb.RandomGraph.singletonBatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.singletonBatch

/-- info: 'TopComb.RandomGraph.eval_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_singletonBatch

/-- info: 'TopComb.RandomGraph.introduceCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.introduceCandidates

/-- info: 'TopComb.RandomGraph.knownInternal_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal_insert

/-- info: 'TopComb.RandomGraph.eval_introduceCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_introduceCandidates

/-- info: 'TopComb.RandomGraph.CliqueOracleState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState

/-- info: 'TopComb.RandomGraph.CliqueOracleState.ofActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.ofActual

/-- info: 'TopComb.RandomGraph.discoveredFacets_knownInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredFacets_knownInternal

/-- info: 'TopComb.RandomGraph.discoveredRidges_knownInternal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_knownInternal

/-- info: 'TopComb.RandomGraph.CliqueOracleState.test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.test

/-- info: 'TopComb.RandomGraph.CliqueOracleState.eval_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.eval_test

/-- info: 'TopComb.RandomGraph.CliqueOracleState.testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.testList

/-- info: 'TopComb.RandomGraph.CliqueOracleState.eval_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.eval_testList

/-- info: 'TopComb.RandomGraph.CliqueOracleState.round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.round

/-- info: 'TopComb.RandomGraph.CliqueOracleState.eval_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueOracleState.eval_round

/-- info: 'TopComb.RandomGraph.rootEdgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet

/-- info: 'TopComb.RandomGraph.knownInternal_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal_root

/-- info: 'TopComb.RandomGraph.runCliqueOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.runCliqueOracle

/-- info: 'TopComb.RandomGraph.eval_runCliqueOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_runCliqueOracle

/-- info: 'TopComb.RandomGraph.oracleSeedCap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleSeedCap

/-- info: 'TopComb.RandomGraph.oracleSeedCap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleSeedCap_pos

/-- info: 'TopComb.RandomGraph.finiteOnlineFallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnlineFallback

/-- info: 'TopComb.RandomGraph.finiteOnlineInitial_eq_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnlineInitial_eq_actual

/-- info: 'TopComb.RandomGraph.finiteOnline_good_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_good_reference

/-- info: 'TopComb.RandomGraph.TaggedRidgeAddress' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.TaggedRidgeAddress

/-- info: 'TopComb.RandomGraph.finiteOnlineScheme' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnlineScheme

/-- info: 'TopComb.RandomGraph.finiteOnlineInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnlineInitial

/-- info: 'TopComb.RandomGraph.finiteOnlineInitial_labels_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnlineInitial_labels_actual

/-- info: 'TopComb.RandomGraph.finiteOnline_address_of_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_address_of_word

/-- info: 'TopComb.RandomGraph.finiteOnline_address_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_address_cases

/-- info: 'TopComb.RandomGraph.FiniteOnlineExtra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteOnlineExtra

/-- info: 'TopComb.RandomGraph.FiniteOnlineBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteOnlineBound

/-- info: 'TopComb.RandomGraph.finiteOnlineExtra_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnlineExtra_initial

/-- info: 'TopComb.RandomGraph.finiteOnline_next_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_next_cases

/-- info: 'TopComb.RandomGraph.finiteOnline_extra_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_extra_next

/-- info: 'TopComb.RandomGraph.finiteOnline_raw_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_raw_stable

/-- info: 'TopComb.RandomGraph.finiteOnline_bound_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_bound_back

/-- info: 'TopComb.RandomGraph.finiteOnline_address_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_address_stable

/-- info: 'TopComb.RandomGraph.finiteOnline_address_fresh_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_address_fresh_of_bound

/-- info: 'TopComb.RandomGraph.finiteOnline_count_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteOnline_count_update

/-- info: 'TopComb.RandomGraph.FiniteRidgeAddress' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteRidgeAddress

/-- info: 'TopComb.RandomGraph.finiteRidgeLetter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeLetter

/-- info: 'TopComb.RandomGraph.finiteRidgeLetter_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeLetter_injective

/-- info: 'TopComb.RandomGraph.boundedRidgeLetters' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.boundedRidgeLetters

/-- info: 'TopComb.RandomGraph.boundedRidgeLetters_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.boundedRidgeLetters_length

/-- info: 'TopComb.RandomGraph.finiteRidgeLetter_map_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeLetter_map_bounded

/-- info: 'TopComb.RandomGraph.finiteRidgeDecode' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeDecode

/-- info: 'TopComb.RandomGraph.FiniteRidgeWordBound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FiniteRidgeWordBound

/-- info: 'TopComb.RandomGraph.finiteRidgeDecode_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeDecode_bound

/-- info: 'TopComb.RandomGraph.finiteRidgeDecode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeDecode_injective

/-- info: 'TopComb.RandomGraph.finiteRidgeEncodeBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeEncodeBounded

/-- info: 'TopComb.RandomGraph.finiteRidgeDecode_encodeBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeDecode_encodeBounded

/-- info: 'TopComb.RandomGraph.finiteRidgeEncode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeEncode

/-- info: 'TopComb.RandomGraph.finiteRidgeEncode_eq_some_of_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeEncode_eq_some_of_bound

/-- info: 'TopComb.RandomGraph.finiteRidgeEncode_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeEncode_eq_none_iff

/-- info: 'TopComb.RandomGraph.finiteRidgeEncode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeEncode_decode

/-- info: 'TopComb.RandomGraph.finiteRidgeEncode_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeEncode_eq_some_iff

/-- info: 'TopComb.RandomGraph.finiteRidgePrefixEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgePrefixEmbedding

/-- info: 'TopComb.RandomGraph.finiteRidgeDecode_prefixEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeDecode_prefixEmbedding

/-- info: 'TopComb.RandomGraph.finiteRidgeTaggedPrefixEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.finiteRidgeTaggedPrefixEmbedding

/-- info: 'TopComb.RandomGraph.card_finiteRidgeAddress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_finiteRidgeAddress_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_injective

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_eq_implies_facet_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_eq_implies_facet_eq

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_unique

/-- info: 'TopComb.RandomGraph.RidgeGenealogy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.Seed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.Seed

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_of_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_of_seed

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.followOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.followOne

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.followOne_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.followOne_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.follow

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.follow_append_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.follow_append_single

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_spec

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.path_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.path_injective

/-- info: 'TopComb.RandomGraph.regularAddressList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList

/-- info: 'TopComb.RandomGraph.regularAddressList_length_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList_length_lt

/-- info: 'TopComb.RandomGraph.regularAddressOfList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressOfList

/-- info: 'TopComb.RandomGraph.regularAddressList_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList_ofList

/-- info: 'TopComb.RandomGraph.regularAddressOfList_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressOfList_list

/-- info: 'TopComb.RandomGraph.regularAddressList_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularAddressList_injective

/-- info: 'TopComb.RandomGraph.regularPrefixEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPrefixEmbedding

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.seedOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.seedOf

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.letters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.letters

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.seedOf_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.seedOf_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.letters_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.letters_created

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.address

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.subtreeEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.subtreeEmbedding

/-- info: 'TopComb.RandomGraph.RidgeGenealogy.regular_survival_of_bush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeGenealogy.regular_survival_of_bush

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.initial

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.nextRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.nextRound

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.insertArrival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.insertArrival

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.insertArrival_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.insertArrival_old

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.cast_extraTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.cast_extraTotal

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.cast_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.cast_labels

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.testList_exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.testList_exists_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.runCliqueBreadth_exists_round_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.runCliqueBreadth_exists_round_hits

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.introduce_exists_hits_full

/-- info: 'TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRoundRanks.test_exists_hits_full

/-- info: 'TopComb.RandomGraph.DeferredEvidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence

/-- info: 'TopComb.RandomGraph.DeferredEvidence.event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.event

/-- info: 'TopComb.RandomGraph.DeferredEvidence.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.record

/-- info: 'TopComb.RandomGraph.DeferredEvidence.event_record_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.event_record_true

/-- info: 'TopComb.RandomGraph.DeferredEvidence.event_record_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.event_record_false

/-- info: 'TopComb.RandomGraph.BundlePolicy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundlePolicy

/-- info: 'TopComb.RandomGraph.bundleTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bundleTrace

/-- info: 'TopComb.RandomGraph.decodeEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.decodeEvidence

/-- info: 'TopComb.RandomGraph.length_bundleTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.length_bundleTrace

/-- info: 'TopComb.RandomGraph.mem_decodeEvidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_decodeEvidence_iff

/-- info: 'TopComb.RandomGraph.decodeEvidence_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.decodeEvidence_event

/-- info: 'TopComb.RandomGraph.DeferredEvidence.loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.loopless

/-- info: 'TopComb.RandomGraph.DeferredEvidence.loopless_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.loopless_record

/-- info: 'TopComb.RandomGraph.decodeEvidence_loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.decodeEvidence_loopless

/-- info: 'TopComb.RandomGraph.real_next_bundle_given_trace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_next_bundle_given_trace_le

/-- info: 'TopComb.RandomGraph.onlineBush_regular_survival' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.onlineBush_regular_survival

/-- info: 'TopComb.RandomGraph.actualOnlineBushWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actualOnlineBushWitness

/-- info: 'TopComb.RandomGraph.RidgeWord' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgeWord

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.Valid

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.setIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.setIndex

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.initial

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.initial_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.initial_valid

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.newSeedRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.newSeedRidges

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_old

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_ordinary

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_seed

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_cases

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.fresh_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.fresh_child

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_valid

/-- info: 'TopComb.RandomGraph.ordinaryNewRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewRidges

/-- info: 'TopComb.RandomGraph.ordinaryRidgeMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryRidgeMap

/-- info: 'TopComb.RandomGraph.ordinaryRidgeMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryRidgeMap_injective

/-- info: 'TopComb.RandomGraph.ordinaryRidgeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryRidgeEquiv

/-- info: 'TopComb.RandomGraph.ordinaryNewSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewSlot

/-- info: 'TopComb.RandomGraph.ordinaryNewSlot_group_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewSlot_group_lt

/-- info: 'TopComb.RandomGraph.ordinaryNewRidges_disjoint_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewRidges_disjoint_old

/-- info: 'TopComb.RandomGraph.ordinaryNewRidges_subset_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewRidges_subset_new

/-- info: 'TopComb.RandomGraph.discoveredRidges_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.discoveredRidges_mono

/-- info: 'TopComb.RandomGraph.completeActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual

/-- info: 'TopComb.RandomGraph.completeActual_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual_valid

/-- info: 'TopComb.RandomGraph.OnlineCountLabels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.initial

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.completeFromOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.completeFromOracle

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.completeActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.completeActual

/-- info: 'TopComb.RandomGraph.OnlineCountLabels.completeFromOracle_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineCountLabels.completeFromOracle_eq

/-- info: 'TopComb.RandomGraph.parentAxisIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.parentAxisIndex

/-- info: 'TopComb.RandomGraph.parentAxisIndex_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.parentAxisIndex_congr

/-- info: 'TopComb.RandomGraph.ordinaryNewSlot_apply_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ordinaryNewSlot_apply_map

/-- info: 'TopComb.RandomGraph.completeActual_old_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual_old_label

/-- info: 'TopComb.RandomGraph.completeActual_child_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeActual_child_label

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryFacet_mem_discovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryFacet_mem_discovered

/-- info: 'TopComb.RandomGraph.ArrivalRanks.parent_mem_discoveredRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.parent_mem_discoveredRidges

/-- info: 'TopComb.RandomGraph.ArrivalRanks.created_mem_discoveredRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.created_mem_discoveredRidges

/-- info: 'TopComb.RandomGraph.ArrivalAddressAgreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalAddressAgreement

/-- info: 'TopComb.RandomGraph.arrivalAddressAgreement_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalAddressAgreement_initial

/-- info: 'TopComb.RandomGraph.arrivalAddressAgreement_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalAddressAgreement_test

/-- info: 'TopComb.RandomGraph.ArrivalAddressAgreement.ordinary_has_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalAddressAgreement.ordinary_has_address

/-- info: 'TopComb.RandomGraph.ArrivalAddressAgreement.created_not_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalAddressAgreement.created_not_seed

/-- info: 'TopComb.RandomGraph.arrivalAddress_seed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.arrivalAddress_seed_bound

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.SeedComplete' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.SeedComplete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.initial_seedComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.initial_seedComplete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_seedComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_seedComplete

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.seed_count_le_card_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.seed_count_le_card_of_cover

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_length_bound

/-- info: 'TopComb.RandomGraph.OnlineRidgeLabels.complete_group_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineRidgeLabels.complete_group_bound

/-- info: 'TopComb.RandomGraph.completeFromOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeFromOracle

/-- info: 'TopComb.RandomGraph.actual_test_arrivals_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actual_test_arrivals_sdiff

/-- info: 'TopComb.RandomGraph.completeFromOracle_eq_completeActual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.completeFromOracle_eq_completeActual

/-- info: 'TopComb.RandomGraph.seedRidge_mem_markRidges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.seedRidge_mem_markRidges

/-- info: 'TopComb.RandomGraph.seed_count_le_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.seed_count_le_marks

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.initial

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.Prepared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.Prepared

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.prepare

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.referenceNext_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.referenceNext_joint

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_joint

/-- info: 'TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_initial_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.OnlineReferenceJoint.referenceRun_initial_joint

/-- info: 'TopComb.RandomGraph.markedTests_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_candidateBatch

/-- info: 'TopComb.RandomGraph.markedTests_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_singletonBatch

/-- info: 'TopComb.RandomGraph.markedTests_introduceCandidates_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_introduceCandidates_le

/-- info: 'TopComb.RandomGraph.markedTests_test_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_test_le

/-- info: 'TopComb.RandomGraph.markedTests_testList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_testList_le

/-- info: 'TopComb.RandomGraph.markedTests_round_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_round_le

/-- info: 'TopComb.RandomGraph.markedTests_runCliqueOracle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.markedTests_runCliqueOracle_le

/-- info: 'TopComb.RandomGraph.real_root_marked_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_root_marked_hits_le

/-- info: 'TopComb.RandomGraph.BundleProgram.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.forced

/-- info: 'TopComb.RandomGraph.BundleProgram.forced_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.forced_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_present

/-- info: 'TopComb.RandomGraph.BundleProgram.forced_subset_edgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.forced_subset_edgeSet

/-- info: 'TopComb.RandomGraph.forced_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.forced_candidateBatch

/-- info: 'TopComb.RandomGraph.forced_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.forced_singletonBatch

/-- info: 'TopComb.RandomGraph.eval_introduceCandidates_eq_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eval_introduceCandidates_eq_forced

/-- info: 'TopComb.RandomGraph.recordTranscript_test_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.recordTranscript_test_present

/-- info: 'TopComb.RandomGraph.BundleProgram.traceValid_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.traceValid_bind

/-- info: 'TopComb.RandomGraph.rootEdgeSet_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet_mem_iff

/-- info: 'TopComb.RandomGraph.rootEdgeSet_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEdgeSet_mono

/-- info: 'TopComb.RandomGraph.knownInternal_subset_rootEdgeSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.knownInternal_subset_rootEdgeSet

/-- info: 'TopComb.RandomGraph.traceValid_candidateBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_candidateBatch

/-- info: 'TopComb.RandomGraph.traceValid_singletonBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_singletonBatch

/-- info: 'TopComb.RandomGraph.PartialPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PartialPositive

/-- info: 'TopComb.RandomGraph.PartialPositive.singleton_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PartialPositive.singleton_fresh

/-- info: 'TopComb.RandomGraph.PartialPositive.after_singletons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.PartialPositive.after_singletons

/-- info: 'TopComb.RandomGraph.traceValid_introduceCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_introduceCandidates

/-- info: 'TopComb.RandomGraph.traceValid_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_test

/-- info: 'TopComb.RandomGraph.traceValid_testList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_testList

/-- info: 'TopComb.RandomGraph.traceValid_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_round

/-- info: 'TopComb.RandomGraph.rootEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEvidence

/-- info: 'TopComb.RandomGraph.rootEvidence_loopless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootEvidence_loopless

/-- info: 'TopComb.RandomGraph.mem_rootEvidence_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_rootEvidence_iff

/-- info: 'TopComb.RandomGraph.traceValid_runCliqueOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.traceValid_runCliqueOracle

/-- info: 'TopComb.RandomGraph.CofaceCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CofaceCap

/-- info: 'TopComb.RandomGraph.ridgeArrivals_subset_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ridgeArrivals_subset_all

/-- info: 'TopComb.RandomGraph.CliqueBreadthState.card_arrived_testList_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CliqueBreadthState.card_arrived_testList_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.card_discoveredFacets_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.card_discoveredFacets_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.card_discoveredRidges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.card_discoveredRidges_le

/-- info: 'TopComb.RandomGraph.card_arrived_round_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_arrived_round_le

/-- info: 'TopComb.RandomGraph.oracleGrowth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleGrowth

/-- info: 'TopComb.RandomGraph.oracleGrowth_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleGrowth_mono

/-- info: 'TopComb.RandomGraph.card_arrived_run_le_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_arrived_run_le_growth

/-- info: 'TopComb.RandomGraph.exists_first_bad_round_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_first_bad_round_bounded

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinary

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_mem

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_not_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_not_root

/-- info: 'TopComb.RandomGraph.ArrivalRanks.val_eq_insert_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.val_eq_insert_latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.rank_latest_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.rank_latest_pos

/-- info: 'TopComb.RandomGraph.ArrivalRanks.mem_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.mem_latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.rank_le_latest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.rank_le_latest

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_eq_of_rank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_eq_of_rank_eq

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_not_mem_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_not_mem_parent

/-- info: 'TopComb.RandomGraph.ArrivalRanks.parentEnum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.parentEnum

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualParent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualParent

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualCreated_incident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualCreated_incident

/-- info: 'TopComb.RandomGraph.ArrivalRanks.latest_mem_actualCreated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.latest_mem_actualCreated

/-- info: 'TopComb.RandomGraph.ArrivalRanks.actualParent_eq_created_of_incident' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.actualParent_eq_created_of_incident

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryParent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryParent

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryCreated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryCreated

/-- info: 'TopComb.RandomGraph.ArrivalRanks.hasOrdinaryChildren' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.hasOrdinaryChildren

/-- info: 'TopComb.RandomGraph.ArrivalRanks.olderNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.olderNeighbors

/-- info: 'TopComb.RandomGraph.ArrivalRanks.parent_subset_olderNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.parent_subset_olderNeighbors

/-- info: 'TopComb.RandomGraph.ArrivalRanks.marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.marks

/-- info: 'TopComb.RandomGraph.ArrivalRanks.mem_marks_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.mem_marks_representative

/-- info: 'TopComb.RandomGraph.ArrivalRanks.card_marks_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.card_marks_le

/-- info: 'TopComb.RandomGraph.ArrivalRanks.ordinaryOffMarks_of_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ArrivalRanks.ordinaryOffMarks_of_arrived

/-- info: 'TopComb.RandomGraph.count_quantile_le_of_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.count_quantile_le_of_tail_bound

/-- info: 'TopComb.RandomGraph.cappedPoissonOutcome' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cappedPoissonOutcome

/-- info: 'TopComb.RandomGraph.poissonCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonCountCDF

/-- info: 'TopComb.RandomGraph.poissonCountCDF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonCountCDF_eq

/-- info: 'TopComb.RandomGraph.one_sub_poissonCountCDF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.one_sub_poissonCountCDF

/-- info: 'TopComb.RandomGraph.count_quantile_le_poisson_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.count_quantile_le_poisson_of_tail

/-- info: 'TopComb.RandomGraph.poisson_quantile_cell_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_quantile_cell_law

/-- info: 'TopComb.RandomGraph.poisson_address_joint_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_joint_law

/-- info: 'TopComb.RandomGraph.real_finite_fiber_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_finite_fiber_sum

/-- info: 'TopComb.RandomGraph.poissonAddressMeasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonAddressMeasure

/-- info: 'TopComb.RandomGraph.capped_poisson_address_joint_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.capped_poisson_address_joint_law

/-- info: 'TopComb.RandomGraph.capped_poisson_address_event_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.capped_poisson_address_event_law

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.PoissonBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.PoissonBounded

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.PathDominated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.PathDominated

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath_dominated_of_positive_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath_dominated_of_positive_path

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_positive

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.ae_sampledPath_dominated

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.sampledPath_event_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.sampledPath_event_law

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.real_event_le_poisson_address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.real_event_le_poisson_address

/-- info: 'TopComb.RandomGraph.DeferredEvidence.real_record_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredEvidence.real_record_add

/-- info: 'TopComb.RandomGraph.BundleProgram.real_marked_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.real_marked_hits_le

/-- info: 'TopComb.RandomGraph.BundleProgram.RequestValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.RequestValid

/-- info: 'TopComb.RandomGraph.BundleProgram.TraceValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.TraceValid

/-- info: 'TopComb.RandomGraph.BundleProgram.markedTests' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.markedTests

/-- info: 'TopComb.RandomGraph.BundleProgram.markedTests_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.markedTests_append

/-- info: 'TopComb.RandomGraph.BundleProgram.transcript_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.transcript_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_append

/-- info: 'TopComb.RandomGraph.BundleProgram.traceValid_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.traceValid_append

/-- info: 'TopComb.RandomGraph.BundleProgram.prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.prune

/-- info: 'TopComb.RandomGraph.BundleProgram.admissible_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.admissible_prune

/-- info: 'TopComb.RandomGraph.BundleProgram.hits_prune_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.hits_prune_eq

/-- info: 'TopComb.RandomGraph.BundleProgram.real_valid_marked_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.real_valid_marked_hits_le

/-- info: 'TopComb.RandomGraph.DeferredRequest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DeferredRequest

/-- info: 'TopComb.RandomGraph.BundleProgram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram

/-- info: 'TopComb.RandomGraph.BundleProgram.bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.bind

/-- info: 'TopComb.RandomGraph.BundleProgram.query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.query

/-- info: 'TopComb.RandomGraph.BundleProgram.eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.eval

/-- info: 'TopComb.RandomGraph.BundleProgram.hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.hits

/-- info: 'TopComb.RandomGraph.BundleProgram.transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.transcript

/-- info: 'TopComb.RandomGraph.BundleProgram.eval_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.eval_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.eval_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.eval_query

/-- info: 'TopComb.RandomGraph.BundleProgram.hits_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.hits_bind

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript

/-- info: 'TopComb.RandomGraph.BundleProgram.mem_recordTranscript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.mem_recordTranscript_iff

/-- info: 'TopComb.RandomGraph.BundleProgram.transcript_eq_of_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.transcript_eq_of_answers

/-- info: 'TopComb.RandomGraph.BundleProgram.answers_of_transcript' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.answers_of_transcript

/-- info: 'TopComb.RandomGraph.BundleProgram.recordTranscript_event_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.recordTranscript_event_actual

/-- info: 'TopComb.RandomGraph.BundleProgram.Admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.BundleProgram.Admissible

/-- info: 'TopComb.RandomGraph.ReferenceCountLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ReferenceCountLog

/-- info: 'TopComb.RandomGraph.referenceRun_countLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceRun_countLog

/-- info: 'TopComb.RandomGraph.reference_counts_le_of_dominated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.reference_counts_le_of_dominated

/-- info: 'TopComb.RandomGraph.UnavailableTested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.UnavailableTested

/-- info: 'TopComb.RandomGraph.referenceBound_of_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceBound_of_final

/-- info: 'TopComb.RandomGraph.referenceNext_tested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceNext_tested

/-- info: 'TopComb.RandomGraph.referenceAddressOK_of_finalBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceAddressOK_of_finalBound

/-- info: 'TopComb.RandomGraph.referenceRun_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceRun_invariant

/-- info: 'TopComb.RandomGraph.reference_discoveredFacets_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.reference_discoveredFacets_mono

/-- info: 'TopComb.RandomGraph.reference_discoveredRidges_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.reference_discoveredRidges_mono

/-- info: 'TopComb.RandomGraph.ReferenceReached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ReferenceReached

/-- info: 'TopComb.RandomGraph.referenceReached_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceReached_initial

/-- info: 'TopComb.RandomGraph.ReferenceReached.nextPending_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ReferenceReached.nextPending_reached

/-- info: 'TopComb.RandomGraph.referenceNext_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceNext_reached

/-- info: 'TopComb.RandomGraph.RefState' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RefState

/-- info: 'TopComb.RandomGraph.referenceNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceNext

/-- info: 'TopComb.RandomGraph.referenceRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceRun

/-- info: 'TopComb.RandomGraph.ReferenceValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ReferenceValid

/-- info: 'TopComb.RandomGraph.referenceValid_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceValid_initial

/-- info: 'TopComb.RandomGraph.ReferenceValid.nextPending_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ReferenceValid.nextPending_valid

/-- info: 'TopComb.RandomGraph.referenceNext_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceNext_valid

/-- info: 'TopComb.RandomGraph.roundsFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.roundsFrom

/-- info: 'TopComb.RandomGraph.roundsFrom_succ_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.roundsFrom_succ_first

/-- info: 'TopComb.RandomGraph.roundsFrom_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.roundsFrom_initial

/-- info: 'TopComb.RandomGraph.referenceExpected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceExpected

/-- info: 'TopComb.RandomGraph.referenceNext_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceNext_expected

/-- info: 'TopComb.RandomGraph.referenceExpected_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceExpected_of_none

/-- info: 'TopComb.RandomGraph.referencePotential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referencePotential

/-- info: 'TopComb.RandomGraph.referenceNext_potential_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceNext_potential_lt

/-- info: 'TopComb.RandomGraph.referenceRun_breadth_eq_expected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceRun_breadth_eq_expected

/-- info: 'TopComb.RandomGraph.referenceRun_initial_breadth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceRun_initial_breadth

/-- info: 'TopComb.RandomGraph.referenceAddressOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.referenceAddressOK

/-- info: 'TopComb.RandomGraph.addressedActual_eq_referenceRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.addressedActual_eq_referenceRun

/-- info: 'TopComb.RandomGraph.poisson_address_curry_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_curry_map

/-- info: 'TopComb.RandomGraph.poisson_address_block_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_block_rectangle

/-- info: 'TopComb.RandomGraph.poisson_address_option_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_option_map

/-- info: 'TopComb.RandomGraph.RegularPoissonAddress' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RegularPoissonAddress

/-- info: 'TopComb.RandomGraph.regularPoissonAddressFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonAddressFintype

/-- info: 'TopComb.RandomGraph.regularPoissonSurvives' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonSurvives

/-- info: 'TopComb.RandomGraph.regularPoissonSurvives_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonSurvives_mono

/-- info: 'TopComb.RandomGraph.regularPoissonProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb

/-- info: 'TopComb.RandomGraph.regularPoissonProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_nonneg

/-- info: 'TopComb.RandomGraph.regularPoissonProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_le_one

/-- info: 'TopComb.RandomGraph.regularPoissonProb_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_zero

/-- info: 'TopComb.RandomGraph.real_regular_group_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_regular_group_success

/-- info: 'TopComb.RandomGraph.regularFailureAtCount' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularFailureAtCount

/-- info: 'TopComb.RandomGraph.card_eligible_groups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_eligible_groups

/-- info: 'TopComb.RandomGraph.real_regular_failure_at_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_regular_failure_at_count

/-- info: 'TopComb.RandomGraph.uncapped_failure_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.uncapped_failure_weight_le

/-- info: 'TopComb.RandomGraph.regularPoissonProb_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_succ_le

/-- info: 'TopComb.RandomGraph.regularPoissonProb_le_peeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularPoissonProb_le_peeling

/-- info: 'TopComb.RandomGraph.poisson_address_restrict_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poisson_address_restrict_map

/-- info: 'TopComb.RandomGraph.real_regular_survival_subarray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_regular_survival_subarray

/-- info: 'TopComb.RandomGraph.regularChildEmbedding' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularChildEmbedding

/-- info: 'TopComb.RandomGraph.real_any_regular_survival_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_any_regular_survival_le

/-- info: 'TopComb.RandomGraph.real_any_regular_survival_double_exponential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_any_regular_survival_double_exponential

/-- info: 'TopComb.RandomGraph.card_regularPoissonAddress_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_regularPoissonAddress_zero

/-- info: 'TopComb.RandomGraph.card_regularPoissonAddress_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_regularPoissonAddress_succ

/-- info: 'TopComb.RandomGraph.card_regularPoissonAddress_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.card_regularPoissonAddress_le

/-- info: 'TopComb.RandomGraph.regularDescendantEmbedding' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.regularDescendantEmbedding

/-- info: 'TopComb.RandomGraph.AdaptiveCountTree.real_event_le_regular_poisson_peeling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.AdaptiveCountTree.real_event_le_regular_poisson_peeling

/-- info: 'TopComb.RandomGraph.newmanVertexLink_mem_iff_face_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertexLink_mem_iff_face_neighbors

/-- info: 'TopComb.RandomGraph.newman_outside_exists_of_other_coface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_outside_exists_of_other_coface

/-- info: 'TopComb.RandomGraph.newman_common_outside_of_no_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_common_outside_of_no_exposed

/-- info: 'TopComb.RandomGraph.newman_crossVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_crossVertices

/-- info: 'TopComb.RandomGraph.newman_crossNeighbor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_crossNeighbor_iff

/-- info: 'TopComb.RandomGraph.newman_crossDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_crossDegree

/-- info: 'TopComb.RandomGraph.newman_linkNeighbors_eq_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_linkNeighbors_eq_inter

/-- info: 'TopComb.RandomGraph.newmanOutsideNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanOutsideNeighbors

/-- info: 'TopComb.RandomGraph.newmanOutsideNeighbors_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanOutsideNeighbors_card

/-- info: 'TopComb.RandomGraph.CrossVertex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossVertex

/-- info: 'TopComb.RandomGraph.newmanCrossGraph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanCrossGraph

/-- info: 'TopComb.RandomGraph.crossSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossSupport

/-- info: 'TopComb.RandomGraph.crossEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdges

/-- info: 'TopComb.RandomGraph.CrossCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossCopy

/-- info: 'TopComb.RandomGraph.crossSupport_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossSupport_card

/-- info: 'TopComb.RandomGraph.newmanCrossGraph_adj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanCrossGraph_adj

/-- info: 'TopComb.RandomGraph.mem_crossEdges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_crossEdges_iff

/-- info: 'TopComb.RandomGraph.crossEdges_subset_pairsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdges_subset_pairsIn

/-- info: 'TopComb.RandomGraph.antipodal_not_mem_crossEdges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.antipodal_not_mem_crossEdges

/-- info: 'TopComb.RandomGraph.antipodalPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.antipodalPairs

/-- info: 'TopComb.RandomGraph.antipodalPairs_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.antipodalPairs_card

/-- info: 'TopComb.RandomGraph.newmanCrossGraph_edgeFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanCrossGraph_edgeFinset

/-- info: 'TopComb.RandomGraph.newmanCrossGraph_card_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanCrossGraph_card_edges

/-- info: 'TopComb.RandomGraph.crossEdges_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdges_card

/-- info: 'TopComb.RandomGraph.exists_antipodal_pair_of_large_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_antipodal_pair_of_large_subset

/-- info: 'TopComb.RandomGraph.crossEdges_strict_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdges_strict_subset

/-- info: 'TopComb.RandomGraph.whp_small_support_density_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_small_support_density_critical

/-- info: 'TopComb.RandomGraph.cross_overlap_surplus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cross_overlap_surplus

/-- info: 'TopComb.RandomGraph.cross_disjoint_of_small_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cross_disjoint_of_small_density

/-- info: 'TopComb.RandomGraph.cross_induced_of_small_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cross_induced_of_small_density

/-- info: 'TopComb.RandomGraph.crossFacetStar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacetStar

/-- info: 'TopComb.RandomGraph.crossFacetStar_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacetStar_card

/-- info: 'TopComb.RandomGraph.crossFacetStar_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacetStar_disjoint

/-- info: 'TopComb.RandomGraph.crossFacetStar_subset_pairsIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacetStar_subset_pairsIn

/-- info: 'TopComb.RandomGraph.cross_no_outside_extension_of_small_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cross_no_outside_extension_of_small_density

/-- info: 'TopComb.RandomGraph.crossCopy_facet_isClique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCopy_facet_isClique

/-- info: 'TopComb.RandomGraph.cross_facet_maximal_of_small_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cross_facet_maximal_of_small_density

/-- info: 'TopComb.RandomGraph.whp_cross_copies_clean_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_cross_copies_clean_critical

/-- info: 'TopComb.RandomGraph.crossSupport_eq_of_crossEdges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossSupport_eq_of_crossEdges_eq

/-- info: 'TopComb.RandomGraph.labelledCrossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.labelledCrossCount

/-- info: 'TopComb.RandomGraph.labelledCrossCount_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.labelledCrossCount_eq_card

/-- info: 'TopComb.RandomGraph.integral_labelledCrossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.integral_labelledCrossCount

/-- info: 'TopComb.RandomGraph.tendsto_integral_labelledCrossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_integral_labelledCrossCount

/-- info: 'TopComb.RandomGraph.mk_mem_crossEdges_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mk_mem_crossEdges_pair

/-- info: 'TopComb.RandomGraph.signedAxisPerm' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.signedAxisPerm

/-- info: 'TopComb.RandomGraph.signedAxisPerm_preserves' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.signedAxisPerm_preserves

/-- info: 'TopComb.RandomGraph.crossEdges_signed_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdges_signed_reindex

/-- info: 'TopComb.RandomGraph.crossAutCount' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossAutCount

/-- info: 'TopComb.RandomGraph.crossAutCount_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossAutCount_pos

/-- info: 'TopComb.RandomGraph.crossEdgesFiberEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdgesFiberEquiv

/-- info: 'TopComb.RandomGraph.crossEdges_fiber_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossEdges_fiber_card

/-- info: 'TopComb.RandomGraph.crossCopies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCopies

/-- info: 'TopComb.RandomGraph.crossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCount

/-- info: 'TopComb.RandomGraph.labelledCrossCount_eq_aut_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.labelledCrossCount_eq_aut_mul

/-- info: 'TopComb.RandomGraph.integral_crossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.integral_crossCount

/-- info: 'TopComb.RandomGraph.crossPoissonMean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossPoissonMean

/-- info: 'TopComb.RandomGraph.tendsto_integral_crossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_integral_crossCount

/-- info: 'TopComb.RandomGraph.crossCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCandidates

/-- info: 'TopComb.RandomGraph.mem_crossCandidates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_crossCandidates_iff

/-- info: 'TopComb.RandomGraph.mem_crossCopies_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_crossCopies_iff

/-- info: 'TopComb.RandomGraph.graphEventCount_crossCandidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_crossCandidates

/-- info: 'TopComb.RandomGraph.crossCandidates_nondiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCandidates_nondiag

/-- info: 'TopComb.RandomGraph.evMean_crossCandidates_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.evMean_crossCandidates_eq_integral

/-- info: 'TopComb.RandomGraph.crossBadOverlapSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossBadOverlapSum

/-- info: 'TopComb.RandomGraph.cross_bad_pair_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cross_bad_pair_support

/-- info: 'TopComb.RandomGraph.crossBadOverlapSum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossBadOverlapSum_le

/-- info: 'TopComb.RandomGraph.tendsto_crossBadOverlapSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_crossBadOverlapSum_zero

/-- info: 'TopComb.RandomGraph.crossDependencyError_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossDependencyError_le

/-- info: 'TopComb.RandomGraph.tendsto_crossDependencyError_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_crossDependencyError_zero

/-- info: 'TopComb.RandomGraph.tendsto_crossCount_poisson_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_crossCount_poisson_mass

/-- info: 'TopComb.RandomGraph.crossPoissonMean_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossPoissonMean_nonneg

/-- info: 'TopComb.RandomGraph.tendsto_crossCount_poissonMeasure_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_crossCount_poissonMeasure_mass

/-- info: 'TopComb.RandomGraph.NewmanDegreeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanDegreeDensity

/-- info: 'TopComb.RandomGraph.newmanNeighbors_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanNeighbors_symm

/-- info: 'TopComb.RandomGraph.inducedFaces_newmanVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.inducedFaces_newmanVertices

/-- info: 'TopComb.RandomGraph.newmanDegree_sum_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanDegree_sum_lower

/-- info: 'TopComb.RandomGraph.not_newmanDegreeDensity_of_min_and_high_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.not_newmanDegreeDensity_of_min_and_high_neighbor

/-- info: 'TopComb.RandomGraph.newmanVertices_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertices_induced

/-- info: 'TopComb.RandomGraph.newmanNeighbors_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanNeighbors_induced

/-- info: 'TopComb.RandomGraph.NewmanDegreeDensity.induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanDegreeDensity.induced

/-- info: 'TopComb.RandomGraph.HighCollapses.union_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.union_separated

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_union_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_union_cross

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_of_exposed_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_of_exposed_link

/-- info: 'TopComb.RandomGraph.criticalEdgeProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.criticalEdgeProb

/-- info: 'TopComb.RandomGraph.Subpower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Subpower

/-- info: 'TopComb.RandomGraph.criticalEdgeProb_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.criticalEdgeProb_coe

/-- info: 'TopComb.RandomGraph.criticalEdgeProb_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.criticalEdgeProb_factor

/-- info: 'TopComb.RandomGraph.criticalEdgeProb_pow_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.criticalEdgeProb_pow_dimension

/-- info: 'TopComb.RandomGraph.criticalEdgeProb_monomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.criticalEdgeProb_monomial_eq

/-- info: 'TopComb.RandomGraph.tendsto_subpower_mul_critical_monomial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_subpower_mul_critical_monomial

/-- info: 'TopComb.RandomGraph.tendsto_critical_monomial_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_critical_monomial_zero

/-- info: 'TopComb.RandomGraph.tendsto_critical_monomial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_critical_monomial_eq

/-- info: 'TopComb.RandomGraph.whp_no_dense_support_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_no_dense_support_critical

/-- info: 'TopComb.RandomGraph.Subpower.of_le_exp_loglog_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Subpower.of_le_exp_loglog_sq

/-- info: 'TopComb.RandomGraph.rationalDensityThreshold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rationalDensityThreshold

/-- info: 'TopComb.RandomGraph.rationalDensityThreshold_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rationalDensityThreshold_spec

/-- info: 'TopComb.RandomGraph.rationalDensityThreshold_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rationalDensityThreshold_le

/-- info: 'TopComb.RandomGraph.whp_no_dense_support_rational_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_no_dense_support_rational_critical

/-- info: 'TopComb.RandomGraph.whp_newman_first_phase_of_onlineWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_of_onlineWitness

/-- info: 'TopComb.RandomGraph.whp_newman_first_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase

/-- info: 'TopComb.RandomGraph.whp_newman_first_phase_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_disjoint

/-- info: 'TopComb.RandomGraph.whp_newman_first_phase_integral_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_integral_rank

/-- info: 'TopComb.RandomGraph.tendsto_newman_first_phase_integral_rank_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_newman_first_phase_integral_rank_poisson

/-- info: 'TopComb.RandomGraph.RootBushBad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RootBushBad

/-- info: 'TopComb.RandomGraph.real_any_rootBushBad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_any_rootBushBad_le

/-- info: 'TopComb.RandomGraph.oracleRoundCap_mark_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleRoundCap_mark_capacity

/-- info: 'TopComb.RandomGraph.whp_almostHighCollapsible_of_rootBushBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_almostHighCollapsible_of_rootBushBound

/-- info: 'TopComb.RandomGraph.whp_collapse_to_disjoint_crosspolytope_of_almost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_collapse_to_disjoint_crosspolytope_of_almost

/-- info: 'TopComb.RandomGraph.flagTopIntegralRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.flagTopIntegralRank

/-- info: 'TopComb.RandomGraph.tendsto_flagTopIntegralRank_poisson_of_almost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_flagTopIntegralRank_poisson_of_almost

/-- info: 'TopComb.RandomGraph.DownwardFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DownwardFaces

/-- info: 'TopComb.RandomGraph.newmanFlagClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanFlagClosure

/-- info: 'TopComb.RandomGraph.mem_newmanFlagClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_newmanFlagClosure

/-- info: 'TopComb.RandomGraph.IsFlagFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.IsFlagFaces

/-- info: 'TopComb.RandomGraph.newmanFlagClosure_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanFlagClosure_downward

/-- info: 'TopComb.RandomGraph.subset_newmanFlagClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subset_newmanFlagClosure

/-- info: 'TopComb.RandomGraph.newmanFlagClosure_mem_iff_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanFlagClosure_mem_iff_of_card_le

/-- info: 'TopComb.RandomGraph.newmanFlagClosure_subset_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanFlagClosure_subset_flag

/-- info: 'TopComb.RandomGraph.newmanComponentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanComponentPart

/-- info: 'TopComb.RandomGraph.mem_newmanComponentPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_newmanComponentPart

/-- info: 'TopComb.RandomGraph.newmanComponentPart_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanComponentPart_downward

/-- info: 'TopComb.RandomGraph.newmanComponentPart_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanComponentPart_subset

/-- info: 'TopComb.RandomGraph.ComponentBlock.subset_newmanFlagClosure_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.subset_newmanFlagClosure_part

/-- info: 'TopComb.RandomGraph.ComponentBlock.mem_of_newmanFlagClosure_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.mem_of_newmanFlagClosure_part

/-- info: 'TopComb.RandomGraph.ComponentBlock.newmanFlagClosure_part_high_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.newmanFlagClosure_part_high_iff

/-- info: 'TopComb.RandomGraph.NewmanStarIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanStarIn

/-- info: 'TopComb.RandomGraph.ComponentBlock.newmanStarIn_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.ComponentBlock.newmanStarIn_part

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_of_newmanFlagClosure_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_of_newmanFlagClosure_components

/-- info: 'TopComb.RandomGraph.newmanVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertices

/-- info: 'TopComb.RandomGraph.mem_newmanVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_newmanVertices

/-- info: 'TopComb.RandomGraph.face_subset_newmanVertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.face_subset_newmanVertices

/-- info: 'TopComb.RandomGraph.newmanNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanNeighbors

/-- info: 'TopComb.RandomGraph.mem_newmanNeighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_newmanNeighbors

/-- info: 'TopComb.RandomGraph.newmanDegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanDegree

/-- info: 'TopComb.RandomGraph.newmanVertices_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertices_link

/-- info: 'TopComb.RandomGraph.newmanVertices_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertices_delete

/-- info: 'TopComb.RandomGraph.newmanNeighbors_subset_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanNeighbors_subset_erase

/-- info: 'TopComb.RandomGraph.newmanDegree_eq_linkCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanDegree_eq_linkCard

/-- info: 'TopComb.RandomGraph.IsFlagFaces.induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.IsFlagFaces.induced

/-- info: 'TopComb.RandomGraph.IsFlagFaces.vertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.IsFlagFaces.vertexLink

/-- info: 'TopComb.RandomGraph.NewmanConeAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanConeAt

/-- info: 'TopComb.RandomGraph.coneAt_of_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.coneAt_of_universal

/-- info: 'TopComb.RandomGraph.NewmanConeAt.erasePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanConeAt.erasePair

/-- info: 'TopComb.RandomGraph.highCollapsible_of_coneAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highCollapsible_of_coneAt

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_of_newmanDegreeDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_of_newmanDegreeDensity

/-- info: 'TopComb.RandomGraph.rootFallback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.rootFallback

/-- info: 'TopComb.RandomGraph.NoDeepOrdinaryBush' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NoDeepOrdinaryBush

/-- info: 'TopComb.RandomGraph.terminal_dualSupport_subset_arrived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.terminal_dualSupport_subset_arrived

/-- info: 'TopComb.RandomGraph.graph_almostHighCollapsible_of_exploration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_almostHighCollapsible_of_exploration

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_of_closed_cross_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_of_closed_cross_star

/-- info: 'TopComb.RandomGraph.HighCollapsible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapsible

/-- info: 'TopComb.RandomGraph.highCollapsible_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highCollapsible_of_card_le

/-- info: 'TopComb.RandomGraph.HighCollapsible.almostHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapsible.almostHigh

/-- info: 'TopComb.RandomGraph.FreePair.lift_newmanVertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FreePair.lift_newmanVertexLink

/-- info: 'TopComb.RandomGraph.newmanVertexLink_erasePair_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertexLink_erasePair_lift

/-- info: 'TopComb.RandomGraph.newmanDeleteVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanDeleteVertex

/-- info: 'TopComb.RandomGraph.mem_newmanDeleteVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_newmanDeleteVertex

/-- info: 'TopComb.RandomGraph.newmanDeleteVertex_erasePair_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanDeleteVertex_erasePair_lift

/-- info: 'TopComb.RandomGraph.HighCollapses.lift_newmanVertexLink_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.lift_newmanVertexLink_aux

/-- info: 'TopComb.RandomGraph.HighCollapses.lift_newmanVertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.lift_newmanVertexLink

/-- info: 'TopComb.RandomGraph.HighCollapsible.link_erase_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapsible.link_erase_high

/-- info: 'TopComb.RandomGraph.almostHighCollapsible_of_link_and_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.almostHighCollapsible_of_link_and_delete

/-- info: 'TopComb.RandomGraph.highCollapsible_of_link_and_delete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highCollapsible_of_link_and_delete

/-- info: 'TopComb.RandomGraph.oracleDegreeCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleDegreeCap

/-- info: 'TopComb.RandomGraph.oracleWitnessDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleWitnessDepth

/-- info: 'TopComb.RandomGraph.oracleRoundCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleRoundCap

/-- info: 'TopComb.RandomGraph.LogCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.LogCap

/-- info: 'TopComb.RandomGraph.LoglogCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.LoglogCap

/-- info: 'TopComb.RandomGraph.tendsto_log_nat_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_log_nat_atTop

/-- info: 'TopComb.RandomGraph.tendsto_loglog_nat_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_loglog_nat_atTop

/-- info: 'TopComb.RandomGraph.logCap_oracleDegreeCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.logCap_oracleDegreeCap

/-- info: 'TopComb.RandomGraph.loglogCap_oracleWitnessDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.loglogCap_oracleWitnessDepth

/-- info: 'TopComb.RandomGraph.LogCap.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.LogCap.affine

/-- info: 'TopComb.RandomGraph.LoglogCap.affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.LoglogCap.affine

/-- info: 'TopComb.RandomGraph.LoglogCap.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.LoglogCap.add

/-- info: 'TopComb.RandomGraph.loglogCap_oracleRoundCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.loglogCap_oracleRoundCap

/-- info: 'TopComb.RandomGraph.subpower_pow_of_logCaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subpower_pow_of_logCaps

/-- info: 'TopComb.RandomGraph.Subpower.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Subpower.mono

/-- info: 'TopComb.RandomGraph.Subpower.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Subpower.mul

/-- info: 'TopComb.RandomGraph.subpower_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subpower_const

/-- info: 'TopComb.RandomGraph.LoglogCap.subpower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.LoglogCap.subpower

/-- info: 'TopComb.RandomGraph.oracleGrowth_shifted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleGrowth_shifted

/-- info: 'TopComb.RandomGraph.subpower_oracleGrowth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subpower_oracleGrowth

/-- info: 'TopComb.RandomGraph.Subpower.pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.Subpower.pow

/-- info: 'TopComb.RandomGraph.subpower_roundCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subpower_roundCap

/-- info: 'TopComb.RandomGraph.subpower_growthCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subpower_growthCap

/-- info: 'TopComb.RandomGraph.eventually_oracleDegreeCap_pow_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eventually_oracleDegreeCap_pow_ge

/-- info: 'TopComb.RandomGraph.tendsto_oracle_coface_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_oracle_coface_budget

/-- info: 'TopComb.RandomGraph.tendsto_oracle_bad_hit_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_oracle_bad_hit_budget

/-- info: 'TopComb.RandomGraph.criticalBundleProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.criticalBundleProb

/-- info: 'TopComb.RandomGraph.oracleTrialRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleTrialRate

/-- info: 'TopComb.RandomGraph.eventually_critical_rate_domination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eventually_critical_rate_domination

/-- info: 'TopComb.RandomGraph.eventually_oracle_depth_pow_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.eventually_oracle_depth_pow_ge

/-- info: 'TopComb.RandomGraph.exists_superPolySmall_oracleWitnessDepth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_superPolySmall_oracleWitnessDepth

/-- info: 'TopComb.RandomGraph.oracleAddressCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.oracleAddressCap

/-- info: 'TopComb.RandomGraph.subpower_oracleAddressCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.subpower_oracleAddressCap

/-- info: 'TopComb.RandomGraph.SuperPolySmall.mul_subpower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.SuperPolySmall.mul_subpower

/-- info: 'TopComb.RandomGraph.tendsto_oracle_address_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_oracle_address_budget

/-- info: 'TopComb.RandomGraph.whp_oracle_cofaceCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_oracle_cofaceCap

/-- info: 'TopComb.RandomGraph.whp_oracle_no_bad_hit_with_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_oracle_no_bad_hit_with_cap

/-- info: 'TopComb.RandomGraph.whp_oracle_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_oracle_caps

/-- info: 'TopComb.RandomGraph.whp_oracle_small_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_oracle_small_density

/-- info: 'TopComb.RandomGraph.poissonTail_mono_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_mono_rate

/-- info: 'TopComb.RandomGraph.poissonTail_le_exp_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.poissonTail_le_exp_two

/-- info: 'TopComb.RandomGraph.real_not_cofaceCap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_not_cofaceCap_le

/-- info: 'TopComb.RandomGraph.real_cofaceCap_bad_hits_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.real_cofaceCap_bad_hits_le

/-- info: 'TopComb.RandomGraph.involutionPairSetoid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.involutionPairSetoid

/-- info: 'TopComb.RandomGraph.involutionPairEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.involutionPairEquiv

/-- info: 'TopComb.RandomGraph.involutionPairEquiv_apply_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.involutionPairEquiv_apply_false

/-- info: 'TopComb.RandomGraph.involutionPairEquiv_apply_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.involutionPairEquiv_apply_true

/-- info: 'TopComb.RandomGraph.exists_pair_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_pair_equiv

/-- info: 'TopComb.RandomGraph.graphEventPresent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventPresent

/-- info: 'TopComb.RandomGraph.graphEventInd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventInd

/-- info: 'TopComb.RandomGraph.graphEventCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount

/-- info: 'TopComb.RandomGraph.graphEventNeighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventNeighborhood

/-- info: 'TopComb.RandomGraph.graphExpectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation

/-- info: 'TopComb.RandomGraph.graphExpectation_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_eq_integral

/-- info: 'TopComb.RandomGraph.graphEventInd_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventInd_nonneg

/-- info: 'TopComb.RandomGraph.graphEventCount_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_cast

/-- info: 'TopComb.RandomGraph.graphExpectation_finset_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_finset_sum

/-- info: 'TopComb.RandomGraph.graphExpectation_const_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_const_mul

/-- info: 'TopComb.RandomGraph.graphExpectation_abs_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_abs_sub_le

/-- info: 'TopComb.RandomGraph.graphExpectation_ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_ind

/-- info: 'TopComb.RandomGraph.graphExpectation_ind_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_ind_mul

/-- info: 'TopComb.RandomGraph.graphEventCount_sdiff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_sdiff_eq

/-- info: 'TopComb.RandomGraph.graphEventCount_sdiff_eq_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_sdiff_eq_add_one

/-- info: 'TopComb.RandomGraph.graphEventCount_delete_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_delete_bound

/-- info: 'TopComb.RandomGraph.graphEventCount_delete_ind_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_delete_ind_bound

/-- info: 'TopComb.RandomGraph.graphEventCount_outside_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventCount_outside_congr

/-- info: 'TopComb.RandomGraph.graphExpectation_ind_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_ind_outside

/-- info: 'TopComb.RandomGraph.graphEventDependencyError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEventDependencyError

/-- info: 'TopComb.RandomGraph.graphEvent_dependency_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphEvent_dependency_bound

/-- info: 'TopComb.RandomGraph.graphCountMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCountMass

/-- info: 'TopComb.RandomGraph.graphCountMass_eq_expectation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCountMass_eq_expectation

/-- info: 'TopComb.RandomGraph.graphCountMass_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCountMass_recurrence

/-- info: 'TopComb.RandomGraph.tendsto_mass_of_poisson_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_mass_of_poisson_recurrence

/-- info: 'TopComb.RandomGraph.tendsto_poisson_recurrence_of_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_poisson_recurrence_of_error

/-- info: 'TopComb.RandomGraph.graphCountMass_unitInterval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCountMass_unitInterval

/-- info: 'TopComb.RandomGraph.graphCountMass_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCountMass_sum_range

/-- info: 'TopComb.RandomGraph.graphExpectation_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphExpectation_count

/-- info: 'TopComb.RandomGraph.graphCountMass_tight_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCountMass_tight_bound

/-- info: 'TopComb.RandomGraph.tendsto_graphCountMass_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_graphCountMass_poisson

/-- info: 'TopComb.RandomGraph.newman_mem_crossFacet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_mem_crossFacet_iff

/-- info: 'TopComb.RandomGraph.newman_crossRidge_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_crossRidge_card

/-- info: 'TopComb.RandomGraph.newman_freePair_crossFlip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_freePair_crossFlip

/-- info: 'TopComb.RandomGraph.newman_exists_freePair_of_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newman_exists_freePair_of_punctured

/-- info: 'TopComb.RandomGraph.highCollapsible_of_punctured_crosspolytope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highCollapsible_of_punctured_crosspolytope

/-- info: 'TopComb.RandomGraph.NewmanCrosspolytopeFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanCrosspolytopeFaces

/-- info: 'TopComb.RandomGraph.IsFlagFaces.mem_of_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.IsFlagFaces.mem_of_edges

/-- info: 'TopComb.RandomGraph.crosspolytopeFaces_of_pair_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crosspolytopeFaces_of_pair_equiv

/-- info: 'TopComb.RandomGraph.crosspolytopeFaces_of_min_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crosspolytopeFaces_of_min_degree

/-- info: 'TopComb.RandomGraph.NewmanCrosspolytopeFaces.card_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanCrosspolytopeFaces.card_vertices

/-- info: 'TopComb.RandomGraph.NewmanCrosspolytopeFaces.almostHigh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanCrosspolytopeFaces.almostHigh

/-- info: 'TopComb.RandomGraph.small_flag_highCollapsible_or_crosspolytope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.small_flag_highCollapsible_or_crosspolytope

/-- info: 'TopComb.RandomGraph.newmanVertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertexLink

/-- info: 'TopComb.RandomGraph.mem_newmanVertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_newmanVertexLink

/-- info: 'TopComb.RandomGraph.newmanVertexLink_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertexLink_downward

/-- info: 'TopComb.RandomGraph.newmanVertexLink_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertexLink_subset

/-- info: 'TopComb.RandomGraph.NewmanStarIn.inducedFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanStarIn.inducedFaces

/-- info: 'TopComb.RandomGraph.NewmanStarIn.mem_of_full_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanStarIn.mem_of_full_boundary

/-- info: 'TopComb.RandomGraph.NewmanStarIn.vertexLink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.NewmanStarIn.vertexLink

/-- info: 'TopComb.RandomGraph.newmanFlagClosure_inducedFaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanFlagClosure_inducedFaces

/-- info: 'TopComb.RandomGraph.newmanVertexLink_flagClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.newmanVertexLink_flagClosure

/-- info: 'TopComb.RandomGraph.CrossField.crossCycleList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.crossCycleList

/-- info: 'TopComb.RandomGraph.CrossField.bd_crossCycleList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.bd_crossCycleList

/-- info: 'TopComb.RandomGraph.CrossField.crossCycleList_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.crossCycleList_support

/-- info: 'TopComb.RandomGraph.CrossField.crossCycleList_coeff_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.crossCycleList_coeff_unit

/-- info: 'TopComb.RandomGraph.CrossField.actualCrossCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.actualCrossCycle

/-- info: 'TopComb.RandomGraph.CrossField.bd_actualCrossCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.bd_actualCrossCycle

/-- info: 'TopComb.RandomGraph.CrossField.actualCrossCycle_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.actualCrossCycle_support

/-- info: 'TopComb.RandomGraph.CrossField.actualCrossCycle_coeff_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.actualCrossCycle_coeff_unit

/-- info: 'TopComb.RandomGraph.CrossField.cycle_zero_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.cycle_zero_flip

/-- info: 'TopComb.RandomGraph.CrossField.cycle_eq_zero_of_base_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.cycle_eq_zero_of_base_zero

/-- info: 'TopComb.RandomGraph.CrossField.normalizedCrossCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.normalizedCrossCycle

/-- info: 'TopComb.RandomGraph.CrossField.normalizedCrossCycle_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.normalizedCrossCycle_base

/-- info: 'TopComb.RandomGraph.CrossField.normalizedCrossCycle_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.normalizedCrossCycle_support

/-- info: 'TopComb.RandomGraph.CrossField.normalizedCrossCycle_mem_cycles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.normalizedCrossCycle_mem_cycles

/-- info: 'TopComb.RandomGraph.CrossField.crossCycleEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.crossCycleEvaluation

/-- info: 'TopComb.RandomGraph.CrossField.normalizedCrossCycle_other_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.normalizedCrossCycle_other_base

/-- info: 'TopComb.RandomGraph.CrossField.crossCycleLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.crossCycleLinearEquiv

/-- info: 'TopComb.RandomGraph.CrossField.crossTopRedHomLinearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.crossTopRedHomLinearEquiv

/-- info: 'TopComb.RandomGraph.CrossField.graph_singularHomology_equiv_crossEdgeSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.graph_singularHomology_equiv_crossEdgeSets

/-- info: 'TopComb.RandomGraph.CrossField.graph_singularHomology_finrank_eq_crossCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.CrossField.graph_singularHomology_finrank_eq_crossCount

/-- info: 'TopComb.RandomGraph.flagTopFieldRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.flagTopFieldRank

/-- info: 'TopComb.RandomGraph.whp_newman_first_phase_field_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_field_rank

/-- info: 'TopComb.RandomGraph.tendsto_newman_first_phase_field_rank_poisson' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_newman_first_phase_field_rank_poisson
