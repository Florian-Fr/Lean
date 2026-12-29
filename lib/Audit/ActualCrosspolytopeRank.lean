import TopComb.Probability.RandomGraph.ActualCrosspolytopeRank

/-! # Exact integral top homology rank for cross-polytope boundaries -/

/-- info: 'TopComb.RandomGraph.partialCrossFacet_nil' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_nil

/-- info: 'TopComb.RandomGraph.partialCrossFacet_cons' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_cons

/-- info: 'TopComb.RandomGraph.notMem_partialCrossFacet_axis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.notMem_partialCrossFacet_axis

/-- info: 'TopComb.RandomGraph.partialCrossFacet_update_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_update_of_notMem

/-- info: 'TopComb.RandomGraph.bd_crossCycleList' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bd_crossCycleList

/-- info: 'TopComb.RandomGraph.crossCycleList_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleList_support

/-- info: 'TopComb.RandomGraph.crossCycleList_coeff_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleList_coeff_unit

/-- info: 'TopComb.RandomGraph.partialCrossFacet_finRange' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.partialCrossFacet_finRange

/-- info: 'TopComb.RandomGraph.bd_actualCrossCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.bd_actualCrossCycle

/-- info: 'TopComb.RandomGraph.actualCrossCycle_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actualCrossCycle_support

/-- info: 'TopComb.RandomGraph.actualCrossCycle_coeff_unit' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.actualCrossCycle_coeff_unit

/-- info: 'TopComb.RandomGraph.crossFacet_axis_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_axis_sign

/-- info: 'TopComb.RandomGraph.crossFacet_subset_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_subset_range

/-- info: 'TopComb.RandomGraph.crossFacet_update_eq_insert_erase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossFacet_update_eq_insert_erase

/-- info: 'TopComb.RandomGraph.cycle_zero_flip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cycle_zero_flip

/-- info: 'TopComb.RandomGraph.cycle_eq_zero_of_base_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cycle_eq_zero_of_base_zero

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_base' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_base

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_support

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_mem_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_mem_cycles

/-- info: 'TopComb.RandomGraph.normalizedCrossCycle_other_base' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.normalizedCrossCycle_other_base

/-- info: 'TopComb.RandomGraph.graph_singularHomology_equiv_crossEdgeSets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_singularHomology_equiv_crossEdgeSets

/-- info: 'TopComb.RandomGraph.graphCrossEdgeSets_eq_crossCopies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graphCrossEdgeSets_eq_crossCopies

/-- info: 'TopComb.RandomGraph.graph_singularHomology_finrank_eq_crossCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_singularHomology_finrank_eq_crossCount

/-- info: 'TopComb.RandomGraph.whp_singularHomology_rank_of_whp_almostHighCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_singularHomology_rank_of_whp_almostHighCollapsible

/-- info: 'TopComb.RandomGraph.crossCycleLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossCycleLinearEquiv

/-- info: 'TopComb.RandomGraph.crossTopRedHomLinearEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.crossTopRedHomLinearEquiv

/-- info: 'TopComb.RandomGraph.terminalCrossCopiesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.terminalCrossCopiesEquiv

