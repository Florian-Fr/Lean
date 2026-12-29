import TopComb.Probability.RandomGraph.ActualCliqueComponents

/-! # Actual clique and dual component transfer -/

/-- info: 'TopComb.RandomGraph.mem_allCliqueFaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_allCliqueFaces

/-- info: 'TopComb.RandomGraph.allCliqueFaces_downward' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.allCliqueFaces_downward

/-- info: 'TopComb.RandomGraph.mem_induced_allCliqueFaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.mem_toNonemptyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_toNonemptyComplex

/-- info: 'TopComb.RandomGraph.toNonemptyComplex_allCliqueFaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.toNonemptyComplex_allCliqueFaces

/-- info: 'TopComb.RandomGraph.FreePair.toNonemptyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.FreePair.toNonemptyComplex

/-- info: 'TopComb.RandomGraph.HighCollapses.toNonemptyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.HighCollapses.toNonemptyComplex

/-- info: 'TopComb.RandomGraph.exists_terminal_ridgePeels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_terminal_ridgePeels

/-- info: 'TopComb.RandomGraph.dFaceDual_adj_iff_card_inter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_adj_iff_card_inter

/-- info: 'TopComb.RandomGraph.freePair_of_unique_dFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.freePair_of_unique_dFace

/-- info: 'TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces

/-- info: 'TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces_ambient' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeelTerminal.hasCoreCofaces_ambient

/-- info: 'TopComb.RandomGraph.dFaceDual_reachable_of_ridge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_reachable_of_ridge

/-- info: 'TopComb.RandomGraph.dFaceDual_reachable_inside_face' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_reachable_inside_face

/-- info: 'TopComb.RandomGraph.exists_dFace_inside_high' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_dFace_inside_high

/-- info: 'TopComb.RandomGraph.highFaceDFace_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highFaceDFace_subset

/-- info: 'TopComb.RandomGraph.highFaceDFace_reachable_of_ridge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.highFaceDFace_reachable_of_ridge

/-- info: 'TopComb.RandomGraph.dFaceDual_reachable_iff_same_strongBlock' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dFaceDual_reachable_iff_same_strongBlock

/-- info: 'TopComb.RandomGraph.mem_strongBlock_iff_dFaceDual_reachable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.mem_strongBlock_iff_dFaceDual_reachable

/-- info: 'TopComb.RandomGraph.blockSupport_eq_dualSupport' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.blockSupport_eq_dualSupport

/-- info: 'TopComb.RandomGraph.toNonemptyComplex_induced_allCliqueFaces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.toNonemptyComplex_induced_allCliqueFaces

/-- info: 'TopComb.RandomGraph.RidgePeels.almostHighCollapsible_of_local_dual_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.almostHighCollapsible_of_local_dual_support

/-- info: 'TopComb.RandomGraph.graph_collapses_of_local_dual_support' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_collapses_of_local_dual_support

/-- info: 'TopComb.RandomGraph.DFace.corePath_of_reachable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.DFace.corePath_of_reachable

/-- info: 'TopComb.RandomGraph.cliqueReachWithin_of_dualWalk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin_of_dualWalk

/-- info: 'TopComb.RandomGraph.cliqueReachWithin_iff_dualWalk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.cliqueReachWithin_iff_dualWalk

/-- info: 'TopComb.RandomGraph.dualLevel_root' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_root

/-- info: 'TopComb.RandomGraph.dualLevel_le_iff_cliqueReachWithin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_le_iff_cliqueReachWithin

/-- info: 'TopComb.RandomGraph.dualLevel_compatible' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_compatible

/-- info: 'TopComb.RandomGraph.dualLevel_subset_arrived' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.dualLevel_subset_arrived

/-- info: 'TopComb.RandomGraph.RidgePeels.dualSupport_subset_arrived_of_localization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.RidgePeels.dualSupport_subset_arrived_of_localization

