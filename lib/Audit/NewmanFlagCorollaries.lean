import TopComb.Probability.RandomGraph.NewmanFlagHomology
import TopComb.Probability.RandomGraph.NewmanFlagCollapsible
import TopComb.Probability.RandomGraph.NewmanFlagFundamentalGroup

/-! Homology, collapsibility and fundamental groups of random flag complexes: public statements and
their transitive axioms. -/

#check TopComb.SetChain.sameHomology_of_collapsesTo
/--
info: 'TopComb.SetChain.sameHomology_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.sameHomology_of_collapsesTo

#check TopComb.SetChain.mem_boundaries_of_collapsesTo
/--
info: 'TopComb.SetChain.mem_boundaries_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.mem_boundaries_of_collapsesTo

#check TopComb.isFreeGroup_edgePathGroup_of_card_le_two
/--
info: 'TopComb.isFreeGroup_edgePathGroup_of_card_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeGroup_edgePathGroup_of_card_le_two

#check TopComb.nonempty_edgePathGroupEquiv_of_retract
/--
info: 'TopComb.nonempty_edgePathGroupEquiv_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_edgePathGroupEquiv_of_retract

#check TopComb.isFreeGroup_fundamentalGroup_realization
/--
info: 'TopComb.isFreeGroup_fundamentalGroup_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeGroup_fundamentalGroup_realization

#check TopComb.isFreeGroup_fundamentalGroup_of_homotopyEquiv
/--
info: 'TopComb.isFreeGroup_fundamentalGroup_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFreeGroup_fundamentalGroup_of_homotopyEquiv

#check TopComb.RandomGraph.exists_basis_crossCycle
/--
info: 'TopComb.RandomGraph.exists_basis_crossCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.exists_basis_crossCycle

#check TopComb.RandomGraph.graph_homology_of_almostHighCollapsible
/--
info: 'TopComb.RandomGraph.graph_homology_of_almostHighCollapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_homology_of_almostHighCollapsible

#check TopComb.RandomGraph.whp_newman_first_phase_homology
/--
info: 'TopComb.RandomGraph.whp_newman_first_phase_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_homology

#check TopComb.RandomGraph.graph_collapsesBelow_iff
/--
info: 'TopComb.RandomGraph.graph_collapsesBelow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_collapsesBelow_iff

#check TopComb.RandomGraph.whp_newman_first_phase_collapsesBelow_iff
/--
info: 'TopComb.RandomGraph.whp_newman_first_phase_collapsesBelow_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_collapsesBelow_iff

#check TopComb.RandomGraph.tendsto_newman_first_phase_collapsesBelow
/--
info: 'TopComb.RandomGraph.tendsto_newman_first_phase_collapsesBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.tendsto_newman_first_phase_collapsesBelow

#check TopComb.RandomGraph.TrianglesInOctahedra.isFreeGroup_edgePathGroup
/--
info: 'TopComb.RandomGraph.TrianglesInOctahedra.isFreeGroup_edgePathGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.TrianglesInOctahedra.isFreeGroup_edgePathGroup

#check TopComb.RandomGraph.graph_isFreeGroup_fundamentalGroup
/--
info: 'TopComb.RandomGraph.graph_isFreeGroup_fundamentalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.graph_isFreeGroup_fundamentalGroup

#check TopComb.RandomGraph.whp_newman_first_phase_isFreeGroup_fundamentalGroup
/--
info: 'TopComb.RandomGraph.whp_newman_first_phase_isFreeGroup_fundamentalGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RandomGraph.whp_newman_first_phase_isFreeGroup_fundamentalGroup
