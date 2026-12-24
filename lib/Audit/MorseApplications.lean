import TopComb.Morse.CollapseSequence
import TopComb.Morse.Independence
import TopComb.Morse.LatticeComplex

/-! # Axiom audit of applications of discrete Morse theory

Prints the main results of `Morse/CollapseSequence.lean`, `Morse/CollapseRealization.lean`,
`Morse/LinkDeletion.lean`, `Morse/Independence.lean` and `Morse/LatticeComplex.lean` and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/MorseApplications.lean`. -/

#check TopComb.PosetMatching.exists_isAcyclic_of_freePairs
/--
info: 'TopComb.PosetMatching.exists_isAcyclic_of_freePairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.exists_isAcyclic_of_freePairs

#check TopComb.PosetMatching.exists_critical_eq_empty_withBot_iff
/--
info: 'TopComb.PosetMatching.exists_critical_eq_empty_withBot_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.exists_critical_eq_empty_withBot_iff

#check TopComb.PosetMatching.collapsible_iff_exists_isAcyclic
/--
info: 'TopComb.PosetMatching.collapsible_iff_exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsible_iff_exists_isAcyclic

#check TopComb.PosetMatching.collapsible_iff_withBot
/--
info: 'TopComb.PosetMatching.collapsible_iff_withBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.collapsible_iff_withBot

#check TopComb.PosetMatching.IsAcyclic.critical_nonempty
/--
info: 'TopComb.PosetMatching.IsAcyclic.critical_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.IsAcyclic.critical_nonempty

#check TopComb.CellPoset.exists_isAcyclic_of_collapsesTo
/--
info: 'TopComb.CellPoset.exists_isAcyclic_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.exists_isAcyclic_of_collapsesTo

#check TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic
/--
info: 'TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.collapsesTo_iff_exists_isAcyclic

#check TopComb.CellPoset.isCollapsible_iff_exists_isAcyclic
/--
info: 'TopComb.CellPoset.isCollapsible_iff_exists_isAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isCollapsible_iff_exists_isAcyclic

#check TopComb.CellPoset.isCollapsible_iff_withBot
/--
info: 'TopComb.CellPoset.isCollapsible_iff_withBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellPoset.isCollapsible_iff_withBot

#check TopComb.exists_homotopyEquiv_polyInclusion_of_collapsesTo
/--
info: 'TopComb.exists_homotopyEquiv_polyInclusion_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_polyInclusion_of_collapsesTo

#check TopComb.exists_homotopyEquiv_realizationMap_of_collapsesTo
/--
info: 'TopComb.exists_homotopyEquiv_realizationMap_of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopyEquiv_realizationMap_of_collapsesTo

#check TopComb.PosetMatching.exists_isAcyclic_union
/--
info: 'TopComb.PosetMatching.exists_isAcyclic_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.exists_isAcyclic_union

#check TopComb.HasSphereMatching.of_collapsesTo
/--
info: 'TopComb.HasSphereMatching.of_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.of_collapsesTo

#check TopComb.HasSphereMatching.of_link_eq_bot
/--
info: 'TopComb.HasSphereMatching.of_link_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.of_link_eq_bot

#check TopComb.HasSphereMatching.of_link_deletion
/--
info: 'TopComb.HasSphereMatching.of_link_deletion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.of_link_deletion

#check TopComb.HasSphereMatching.nonempty_homotopyEquiv_sphereBouquet
/--
info: 'TopComb.HasSphereMatching.nonempty_homotopyEquiv_sphereBouquet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.nonempty_homotopyEquiv_sphereBouquet

#check TopComb.HasSphereMatching.nonempty_homotopyEquiv_sphere
/--
info: 'TopComb.HasSphereMatching.nonempty_homotopyEquiv_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasSphereMatching.nonempty_homotopyEquiv_sphere

#check TopComb.IndCx.IsInducedPath.collapsible
/--
info: 'TopComb.IndCx.IsInducedPath.collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedPath.collapsible

#check TopComb.IndCx.IsInducedPath.hasSphereMatching
/--
info: 'TopComb.IndCx.IsInducedPath.hasSphereMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedPath.hasSphereMatching

#check TopComb.IndCx.IsInducedPath.collapsesTo_crossBoundary
/--
info: 'TopComb.IndCx.IsInducedPath.collapsesTo_crossBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedPath.collapsesTo_crossBoundary

#check TopComb.IndCx.IsInducedCycle.collapsesTo
/--
info: 'TopComb.IndCx.IsInducedCycle.collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedCycle.collapsesTo

#check TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_three
/--
info: 'TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_three

#check TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_four
/--
info: 'TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_four

#check TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_five
/--
info: 'TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.IsInducedCycle.hasSphereMatching_add_five

#check TopComb.IndCx.collapsible_pathGraph
/--
info: 'TopComb.IndCx.collapsible_pathGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.collapsible_pathGraph

#check TopComb.IndCx.contractibleSpace_pathGraph
/--
info: 'TopComb.IndCx.contractibleSpace_pathGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.contractibleSpace_pathGraph

#check TopComb.IndCx.nonempty_homotopyEquiv_sphere_pathGraph
/--
info: 'TopComb.IndCx.nonempty_homotopyEquiv_sphere_pathGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.nonempty_homotopyEquiv_sphere_pathGraph

#check TopComb.IndCx.nonempty_homotopyEquiv_sphere_cycleGraph
/--
info: 'TopComb.IndCx.nonempty_homotopyEquiv_sphere_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.nonempty_homotopyEquiv_sphere_cycleGraph

#check TopComb.IndCx.nonempty_homotopyEquiv_sphereBouquet_cycleGraph
/--
info: 'TopComb.IndCx.nonempty_homotopyEquiv_sphereBouquet_cycleGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.nonempty_homotopyEquiv_sphereBouquet_cycleGraph

#check TopComb.IndCx.collapsesTo_map_pathToCycle
/--
info: 'TopComb.IndCx.collapsesTo_map_pathToCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.collapsesTo_map_pathToCycle

#check TopComb.IndCx.exists_homotopyEquiv_pathToCycle
/--
info: 'TopComb.IndCx.exists_homotopyEquiv_pathToCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.exists_homotopyEquiv_pathToCycle

#check TopComb.IndCx.bijective_singularHomologyMap_pathToCycle
/--
info: 'TopComb.IndCx.bijective_singularHomologyMap_pathToCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndCx.bijective_singularHomologyMap_pathToCycle

#check TopComb.PosetMatching.toggleMatching
/--
info: 'TopComb.PosetMatching.toggleMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PosetMatching.toggleMatching

#check TopComb.boundedComplex
/-- info: 'TopComb.boundedComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundedComplex

#check TopComb.mem_boundedComplex_iff_exists
/--
info: 'TopComb.mem_boundedComplex_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_boundedComplex_iff_exists

#check TopComb.orderComplex_le_boundedComplex
/--
info: 'TopComb.orderComplex_le_boundedComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplex_le_boundedComplex

#check TopComb.boundedComplexMatching
/--
info: 'TopComb.boundedComplexMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundedComplexMatching

#check TopComb.isAcyclic_boundedComplexMatching
/--
info: 'TopComb.isAcyclic_boundedComplexMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclic_boundedComplexMatching

#check TopComb.mem_critical_boundedComplexMatching
/--
info: 'TopComb.mem_critical_boundedComplexMatching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_critical_boundedComplexMatching

#check TopComb.collapsesTo_inf_orderComplex
/--
info: 'TopComb.collapsesTo_inf_orderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.collapsesTo_inf_orderComplex

#check TopComb.boundedComplex_collapsesTo
/--
info: 'TopComb.boundedComplex_collapsesTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.boundedComplex_collapsesTo
