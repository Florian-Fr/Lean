import TopComb.Dimension.EpsilonMaps

/-! # Axiom audit of the library: maps with small fibres onto polyhedra and covering dimension

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/EpsilonMaps.lean`. -/

#check TopComb.dimH_convexHull_le
/-- info: 'TopComb.dimH_convexHull_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dimH_convexHull_le

#check TopComb.hasCoveringDimLE_simplices
/-- info: 'TopComb.hasCoveringDimLE_simplices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_simplices

#check TopComb.hasCoveringDimLE_realization
/-- info: 'TopComb.hasCoveringDimLE_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_realization

#check TopComb.Push.IsCoordinateMap.exists_surjective
/-- info: 'TopComb.Push.IsCoordinateMap.exists_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Push.IsCoordinateMap.exists_surjective

#check TopComb.exists_surjective_realization
/-- info: 'TopComb.exists_surjective_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_surjective_realization

#check TopComb.hasCoveringDimLE_of_forall_exists_fiber_subset
/-- info: 'TopComb.hasCoveringDimLE_of_forall_exists_fiber_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_forall_exists_fiber_subset

#check TopComb.hasCoveringDimLE_iff_forall_exists_surjective_realization
/-- info: 'TopComb.hasCoveringDimLE_iff_forall_exists_surjective_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_iff_forall_exists_surjective_realization

#check IsCompact.hasCoveringDimLE_iff_forall_exists_displacement
/-- info: 'IsCompact.hasCoveringDimLE_iff_forall_exists_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IsCompact.hasCoveringDimLE_iff_forall_exists_displacement
