import TopComb.Persistence.SimplexPairing

/-! # Axiom audit: the pairing of simplices and persistent Betti numbers

Prints the main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). -/

#check TopComb.finrank_inf_supported
/-- info: 'TopComb.finrank_inf_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_inf_supported

#check TopComb.IsPaired.le_of_isTop
/-- info: 'TopComb.IsPaired.le_of_isTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPaired.le_of_isTop

#check TopComb.exists_reduced
/-- info: 'TopComb.exists_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_reduced

#check TopComb.isPaired_iff_of_reduced
/-- info: 'TopComb.isPaired_iff_of_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPaired_iff_of_reduced

#check TopComb.IsPersistencePair.unique_left
/-- info: 'TopComb.IsPersistencePair.unique_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPersistencePair.unique_left

#check TopComb.IsPersistencePair.unique_right
/-- info: 'TopComb.IsPersistencePair.unique_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPersistencePair.unique_right

#check TopComb.IsPersistencePair.isPositive
/-- info: 'TopComb.IsPersistencePair.isPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPersistencePair.isPositive

#check TopComb.IsPersistencePair.lt
/-- info: 'TopComb.IsPersistencePair.lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPersistencePair.lt

#check TopComb.exists_isPersistencePair_iff
/-- info: 'TopComb.exists_isPersistencePair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPersistencePair_iff

#check TopComb.isPersistencePair_iff_of_reduced
/-- info: 'TopComb.isPersistencePair_iff_of_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPersistencePair_iff_of_reduced

#check TopComb.finrank_range_homologyMap_eq
/-- info: 'TopComb.finrank_range_homologyMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_range_homologyMap_eq

#check TopComb.finrank_range_persistentHomologyDiagram_map
/-- info: 'TopComb.finrank_range_persistentHomologyDiagram_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_range_persistentHomologyDiagram_map
