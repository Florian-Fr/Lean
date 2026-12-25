import TopComb.FairDivision.SpernerPath
import TopComb.Simplicial.TuckerPath

/-! # Axiom audit of the library: path-following proofs of the lemmas of Sperner and Tucker

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/SpernerTuckerPaths.lean`. -/

#check TopComb.SimplexCoords.exists_unique_facet
/-- info: 'TopComb.SimplexCoords.exists_unique_facet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCoords.exists_unique_facet

#check TopComb.SimplexCoords.exists_two_facets
/-- info: 'TopComb.SimplexCoords.exists_two_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexCoords.exists_two_facets

#check TopComb.exists_isForcedPath
/-- info: 'TopComb.exists_isForcedPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isForcedPath

#check TopComb.SpernerPath.exists_two_rooms
/-- info: 'TopComb.SpernerPath.exists_two_rooms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerPath.exists_two_rooms

#check TopComb.SpernerPath.exists_doors
/-- info: 'TopComb.SpernerPath.exists_doors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerPath.exists_doors

#check TopComb.SpernerPath.exists_isDoorPath
/-- info: 'TopComb.SpernerPath.exists_isDoorPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpernerPath.exists_isDoorPath

#check TopComb.TuckerPath.exists_two_neighbors
/-- info: 'TopComb.TuckerPath.exists_two_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuckerPath.exists_two_neighbors

#check TopComb.TuckerPath.exists_unique_neighbor
/-- info: 'TopComb.TuckerPath.exists_unique_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuckerPath.exists_unique_neighbor

#check TopComb.TuckerPath.exists_isForcedPath
/-- info: 'TopComb.TuckerPath.exists_isForcedPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TuckerPath.exists_isForcedPath
