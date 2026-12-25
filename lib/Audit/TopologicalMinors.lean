import TopComb.Planar.TopologicalMinors

/-! # Axiom audit of the library: subdivisions of K₅ and K₃,₃ in planar graphs

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/TopologicalMinors.lean`. -/

#check TopComb.IsTopologicalMinorOf.isMinorOf
/-- info: 'TopComb.IsTopologicalMinorOf.isMinorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTopologicalMinorOf.isMinorOf

#check TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_four_le
/-- info: 'TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.ncard_edgeSet_minor_add_four_le

#check TopComb.not_isMinorOf_completeBipartite
/-- info: 'TopComb.not_isMinorOf_completeBipartite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isMinorOf_completeBipartite

#check TopComb.IsPlanarGraph.not_isTopologicalMinorOf
/-- info: 'TopComb.IsPlanarGraph.not_isTopologicalMinorOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPlanarGraph.not_isTopologicalMinorOf
