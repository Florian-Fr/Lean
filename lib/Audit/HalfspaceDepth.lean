import TopComb.Convex.HalfspaceDepth

/-! # Axiom audit of the library: points of large halfspace depth

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HalfspaceDepth.lean`. -/

#check TopComb.depthRegion_nonempty
/-- info: 'TopComb.depthRegion_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.depthRegion_nonempty

#check TopComb.centroid_mem_depthRegion
/-- info: 'TopComb.centroid_mem_depthRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centroid_mem_depthRegion

#check TopComb.centroid_mem_depthRegion_exp
/-- info: 'TopComb.centroid_mem_depthRegion_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.centroid_mem_depthRegion_exp

#check TopComb.div_le_integral_rpow
/-- info: 'TopComb.div_le_integral_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.div_le_integral_rpow
