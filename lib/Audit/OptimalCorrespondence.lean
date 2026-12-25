import TopComb.GromovHausdorff.OptimalCorrespondence

/-! # Axiom audit of the library: optimal correspondences and shortest curves in the Gromov–Hausdorff space

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/OptimalCorrespondence.lean`. -/

#check TopComb.distortion_closure
/-- info: 'TopComb.distortion_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.distortion_closure

#check TopComb.hausdorffDist_correspondencePseudoMetric
/-- info: 'TopComb.hausdorffDist_correspondencePseudoMetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hausdorffDist_correspondencePseudoMetric

#check TopComb.IsOptimalCorrespondence
/-- info: 'TopComb.IsOptimalCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOptimalCorrespondence

#check TopComb.IsOptimalCorrespondence.closure
/-- info: 'TopComb.IsOptimalCorrespondence.closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOptimalCorrespondence.closure

#check TopComb.exists_isOptimalCorrespondence
/-- info: 'TopComb.exists_isOptimalCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOptimalCorrespondence

#check TopComb.exists_pseudoMetric_hausdorffDist_eq
/-- info: 'TopComb.exists_pseudoMetric_hausdorffDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pseudoMetric_hausdorffDist_eq

#check TopComb.exists_isometry_hausdorffDist_eq
/-- info: 'TopComb.exists_isometry_hausdorffDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isometry_hausdorffDist_eq

#check TopComb.optimalCurve
/-- info: 'TopComb.optimalCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.optimalCurve

#check TopComb.injective_mk_interpolation
/-- info: 'TopComb.injective_mk_interpolation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_mk_interpolation

#check TopComb.optimalCurve_zero
/-- info: 'TopComb.optimalCurve_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.optimalCurve_zero

#check TopComb.optimalCurve_one
/-- info: 'TopComb.optimalCurve_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.optimalCurve_one

#check TopComb.dist_optimalCurve
/-- info: 'TopComb.dist_optimalCurve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_optimalCurve

#check TopComb.exists_geodesic
/-- info: 'TopComb.exists_geodesic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_geodesic
