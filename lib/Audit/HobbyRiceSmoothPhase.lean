import TopComb.HobbyRice.SmoothPhase

/-! # Axiom audit of the library: smooth phases that annihilate integrable functions

Prints the main results and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/HobbyRiceSmoothPhase.lean`.

From O. Lazarev and E. H. Lieb, *A smooth, complex generalization of the Hobby–Rice theorem*, Indiana
Univ. Math. J. 62 (2013), 1133–1141, arXiv:1205.5059. -/

#check TopComb.exists_smooth_phase

/-- info: 'TopComb.exists_smooth_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_phase

#check TopComb.lazarev_lieb_compact_support

/-- info: 'TopComb.lazarev_lieb_compact_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lazarev_lieb_compact_support

#check TopComb.exists_smooth_phase_euclidean

/-- info: 'TopComb.exists_smooth_phase_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_phase_euclidean

#check TopComb.exists_smooth_phases_orthogonal

/-- info: 'TopComb.exists_smooth_phases_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_phases_orthogonal

#check TopComb.exists_smooth_phases_orthogonal_euclidean

/-- info: 'TopComb.exists_smooth_phases_orthogonal_euclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smooth_phases_orthogonal_euclidean
