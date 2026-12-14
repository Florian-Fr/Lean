module

import TopComb.GromovHausdorff.Gluing

/-! # Axiom audit of the library: gluing two metric spaces along a correspondence

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/GromovHausdorffGluing.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1706.04876 (Appendix A): the metric on `X ⊕ Y` glued along a
correspondence, and the common isometric embedding of two spaces at Gromov–Hausdorff distance
less than `ε`. -/

#check TopComb.correspondenceGlueMetric

#check TopComb.isometry_inl_correspondenceGlue
/-- info: 'TopComb.isometry_inl_correspondenceGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometry_inl_correspondenceGlue

#check TopComb.isometry_inr_correspondenceGlue
/-- info: 'TopComb.isometry_inr_correspondenceGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isometry_inr_correspondenceGlue

#check TopComb.dist_inl_inr_correspondenceGlue
/-- info: 'TopComb.dist_inl_inr_correspondenceGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dist_inl_inr_correspondenceGlue

#check TopComb.exists_isometry_of_correspondenceEGHDist_lt
/-- info: 'TopComb.exists_isometry_of_correspondenceEGHDist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isometry_of_correspondenceEGHDist_lt
