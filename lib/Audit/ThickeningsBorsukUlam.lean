module

import TopComb.Convex.LimitCombination
import TopComb.Rips.ConvexZero
import TopComb.Rips.OrthogonalCircles

/-! # Axiom audit of the library: zeros of odd maps on small sets of spheres

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ThickeningsBorsukUlam.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

From the formalization of arXiv:1907.06276: compactness for convex
combinations, zeros in small simplices from the coindex of Vietoris–Rips complexes, and
orthogonal circle samples with the bound `c_{2n−1, 2kn+2n−1} ≤ 2πk/(2k+1)`. -/

#check TopComb.exists_weights_of_forall_pos
/-- info: 'TopComb.exists_weights_of_forall_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weights_of_forall_pos

#check TopComb.exists_weights_of_zero_mem_convexHull
/-- info: 'TopComb.exists_weights_of_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_weights_of_zero_mem_convexHull

#check TopComb.exists_finset_zero_mem_convexHull_of_forall_lt
/-- info: 'TopComb.exists_finset_zero_mem_convexHull_of_forall_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finset_zero_mem_convexHull_of_forall_lt

#check TopComb.exists_finset_diam_le_of_forall_lt
/-- info: 'TopComb.exists_finset_diam_le_of_forall_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finset_diam_le_of_forall_lt

#check TopComb.Rips.exists_face_zero_mem_convexHull
/-- info: 'TopComb.Rips.exists_face_zero_mem_convexHull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_face_zero_mem_convexHull

#check TopComb.Rips.exists_finset_zero_mem_convexHull_of_coindex
/-- info: 'TopComb.Rips.exists_finset_zero_mem_convexHull_of_coindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_finset_zero_mem_convexHull_of_coindex

#check TopComb.Rips.exists_finset_diam_le_of_cnk_le
/-- info: 'TopComb.Rips.exists_finset_diam_le_of_cnk_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_finset_diam_le_of_cnk_le

#check TopComb.Rips.θ_embedLeft_embedRight
/-- info: 'TopComb.Rips.θ_embedLeft_embedRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.θ_embedLeft_embedRight

#check TopComb.Rips.exists_sample_coindexGE_join
/-- info: 'TopComb.Rips.exists_sample_coindexGE_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_sample_coindexGE_join

#check TopComb.Rips.exists_circleSample_coindexGE
/-- info: 'TopComb.Rips.exists_circleSample_coindexGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_circleSample_coindexGE

#check TopComb.Rips.exists_orthogonalSample_coindexGE
/-- info: 'TopComb.Rips.exists_orthogonalSample_coindexGE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.exists_orthogonalSample_coindexGE

#check TopComb.Rips.cnk_sphere_odd_le'
/-- info: 'TopComb.Rips.cnk_sphere_odd_le'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.cnk_sphere_odd_le'

#check TopComb.Rips.cnk_sphere_odd_le
/-- info: 'TopComb.Rips.cnk_sphere_odd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Rips.cnk_sphere_odd_le
