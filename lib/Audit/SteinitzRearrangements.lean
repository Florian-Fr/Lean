import TopComb.Convex.RearrangementCenters

/-! # Axiom audit: sums of rearrangements as centers of symmetry

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SteinitzRearrangements.lean`.

Source: E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143
(1913), 128–175. -/

#check TopComb.rearrangementSums_nonempty_iff
#check TopComb.exists_affineSubspace_eq_rearrangementSums
#check TopComb.rearrangementSums_eq_symmetryCenters
#check TopComb.isSymmetryCenter_iff_two_smul_mem_rearrangementSums
#check TopComb.rearrangementSums_eq_univ
#check TopComb.forall_perm_exists_tendsto_iff_isBounded
#check TopComb.exists_unique_symmetryCenter_of_isBounded
#check TopComb.tendsto_sSup_add_sInf_of_isBounded
#check TopComb.exists_rearrangementSums_eq_affineSubspace
#check TopComb.mem_convexHull_finiteSubsums_iff
#check TopComb.exists_mem_finiteSubsums_norm_sub_le
#check TopComb.exists_mem_finiteSubsums_norm_sub_le_sqrt
#check TopComb.sqrt_div_two_le_norm_sub_of_orthonormal
#check TopComb.extensionClass_eq_zero
#check TopComb.extensionClass_eq_finrank

/-- info: 'TopComb.rearrangementSums_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.rearrangementSums_nonempty_iff

/-- info: 'TopComb.exists_affineSubspace_eq_rearrangementSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_affineSubspace_eq_rearrangementSums

/-- info: 'TopComb.rearrangementSums_eq_symmetryCenters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.rearrangementSums_eq_symmetryCenters

/-- info: 'TopComb.isSymmetryCenter_iff_two_smul_mem_rearrangementSums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.isSymmetryCenter_iff_two_smul_mem_rearrangementSums

/-- info: 'TopComb.rearrangementSums_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.rearrangementSums_eq_univ

/-- info: 'TopComb.forall_perm_exists_tendsto_iff_isBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.forall_perm_exists_tendsto_iff_isBounded

/-- info: 'TopComb.exists_unique_symmetryCenter_of_isBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_unique_symmetryCenter_of_isBounded

/-- info: 'TopComb.tendsto_sSup_add_sInf_of_isBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.tendsto_sSup_add_sInf_of_isBounded

/-- info: 'TopComb.exists_rearrangementSums_eq_affineSubspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_rearrangementSums_eq_affineSubspace

/-- info: 'TopComb.mem_convexHull_finiteSubsums_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.mem_convexHull_finiteSubsums_iff

/-- info: 'TopComb.exists_mem_finiteSubsums_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_finiteSubsums_norm_sub_le

/-- info: 'TopComb.exists_mem_finiteSubsums_norm_sub_le_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_mem_finiteSubsums_norm_sub_le_sqrt

/-- info: 'TopComb.sqrt_div_two_le_norm_sub_of_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sqrt_div_two_le_norm_sub_of_orthonormal

/-- info: 'TopComb.extensionClass_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.extensionClass_eq_zero

/-- info: 'TopComb.extensionClass_eq_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.extensionClass_eq_finrank
