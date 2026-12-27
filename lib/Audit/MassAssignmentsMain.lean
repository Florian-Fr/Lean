module

import TopComb.MassAssignments.Overview

/-! # Axiom audit of the library: equipartitions of mass assignments by hyperplanes

Prints the results of `TopComb.MassAssignments.Tower` (fibre products of projective bundles),
`TopComb.MassAssignments.BundleIota` (the numbers `ι_k` of a family of vector bundles),
`TopComb.MassAssignments.OneHyperplane` (the number `ι₁` and dual Stiefel–Whitney classes),
`TopComb.MassAssignments.Hyperplanes` (equipartitions by hyperplanes with normals in prescribed
subbundles) and the example in `TopComb.MassAssignments.Overview`, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/MassAssignmentsMain.lean`. -/

#check TopComb.MassAssignments.FibSph.isCover
/-- info: 'TopComb.MassAssignments.FibSph.isCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.FibSph.isCover

#check TopComb.MassAssignments.swIdeal_eq_relIdeal
/-- info: 'TopComb.MassAssignments.swIdeal_eq_relIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.swIdeal_eq_relIdeal

#check TopComb.MassAssignments.exists_tower
/-- info: 'TopComb.MassAssignments.exists_tower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_tower

#check TopComb.MassAssignments.FibProj.eval₂_eq_zero_iff
/-- info: 'TopComb.MassAssignments.FibProj.eval₂_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.FibProj.eval₂_eq_zero_iff

#check TopComb.MassAssignments.nzProd_cl_pow_eq_zero_iff
/-- info: 'TopComb.MassAssignments.nzProd_cl_pow_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.nzProd_cl_pow_eq_zero_iff

#check TopComb.MassAssignments.isGreatest_bundleIota
/-- info: 'TopComb.MassAssignments.isGreatest_bundleIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isGreatest_bundleIota

#check TopComb.MassAssignments.le_bundleIota_iff
/-- info: 'TopComb.MassAssignments.le_bundleIota_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.le_bundleIota_iff

#check TopComb.MassAssignments.bundleIota_mono
/-- info: 'TopComb.MassAssignments.bundleIota_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.bundleIota_mono

#check TopComb.MassAssignments.iota_le_bundleIota
/-- info: 'TopComb.MassAssignments.iota_le_bundleIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.iota_le_bundleIota

#check TopComb.MassAssignments.eulerForm_one_pow_notMem_iff
/-- info: 'TopComb.MassAssignments.eulerForm_one_pow_notMem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerForm_one_pow_notMem_iff

#check TopComb.MassAssignments.isGreatest_one_iff
/-- info: 'TopComb.MassAssignments.isGreatest_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isGreatest_one_iff

#check TopComb.MassAssignments.isGreatest_one_universal
/-- info: 'TopComb.MassAssignments.isGreatest_one_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.isGreatest_one_universal

#check TopComb.MassAssignments.bundleIota_universal
/-- info: 'TopComb.MassAssignments.bundleIota_universal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.bundleIota_universal

#check TopComb.MassAssignments.exists_hyperplanes_of_notMem
/-- info: 'TopComb.MassAssignments.exists_hyperplanes_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplanes_of_notMem

#check TopComb.MassAssignments.exists_hyperplanes_self
/-- info: 'TopComb.MassAssignments.exists_hyperplanes_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplanes_self

#check TopComb.MassAssignments.exists_hyperplanes_of_le_bundleIota
/-- info: 'TopComb.MassAssignments.exists_hyperplanes_of_le_bundleIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplanes_of_le_bundleIota

#check TopComb.MassAssignments.exists_hyperplanes_of_le_iota
/-- info: 'TopComb.MassAssignments.exists_hyperplanes_of_le_iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplanes_of_le_iota

#check TopComb.MassAssignments.exists_hyperplane_of_pow_ne_zero
/-- info: 'TopComb.MassAssignments.exists_hyperplane_of_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplane_of_pow_ne_zero

#check TopComb.MassAssignments.exists_hyperplane_of_dualSW_ne_zero
/-- info: 'TopComb.MassAssignments.exists_hyperplane_of_dualSW_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplane_of_dualSW_ne_zero

#check TopComb.MassAssignments.exists_hyperplane_of_lt_rank
/-- info: 'TopComb.MassAssignments.exists_hyperplane_of_lt_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplane_of_lt_rank

#check TopComb.MassAssignments.exists_subspace_containing
/-- info: 'TopComb.MassAssignments.exists_subspace_containing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_subspace_containing

#check TopComb.ProjectionBundle.HasRank.swPoly_dvd_iff
/-- info: 'TopComb.ProjectionBundle.HasRank.swPoly_dvd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.swPoly_dvd_iff

#check TopComb.ProjectionBundle.HasRank.tautRing_pow_eq_zero_iff
/-- info: 'TopComb.ProjectionBundle.HasRank.tautRing_pow_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.tautRing_pow_eq_zero_iff

#check TopComb.ProjectionBundle.cls_dualSW_tautLine
/-- info: 'TopComb.ProjectionBundle.cls_dualSW_tautLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.cls_dualSW_tautLine

#check TopComb.ProjectionBundle.tautRing_containing_pow_ne_zero
/-- info: 'TopComb.ProjectionBundle.tautRing_containing_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.tautRing_containing_pow_ne_zero

#check TopComb.MassAssignments.exists_hyperplanes_two_pow_add
/-- info: 'TopComb.MassAssignments.exists_hyperplanes_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_hyperplanes_two_pow_add
