module

import TopComb.Spaces.ConstraintGeneral
import TopComb.Spaces.BlockConstraint

/-! # Statement and axiom audit for the symmetric block constraints of arXiv:1809.03268 -/

#check TopComb.ConstraintGeneral.isSrMap_phi
/--
info: 'TopComb.ConstraintGeneral.isSrMap_phi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.ConstraintGeneral.isSrMap_phi

#check TopComb.ConstraintGeneral.supportBounds_of_pr_psi_eq_zero
/--
info: 'TopComb.ConstraintGeneral.supportBounds_of_pr_psi_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.ConstraintGeneral.supportBounds_of_pr_psi_eq_zero

#check TopComb.ConstraintGeneral.phi_eq_zero_of_supportBounds
/--
info: 'TopComb.ConstraintGeneral.phi_eq_zero_of_supportBounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.ConstraintGeneral.phi_eq_zero_of_supportBounds

#check TopComb.ConstraintGeneral.phi_smul
/--
info: 'TopComb.ConstraintGeneral.phi_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.ConstraintGeneral.phi_smul

#check TopComb.BlockConstraint.isSrMap_phi
/--
info: 'TopComb.BlockConstraint.isSrMap_phi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.BlockConstraint.isSrMap_phi

#check TopComb.BlockConstraint.phi_eq_zero_iff
/--
info: 'TopComb.BlockConstraint.phi_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.BlockConstraint.phi_eq_zero_iff

#check TopComb.BlockConstraint.phi_smul
/--
info: 'TopComb.BlockConstraint.phi_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.BlockConstraint.phi_smul

#check TopComb.BlockSupportBounds.sum_le
/--
info: 'TopComb.BlockSupportBounds.sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.BlockSupportBounds.sum_le

#check TopComb.BlockSupportBounds.lower_of_sum_eq
/--
info: 'TopComb.BlockSupportBounds.lower_of_sum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TopComb.BlockSupportBounds.lower_of_sum_eq
