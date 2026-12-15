import TopComb.Index.Dihedral.NonfreeHomotopy
import TopComb.Index.Dihedral.FixedTarget
import TopComb.Index.Dihedral.HomotopyData
import TopComb.Index.Dihedral.UnshieldedHomotopy
import TopComb.Index.Dihedral.Theta0
import TopComb.Index.Dihedral.Theta1
import TopComb.Index.Dihedral.Unshielded

/-!
# Axiom audit for the dihedral zero theorem without a sign condition

The homotopy in the swap-fixed representation gives the homotopy step of Proposition 5.3 and
Remark 5.4 of arXiv:2210.15423 in the dimension range `n + 1 < 2 * m + e`. The join extension
supplies the non-free homotopy used by the two cell-degree arguments of arXiv:1509.02959. The audit
checks the homotopy construction, the cell-degree theorems with an explicit homotopy, and
the resulting zero theorems.
-/

#check @TopComb.AntipodalHomotopy.dimH_image_Icc_prod_sphere_le
/--
info: 'TopComb.AntipodalHomotopy.dimH_image_Icc_prod_sphere_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalHomotopy.dimH_image_Icc_prod_sphere_le

#check @TopComb.AntipodalHomotopy.exists_nonzero_homotopy
/--
info: 'TopComb.AntipodalHomotopy.exists_nonzero_homotopy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalHomotopy.exists_nonzero_homotopy

#check @TopComb.AntipodalHomotopy.exists_nonzero_homotopy_zero
/--
info: 'TopComb.AntipodalHomotopy.exists_nonzero_homotopy_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AntipodalHomotopy.exists_nonzero_homotopy_zero

#check @TopComb.Dihedral.diagCrdIncl_diagCrdProj
/--
info: 'TopComb.Dihedral.diagCrdIncl_diagCrdProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.diagCrdIncl_diagCrdProj

#check @TopComb.Dihedral.diagTgtIncl_eq_zero_iff
/--
info: 'TopComb.Dihedral.diagTgtIncl_eq_zero_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.diagTgtIncl_eq_zero_iff

#check @TopComb.Dihedral.tgtSwap_diagTgtIncl
/--
info: 'TopComb.Dihedral.tgtSwap_diagTgtIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.tgtSwap_diagTgtIncl

#check @TopComb.Dihedral.diagCrdNeg_involutive
/--
info: 'TopComb.Dihedral.diagCrdNeg_involutive'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.diagCrdNeg_involutive

#check @TopComb.Dihedral.tgtNeg_both_diagTgtIncl
/--
info: 'TopComb.Dihedral.tgtNeg_both_diagTgtIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.tgtNeg_both_diagTgtIncl

#check @TopComb.Dihedral.finrank_diagCrd
/--
info: 'TopComb.Dihedral.finrank_diagCrd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.finrank_diagCrd

#check @TopComb.Dihedral.continuous_diagJoinMap
/--
info: 'TopComb.Dihedral.continuous_diagJoinMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.continuous_diagJoinMap

#check @TopComb.Dihedral.joinMap_diag_eq
/--
info: 'TopComb.Dihedral.joinMap_diag_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.joinMap_diag_eq

#check @TopComb.Dihedral.diagJoinMap_neg
/--
info: 'TopComb.Dihedral.diagJoinMap_neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.diagJoinMap_neg

#check @TopComb.Dihedral.diagJoinMap_ne_zero
/--
info: 'TopComb.Dihedral.diagJoinMap_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.diagJoinMap_ne_zero

#check @TopComb.Dihedral.isJoinHomotopy_shielded
/--
info: 'TopComb.Dihedral.isJoinHomotopy_shielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.isJoinHomotopy_shielded

#check @TopComb.Dihedral.exists_joinHomotopy_unshielded
/--
info: 'TopComb.Dihedral.exists_joinHomotopy_unshielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_joinHomotopy_unshielded

#check @TopComb.Dihedral.exists_joinHomotopy_unshielded_fst
/--
info: 'TopComb.Dihedral.exists_joinHomotopy_unshielded_fst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_joinHomotopy_unshielded_fst

#check @TopComb.Dihedral.exists_zero_of_isReference₀_of_homotopy
/--
info: 'TopComb.Dihedral.exists_zero_of_isReference₀_of_homotopy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_of_isReference₀_of_homotopy

#check @TopComb.Dihedral.exists_zero_of_isReference₁_of_homotopy
/--
info: 'TopComb.Dihedral.exists_zero_of_isReference₁_of_homotopy'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_of_isReference₁_of_homotopy

#check @TopComb.Dihedral.exists_zero_of_isReference₀_unshielded
/--
info: 'TopComb.Dihedral.exists_zero_of_isReference₀_unshielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_of_isReference₀_unshielded

#check @TopComb.Dihedral.exists_zero_of_isReference₁_unshielded
/--
info: 'TopComb.Dihedral.exists_zero_of_isReference₁_unshielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_of_isReference₁_unshielded

#check @TopComb.Dihedral.exists_zero_two_pow_unshielded
/--
info: 'TopComb.Dihedral.exists_zero_two_pow_unshielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_two_pow_unshielded

#check @TopComb.Dihedral.exists_zero_two_pow_add_one_unshielded
/--
info: 'TopComb.Dihedral.exists_zero_two_pow_add_one_unshielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_two_pow_add_one_unshielded

#check @TopComb.Dihedral.exists_zero_unshielded
/--
info: 'TopComb.Dihedral.exists_zero_unshielded'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Dihedral.exists_zero_unshielded

