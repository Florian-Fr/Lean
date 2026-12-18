import TopComb.Cohomology.Grassmann.TwoInFour
import TopComb.Cohomology.Grassmann.TwoInEight
import TopComb.Cohomology.Grassmann.ModTwoAlternant

/-! # Axiom audit of Grassmannian orientation heights -/

#check @TopComb.Geometry.sphereOrientedLines_neg
/-- info: 'TopComb.Geometry.sphereOrientedLines_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.sphereOrientedLines_neg

#check @TopComb.Geometry.orientedPlucker_deck
/-- info: 'TopComb.Geometry.orientedPlucker_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.orientedPlucker_deck

#check @TopComb.Geometry.orientedPlucker_injective
/-- info: 'TopComb.Geometry.orientedPlucker_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.orientedPlucker_injective

#check @TopComb.Geometry.grassmann_orientation_indexLE_choose
/-- info: 'TopComb.Geometry.grassmann_orientation_indexLE_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_indexLE_choose

#check @TopComb.Geometry.orientedOrthogonalPlane_proj
/-- info: 'TopComb.Geometry.orientedOrthogonalPlane_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.orientedOrthogonalPlane_proj

#check @TopComb.Geometry.orientedOrthogonalPlane_deck
/-- info: 'TopComb.Geometry.orientedOrthogonalPlane_deck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.orientedOrthogonalPlane_deck

#check @TopComb.Geometry.grassmannOrientationClass_pull_duality
/-- info: 'TopComb.Geometry.grassmannOrientationClass_pull_duality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationClass_pull_duality

#check @TopComb.Geometry.grassmann_orientation_powers_max
/-- info: 'TopComb.Geometry.grassmann_orientation_powers_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_powers_max

#check @TopComb.Geometry.grassmann_orientation_ht_dual
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_dual

#check @TopComb.Geometry.grassmann_orientation_ht_lines
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_lines

#check @TopComb.Geometry.grassmann_orientation_ht_hyperplanes
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_hyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_hyperplanes

#check @TopComb.Geometry.grassmann_orientation_ht_fullRank
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_fullRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_fullRank

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_mem_annihilator
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_mem_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_mem_annihilator

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_mem_annihilator_two
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_mem_annihilator_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_mem_annihilator_two

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_notMem_annihilator_two
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_notMem_annihilator_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_notMem_annihilator_two

#check @TopComb.Geometry.grassmann_orientation_indexLE_two_four
/-- info: 'TopComb.Geometry.grassmann_orientation_indexLE_two_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_indexLE_two_four

#check @TopComb.Geometry.grassmann_orientation_ht_two_four
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_two_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_two_four

#check @TopComb.Geometry.grassmann_orientation_indexLE_two_eight
/-- info: 'TopComb.Geometry.grassmann_orientation_indexLE_two_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_indexLE_two_eight

#check @TopComb.Geometry.grassmann_orientation_ht_two_eight
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_two_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_two_eight

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_two
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_two

#check @TopComb.Geometry.ModTwoAlternant.completeRelationsTwo_le_annihilator
/-- info: 'TopComb.Geometry.ModTwoAlternant.completeRelationsTwo_le_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.completeRelationsTwo_le_annihilator

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_completeRelationsTwo
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_completeRelationsTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_completeRelationsTwo
