import TopComb.Cohomology.Grassmann.Stong
import TopComb.Cohomology.Grassmann.WronskianBound

/-! # Axiom audit for Stong's height formula and the geometric and polynomial bounds -/

#check @TopComb.Geometry.grassmann_orientation_ht_eq
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_eq

#check @TopComb.Geometry.grassmann_orientation_mono_ne_zero_iff
/-- info: 'TopComb.Geometry.grassmann_orientation_mono_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_mono_ne_zero_iff

#check @TopComb.Geometry.grassmann_orientation_ht_min
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_min

#check @TopComb.Geometry.grassmann_orientation_ht_interior
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_interior

#check @TopComb.Geometry.grassmann_orientation_interior_vanish
/-- info: 'TopComb.Geometry.grassmann_orientation_interior_vanish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_interior_vanish

#check @TopComb.Geometry.grassmann_orientation_ht_interior_lower
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_interior_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_interior_lower

#check @TopComb.Geometry.mono_grassmann_ne_zero_of_alternant
/-- info: 'TopComb.Geometry.mono_grassmann_ne_zero_of_alternant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.mono_grassmann_ne_zero_of_alternant

#check @TopComb.Geometry.projective_eval_ne_zero
/-- info: 'TopComb.Geometry.projective_eval_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.projective_eval_ne_zero

#check @TopComb.Geometry.ModTwoAlternant.cut_vandermonde
/-- info: 'TopComb.Geometry.ModTwoAlternant.cut_vandermonde' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.cut_vandermonde

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_interior
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_ne_zero_iff_interior

#check @TopComb.Geometry.ModTwoAlternant.sum_X_pow_notMem_annihilator_interior
/-- info: 'TopComb.Geometry.ModTwoAlternant.sum_X_pow_notMem_annihilator_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ModTwoAlternant.sum_X_pow_notMem_annihilator_interior

#check @TopComb.Geometry.independent_lines
/-- info: 'TopComb.Geometry.independent_lines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.independent_lines

#check @TopComb.Geometry.grassmannOrientationClass_three_pow_pred_zero
/-- info: 'TopComb.Geometry.grassmannOrientationClass_three_pow_pred_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationClass_three_pow_pred_zero

#check @TopComb.Geometry.grassmannOrientationClass_two_pow_pred_zero
/-- info: 'TopComb.Geometry.grassmannOrientationClass_two_pow_pred_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationClass_two_pow_pred_zero

#check @TopComb.Geometry.grassmannOrientationClass_pow_two_zero
/-- info: 'TopComb.Geometry.grassmannOrientationClass_pow_two_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationClass_pow_two_zero

#check @TopComb.Geometry.planeBase_injective
/-- info: 'TopComb.Geometry.planeBase_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.planeBase_injective

#check @TopComb.Geometry.flagPlaneIn_injective
/-- info: 'TopComb.Geometry.flagPlaneIn_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.flagPlaneIn_injective

#check @TopComb.Geometry.pull_orientation_split
/-- info: 'TopComb.Geometry.pull_orientation_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.pull_orientation_split

#check @TopComb.Geometry.three_charts
/-- info: 'TopComb.Geometry.three_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.three_charts

#check @TopComb.Geometry.three_orthogonal
/-- info: 'TopComb.Geometry.three_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.three_orthogonal

#check @TopComb.Geometry.projective_pull_injective
/-- info: 'TopComb.Geometry.projective_pull_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.projective_pull_injective

#check @TopComb.Geometry.projective_leray_hirsch
/-- info: 'TopComb.Geometry.projective_leray_hirsch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.projective_leray_hirsch

#check @TopComb.Geometry.ProjectiveChart.exists_chart
/-- info: 'TopComb.Geometry.ProjectiveChart.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.ProjectiveChart.exists_chart

#check @TopComb.Geometry.pull_flagPlaneIn
/-- info: 'TopComb.Geometry.pull_flagPlaneIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.pull_flagPlaneIn

#check @TopComb.Geometry.mono_grassmannOrientationClass_two_ne_zero
/-- info: 'TopComb.Geometry.mono_grassmannOrientationClass_two_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.mono_grassmannOrientationClass_two_ne_zero

#check @TopComb.Geometry.le_grassmannOrientationHeight_iff
/-- info: 'TopComb.Geometry.le_grassmannOrientationHeight_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.le_grassmannOrientationHeight_iff

#check @TopComb.Geometry.grassmannOrientationHeight_mono
/-- info: 'TopComb.Geometry.grassmannOrientationHeight_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationHeight_mono

#check @TopComb.Geometry.grassmannOrientationHeight_log_lower
/-- info: 'TopComb.Geometry.grassmannOrientationHeight_log_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmannOrientationHeight_log_lower

#check @TopComb.Geometry.grassmann_orientation_indexLE_dim
/-- info: 'TopComb.Geometry.grassmann_orientation_indexLE_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_indexLE_dim

#check @TopComb.Geometry.grassmann_orientation_ht_le_dim
/-- info: 'TopComb.Geometry.grassmann_orientation_ht_le_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Geometry.grassmann_orientation_ht_le_dim

#check @TopComb.ProjectiveConf.power_eq_zero_fl
/-- info: 'TopComb.ProjectiveConf.power_eq_zero_fl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.power_eq_zero_fl

#check @TopComb.ProjectiveConf.triple_cover
/-- info: 'TopComb.ProjectiveConf.triple_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.triple_cover

#check @TopComb.ProjectiveConf.power_eq_zero_triple
/-- info: 'TopComb.ProjectiveConf.power_eq_zero_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectiveConf.power_eq_zero_triple
