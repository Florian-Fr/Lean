module

import TopComb.WreathSquare.TotalClass

/-!
Axiom audit of the library: the Stiefel–Whitney classes of the wreath square of a vector bundle, the
splitting of a bundle over its projective bundle, and the universal bundle over the Grassmannian.
-/

#check @TopComb.ProjectionBundle.tautSplitMap
/-- info: 'TopComb.ProjectionBundle.tautSplitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.tautSplitMap

#check @TopComb.ProjectionBundle.HasRank.tautCompl
/-- info: 'TopComb.ProjectionBundle.HasRank.tautCompl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.tautCompl

#check @TopComb.ProjectionBundle.HasRank.finite_cohomology_projective
/-- info: 'TopComb.ProjectionBundle.HasRank.finite_cohomology_projective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.finite_cohomology_projective

#check @TopComb.ProjectionBundle.HasRank.pullback_classify
/-- info: 'TopComb.ProjectionBundle.HasRank.pullback_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullback_classify

#check @TopComb.ProjectionBundle.Grassmannian.finite_cohomology
/-- info: 'TopComb.ProjectionBundle.Grassmannian.finite_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.Grassmannian.finite_cohomology

#check @TopComb.WreathSquare.pullRing_fibre_transferProd
/-- info: 'TopComb.WreathSquare.pullRing_fibre_transferProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pullRing_fibre_transferProd

#check @TopComb.WreathSquare.pullRing_diagonal_transferProd
/-- info: 'TopComb.WreathSquare.pullRing_diagonal_transferProd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pullRing_diagonal_transferProd

#check @TopComb.WreathSquare.pullRing_fibre_classSum
/-- info: 'TopComb.WreathSquare.pullRing_fibre_classSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pullRing_fibre_classSum

#check @TopComb.WreathSquare.pullRing_diagonal_classSum
/-- info: 'TopComb.WreathSquare.pullRing_diagonal_classSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.pullRing_diagonal_classSum

#check @TopComb.WreathSquare.eq_of_compatible
/-- info: 'TopComb.WreathSquare.eq_of_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.eq_of_compatible

#check @TopComb.WreathSquare.powerOp_ne_zero
/-- info: 'TopComb.WreathSquare.powerOp_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.powerOp_ne_zero

#check @TopComb.ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath_eq
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath_eq

#check @TopComb.ProjectionBundle.HasRank.sum_sq_sw_eq
/-- info: 'TopComb.ProjectionBundle.HasRank.sum_sq_sw_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sum_sq_sw_eq

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath_eq_sum_choose
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_eq_sum_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_eq_sum_choose

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath_line
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_line

#check @TopComb.ProjectionBundle.HasRank.sw_one_wreath_line
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_one_wreath_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_one_wreath_line

#check @TopComb.ProjectionBundle.HasRank.sw_wreath_top
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_wreath_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_wreath_top

#check @TopComb.ProjectionBundle.HasRank.sw_wreath_top_ne_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_wreath_top_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_wreath_top_ne_zero

#check @TopComb.ProjectionBundle.HasRank.sw_wreath_top_eq_zero_iff
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_wreath_top_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_wreath_top_eq_zero_iff
