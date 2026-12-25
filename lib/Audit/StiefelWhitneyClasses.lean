import TopComb.StiefelWhitney.Dual
import TopComb.StiefelWhitney.Multiples

/-! # Axiom audit for the Stiefel–Whitney classes of bundles given as families of projections -/

#check @TopComb.Height.mul_apply_antidiagonal
/-- info: 'TopComb.Height.mul_apply_antidiagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Height.mul_apply_antidiagonal

#check @TopComb.ProjectionBundle.HasRank.sw
/-- info: 'TopComb.ProjectionBundle.HasRank.sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw

#check @TopComb.ProjectionBundle.HasRank.eval₂_swPoly
/-- info: 'TopComb.ProjectionBundle.HasRank.eval₂_swPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.eval₂_swPoly

#check @TopComb.ProjectionBundle.HasRank.eq_swPoly
/-- info: 'TopComb.ProjectionBundle.HasRank.eq_swPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.eq_swPoly

#check @TopComb.ProjectionBundle.HasRank.pull_sw
/-- info: 'TopComb.ProjectionBundle.HasRank.pull_sw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pull_sw

#check @TopComb.ProjectionBundle.HasRank.sw_pullback
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_pullback

#check @TopComb.ProjectionBundle.HasRank.sw_eq_of_fiberMap
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_eq_of_fiberMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_eq_of_fiberMap

#check @TopComb.ProjectionBundle.HasRank.sw_trivial
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_trivial

#check @TopComb.ProjectionBundle.sw_lineBundle
/-- info: 'TopComb.ProjectionBundle.sw_lineBundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.sw_lineBundle

#check @TopComb.ProjectionBundle.exists_partial_projMap
/-- info: 'TopComb.ProjectionBundle.exists_partial_projMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.exists_partial_projMap

#check @TopComb.ProjectionBundle.HasRank.swPoly_sum
/-- info: 'TopComb.ProjectionBundle.HasRank.swPoly_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.swPoly_sum

#check @TopComb.ProjectionBundle.HasRank.totalSW_sum
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_sum

#check @TopComb.ProjectionBundle.HasRank.sw_sum
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_sum

#check @TopComb.ProjectionBundle.HasRank.sw_sum_trivial
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_sum_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_sum_trivial

#check @TopComb.ProjectionBundle.HasRank.dualSW
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW

#check @TopComb.ProjectionBundle.HasRank.sum_sw_dualSW
/-- info: 'TopComb.ProjectionBundle.HasRank.sum_sw_dualSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sum_sw_dualSW

#check @TopComb.ProjectionBundle.HasRank.dualSW_eq_of_mul_eq_one
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_eq_of_mul_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_eq_of_mul_eq_one

#check @TopComb.ProjectionBundle.HasRank.dualSW_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_eq_zero

#check @TopComb.ProjectionBundle.HasRank.dualSW_eq_zero_of_injective
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_eq_zero_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_eq_zero_of_injective

#check @TopComb.ProjectionBundle.HasRank.totalSW_mul_dual
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_mul_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_mul_dual

#check @TopComb.ProjectionBundle.HasRank.dualSW_eq_sw_compl
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSW_eq_sw_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSW_eq_sw_compl

#check @TopComb.ProjectionBundle.HasRank.dualSeries_sum
/-- info: 'TopComb.ProjectionBundle.HasRank.dualSeries_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.dualSeries_sum

#check @TopComb.ProjectionBundle.HasRank.totalSW_copies
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_copies

#check @TopComb.ProjectionBundle.HasRank.sw_copies_line
/-- info: 'TopComb.ProjectionBundle.HasRank.sw_copies_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.sw_copies_line
