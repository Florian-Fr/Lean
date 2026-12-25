module

import TopComb.StiefelWhitney.TwoRegular
import TopComb.WreathSquare.DiagonalClasses

/-! # Axiom audit of the library: tensor products with line bundles and wreath squares of bundles

Prints the statements on the classes of `E ⊗ L`, on the bundle `S²E` over `(X × X × S^k)/±`, on its
classes on the fibres and on the diagonal, and on two-regular maps. Checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/WreathSquareBundle.lean`. -/

#check @TopComb.ProjectionBundle.finrank_ge_of_linearIndependent
/-- info: 'TopComb.ProjectionBundle.finrank_ge_of_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.finrank_ge_of_linearIndependent

#check @TopComb.ProjectionBundle.finrank_ge_of_twoRegular
/-- info: 'TopComb.ProjectionBundle.finrank_ge_of_twoRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.finrank_ge_of_twoRegular

#check @TopComb.ProjectionBundle.sw_canonicalLine
/-- info: 'TopComb.ProjectionBundle.sw_canonicalLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.sw_canonicalLine

#check @TopComb.ProjectionBundle.HasRank.pullRing_totalSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_totalSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_totalSW

#check @TopComb.ProjectionBundle.FiberMap.desc
/-- info: 'TopComb.ProjectionBundle.FiberMap.desc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.FiberMap.desc

#check @TopComb.ProjectionBundle.FiberMap.desc_op_apply
/-- info: 'TopComb.ProjectionBundle.FiberMap.desc_op_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.FiberMap.desc_op_apply

#check @TopComb.ProjectionBundle.pull_untwistProj
/-- info: 'TopComb.ProjectionBundle.pull_untwistProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.pull_untwistProj

#check @TopComb.ProjectionBundle.HasRank.swPoly_twist
/-- info: 'TopComb.ProjectionBundle.HasRank.swPoly_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.swPoly_twist

#check @TopComb.ProjectionBundle.HasRank.totalSW_twist
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_twist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_twist

#check @TopComb.ProjectionBundle.mem_fiber_wreath
/-- info: 'TopComb.ProjectionBundle.mem_fiber_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.mem_fiber_wreath

#check @TopComb.ProjectionBundle.HasRank.wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.wreath

#check @TopComb.ProjectionBundle.isFiberIsom_wreathUnit
/-- info: 'TopComb.ProjectionBundle.isFiberIsom_wreathUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.isFiberIsom_wreathUnit

#check @TopComb.ProjectionBundle.wreathDesc
/-- info: 'TopComb.ProjectionBundle.wreathDesc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.wreathDesc

#check @TopComb.ProjectionBundle.wreathMap
/-- info: 'TopComb.ProjectionBundle.wreathMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.wreathMap

#check @TopComb.ProjectionBundle.HasRank.pullRing_totalSW_wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_totalSW_wreath

#check @TopComb.ProjectionBundle.HasRank.pullRing_mapSphere_totalSW_wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_mapSphere_totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_mapSphere_totalSW_wreath

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath_eq
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_eq

#check @TopComb.ProjectionBundle.HasRank.pullRing_fibre_totalSW_wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_fibre_totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_fibre_totalSW_wreath

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath_sum
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_sum

#check @TopComb.ProjectionBundle.totalSW_wreath_trivial
/-- info: 'TopComb.ProjectionBundle.totalSW_wreath_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.totalSW_wreath_trivial

#check @TopComb.ProjectionBundle.mem_fiber_diagonalTwist
/-- info: 'TopComb.ProjectionBundle.mem_fiber_diagonalTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.mem_fiber_diagonalTwist

#check @TopComb.ProjectionBundle.diagonalMap
/-- info: 'TopComb.ProjectionBundle.diagonalMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.diagonalMap

#check @TopComb.ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_diagonal_totalSW_wreath

#check @TopComb.ProjectionBundle.HasRank.normalizedSW
/-- info: 'TopComb.ProjectionBundle.HasRank.normalizedSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.normalizedSW

#check @TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow
/-- info: 'TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.totalSW_wreath_mul_pow

#check @TopComb.ProjectionBundle.HasRank.pullRing_normalizedSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_normalizedSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_normalizedSW

#check @TopComb.ProjectionBundle.HasRank.pull_inclusion_normalizedSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pull_inclusion_normalizedSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pull_inclusion_normalizedSW

#check @TopComb.ProjectionBundle.HasRank.pullRing_diagonal_normalizedSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_diagonal_normalizedSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_diagonal_normalizedSW

#check @TopComb.ProjectionBundle.HasRank.pull_diagonal_normalizedSW_eq_zero
/-- info: 'TopComb.ProjectionBundle.HasRank.pull_diagonal_normalizedSW_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pull_diagonal_normalizedSW_eq_zero

#check @TopComb.ProjectionBundle.HasRank.pullRing_fibre_normalizedSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pullRing_fibre_normalizedSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pullRing_fibre_normalizedSW

#check @TopComb.ProjectionBundle.HasRank.pull_fibre_normalizedSW
/-- info: 'TopComb.ProjectionBundle.HasRank.pull_fibre_normalizedSW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ProjectionBundle.HasRank.pull_fibre_normalizedSW

#check @TopComb.WreathSquare.one_add_pow_mul_apply
/-- info: 'TopComb.WreathSquare.one_add_pow_mul_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WreathSquare.one_add_pow_mul_apply
