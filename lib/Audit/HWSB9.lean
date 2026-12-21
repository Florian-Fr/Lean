import TopComb.HW.SBMain
import TopComb.HW.SBFinal

/-! The move, the step and the assembly of the single-ball proof of Step B
(`TopComb/HW/SBMoveBall.lean`, `SBMove.lean`): Lemma 4 in ball-pair form (`exists_ballFill`,
from `FillEmbStmt`), the hypothesis `TriangFullFamilyStmt` of `exists_oneBall`, the move
(`ballMoveStmt_of : FillEmbStmt → BallMoveStmt`), the induction step (`prop7_core`,
`HW/SBStep.lean`), and the assembly (`HW/SBMain.lean`): `WeberProp7Stmt`, `FKTStmt` in the range
and `WeberStmt`, with `SignedPullbackStmt` and `SimplicialTriStmt` as the only
hypotheses. -/

#check TopComb.HW.triangFullFamilyStmt
/--
info: 'TopComb.HW.triangFullFamilyStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.triangFullFamilyStmt

#check TopComb.HW.exists_cubeChart
/--
info: 'TopComb.HW.exists_cubeChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_cubeChart

#check TopComb.HW.plBoundary_inter_eq
/--
info: 'TopComb.HW.plBoundary_inter_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plBoundary_inter_eq

#check TopComb.HW.exists_ballFill
/--
info: 'TopComb.HW.exists_ballFill' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_ballFill

#check TopComb.HW.BallMoveStmt

#check TopComb.HW.isPiecewiseAffineOn_of_eq_id
/--
info: 'TopComb.HW.isPiecewiseAffineOn_of_eq_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPiecewiseAffineOn_of_eq_id

#check TopComb.HW.ballMoveStmt_of
/--
info: 'TopComb.HW.ballMoveStmt_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.ballMoveStmt_of

#check TopComb.HW.isCompact_image_starSet
/--
info: 'TopComb.HW.isCompact_image_starSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompact_image_starSet

#check TopComb.HW.prop7_core
/--
info: 'TopComb.HW.prop7_core' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.prop7_core

#check TopComb.HW.exists_genPos_clean
/--
info: 'TopComb.HW.exists_genPos_clean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_genPos_clean

#check TopComb.HW.weberProp7Stmt_of_pullback
/--
info: 'TopComb.HW.weberProp7Stmt_of_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberProp7Stmt_of_pullback

#check TopComb.HW.fktStmt_of_prop7
/--
info: 'TopComb.HW.fktStmt_of_prop7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fktStmt_of_prop7

#check TopComb.HW.fktStmt_of_pullback
/--
info: 'TopComb.HW.fktStmt_of_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fktStmt_of_pullback

#check TopComb.HW.weberStmt_of_pullback
/--
info: 'TopComb.HW.weberStmt_of_pullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberStmt_of_pullback

#check TopComb.HW.signedPullbackStmt
/--
info: 'TopComb.HW.signedPullbackStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.signedPullbackStmt

#check TopComb.HW.simplicialTriStmt
/--
info: 'TopComb.HW.simplicialTriStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.simplicialTriStmt

#check TopComb.HW.weberProp7Stmt
/--
info: 'TopComb.HW.weberProp7Stmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberProp7Stmt

#check TopComb.HW.fktStmt
/--
info: 'TopComb.HW.fktStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fktStmt

#check TopComb.HW.weberStmt
/--
info: 'TopComb.HW.weberStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weberStmt
