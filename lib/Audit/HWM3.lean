module

-- A `module`, so that only the public part of each imported module is mapped.
-- `#print axioms` still sees every proof.

import TopComb.HW.GlobalRelUnknot
import TopComb.HW.GlobalBall
import TopComb.HW.ReapproxND
import TopComb.HW.Global
import TopComb.HW.StepA

/-! # Axiom audit: Haefliger–Weber, the nondegenerate globalization

Axiom audit of the nondegenerate globalization: `NondegAEStmt` from `PWZStdWRStmt` (`nondegAE`,
`nondegAE_of`, `HW/Global.lean`), the proof of `ReapproxNDStmt` (`HW/Reapprox*.lean`), the
nondegenerate cell step (`HW/GlobalStep.lean`), the embedded local step and the completion
(`HW/GlobalLocal.lean`), the ambient move (`HW/GlobalMove.lean`), relative PL unknotting in the
cube (`HW/GlobalRelUnknot.lean`) and the Ball Lemma with PL charts (`HW/GlobalBall.lean`). For
each main result (28 here), a `#guard_msgs` check that its axioms are only `propext`,
`Classical.choice` and `Quot.sound`. Run as `lake env lean -DwarningAsError=true Audit/HWM3.lean`.
-/

-- Relative PL unknotting in the cube.

#check TopComb.HW.exists_relUnknot_cube

/-- info: 'TopComb.HW.exists_relUnknot_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_relUnknot_cube

#check TopComb.HW.isProperBallPair_image_cube

/-- info: 'TopComb.HW.isProperBallPair_image_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.isProperBallPair_image_cube

#check TopComb.HW.exists_plInverse_cube

/-- info: 'TopComb.HW.exists_plInverse_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_plInverse_cube

-- The Ball Lemma with PL charts.

#check TopComb.HW.exists_ballData_pl

/-- info: 'TopComb.HW.exists_ballData_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_ballData_pl

#check TopComb.HW.exists_plHomeo_gauge_pl

/-- info: 'TopComb.HW.exists_plHomeo_gauge_pl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_plHomeo_gauge_pl

-- The interface of re-approximation keeping nondegeneracy (a statement, no axioms to check).

#check TopComb.HW.ReapproxNDStmt

-- Interface I3 and the nondegenerate globalization.

#check TopComb.HW.NondegAEStmt

#check TopComb.HW.nondegAE_of

/-- info: 'TopComb.HW.nondegAE_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.nondegAE_of

#check TopComb.HW.exists_nondeg_fr_mem_Ydel

/-- info: 'TopComb.HW.exists_nondeg_fr_mem_Ydel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_nondeg_fr_mem_Ydel

#check TopComb.HW.exists_start

/-- info: 'TopComb.HW.exists_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_start

#check TopComb.HW.HInv.exists_close

/-- info: 'TopComb.HW.HInv.exists_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.HInv.exists_close

#check TopComb.HW.HInv.stepND

/-- info: 'TopComb.HW.HInv.stepND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.HInv.stepND

#check TopComb.HW.sep_of_two

/-- info: 'TopComb.HW.sep_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.sep_of_two

#check TopComb.HW.HInv.congr_space

/-- info: 'TopComb.HW.HInv.congr_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.HInv.congr_space

#check TopComb.HW.exists_local_emb

/-- info: 'TopComb.HW.exists_local_emb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_local_emb

#check TopComb.HW.exists_completion_fin

/-- info: 'TopComb.HW.exists_completion_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_completion_fin

#check TopComb.HW.exists_move

/-- info: 'TopComb.HW.exists_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_move

#check TopComb.HW.exists_cubeMove

/-- info: 'TopComb.HW.exists_cubeMove' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_cubeMove

#check TopComb.HW.movedMap_isPLOn_injOn

/-- info: 'TopComb.HW.movedMap_isPLOn_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.movedMap_isPLOn_injOn

#check TopComb.HW.isPiecewiseAffineOn_iUnion

/-- info: 'TopComb.HW.isPiecewiseAffineOn_iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.isPiecewiseAffineOn_iUnion

-- Re-approximation keeping nondegeneracy, and I3 from `PWZStdWRStmt` alone.

#check TopComb.HW.nondegAE

/-- info: 'TopComb.HW.nondegAE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.nondegAE

#check TopComb.HW.reapproxND

/-- info: 'TopComb.HW.reapproxND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.reapproxND

#check TopComb.HW.exists_plInverse

/-- info: 'TopComb.HW.exists_plInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_plInverse

#check TopComb.HW.exists_flat

/-- info: 'TopComb.HW.exists_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_flat

#check TopComb.HW.exists_generic_near

/-- info: 'TopComb.HW.exists_generic_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_generic_near

#check TopComb.HW.exists_lipschitz_interp

/-- info: 'TopComb.HW.exists_lipschitz_interp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_lipschitz_interp

#check TopComb.HW.exists_lowerBound_sub

/-- info: 'TopComb.HW.exists_lowerBound_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.exists_lowerBound_sub

#check TopComb.HW.card_le_of_affMap

/-- info: 'TopComb.HW.card_le_of_affMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.card_le_of_affMap

#check TopComb.HW.localSign_ne_zero_of_finite

/-- info: 'TopComb.HW.localSign_ne_zero_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.localSign_ne_zero_of_finite

#check TopComb.HW.FlatData.isGP

/-- info: 'TopComb.HW.FlatData.isGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.FlatData.isGP

#check TopComb.HW.FlatData.isStrongGP

/-- info: 'TopComb.HW.FlatData.isStrongGP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.FlatData.isStrongGP

/-- info: 'TopComb.HW.nondegAEStmt_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HW.nondegAEStmt_of_le
