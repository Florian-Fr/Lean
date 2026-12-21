import TopComb.HW.SBFillChart

/-! The filling map with prescribed contact of the single-ball proof of Step B
(`TopComb/HW/SBFillInterp.lean`, `SBFillData.lean`, `SBFill.lean`, `SBFillChart.lean`):
definitions, and the main results with their transitive axioms. `JoinFillStmt` is proved
(`joinFillStmt`). -/

#check TopComb.HW.wDisk
#check TopComb.HW.JoinFillStmt
#check TopComb.HW.coneY
#check TopComb.HW.radExt
#check TopComb.HW.clampAt

#check TopComb.HW.exists_interp
/--
info: 'TopComb.HW.exists_interp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_interp

#check TopComb.HW.interp_apply
/--
info: 'TopComb.HW.interp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.interp_apply

#check TopComb.HW.isPLOn_radExt
/--
info: 'TopComb.HW.isPLOn_radExt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLOn_radExt

#check TopComb.HW.isPLOn_clampAt
/--
info: 'TopComb.HW.isPLOn_clampAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLOn_clampAt

#check TopComb.HW.exists_joinData
/--
info: 'TopComb.HW.exists_joinData' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_joinData

#check TopComb.HW.subsingleton_sphere_diff
/--
info: 'TopComb.HW.subsingleton_sphere_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.subsingleton_sphere_diff

#check TopComb.HW.exists_fillCore
/--
info: 'TopComb.HW.exists_fillCore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_fillCore

#check TopComb.HW.exists_joinFill
/--
info: 'TopComb.HW.exists_joinFill' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_joinFill

#check TopComb.HW.joinFillStmt
/--
info: 'TopComb.HW.joinFillStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.joinFillStmt

#check TopComb.HW.exists_wDiskChart
/--
info: 'TopComb.HW.exists_wDiskChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_wDiskChart
