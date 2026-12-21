module

import TopComb.HW.SBBallPrelim
import TopComb.HW.SBBallCone
import TopComb.HW.SBBall

/-! # Axiom audit of the library: Step B by the single ball, Lemma 3

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWSB7.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636) by the single-ball proof: Lemma 3,
one ball (`HW/SBBallPrelim.lean`, `HW/SBBallCone.lean`, `HW/SBBall.lean`).
`TriangFullFamilyStmt` is a statement; `exists_oneBall` takes it and Lemma 1
(`SignedCutBallStmt`) as hypotheses. -/

/-! ### Tools (`HW/SBBallPrelim.lean`) -/

#check @TopComb.HW.isPLBallE_closedBall_of_pos
/--
info: 'TopComb.HW.isPLBallE_closedBall_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLBallE_closedBall_of_pos

#check @TopComb.HW.plBoundary_closedBall_of_pos
/--
info: 'TopComb.HW.plBoundary_closedBall_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plBoundary_closedBall_of_pos

#check @TopComb.HW.isCompactPolyhedron_sphere_of_pos
/--
info: 'TopComb.HW.isCompactPolyhedron_sphere_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_sphere_of_pos

#check @TopComb.HW.isCompactPolyhedron_closedBall_of_pos
/--
info: 'TopComb.HW.isCompactPolyhedron_closedBall_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_closedBall_of_pos

#check @TopComb.HW.isCompactPolyhedron_face'
/--
info: 'TopComb.HW.isCompactPolyhedron_face'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_face'

#check @TopComb.HW.disjoint_openFace_face
/--
info: 'TopComb.HW.disjoint_openFace_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_openFace_face

#check @TopComb.HW.mem_plBoundary_face_iff
/--
info: 'TopComb.HW.mem_plBoundary_face_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_plBoundary_face_iff

#check @TopComb.HW.plBoundary_image_face
/--
info: 'TopComb.HW.plBoundary_image_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.plBoundary_image_face

#check @TopComb.HW.disjoint_image_openFace_facets
/--
info: 'TopComb.HW.disjoint_image_openFace_facets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_image_openFace_facets

#check @TopComb.HW.disjoint_image_openFace_image
/--
info: 'TopComb.HW.disjoint_image_openFace_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_image_openFace_image

#check @TopComb.HW.exists_leftInvOn
/--
info: 'TopComb.HW.exists_leftInvOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_leftInvOn

#check @TopComb.HW.dimLE_inter_preimage
/--
info: 'TopComb.HW.dimLE_inter_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_inter_preimage

#check @TopComb.HW.coneSet_diff_subset_openFace
/--
info: 'TopComb.HW.coneSet_diff_subset_openFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.coneSet_diff_subset_openFace

#check @TopComb.HW.isPLCone_coneSet
/--
info: 'TopComb.HW.isPLCone_coneSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLCone_coneSet

#check @TopComb.HW.triangulates_subcomplexIn
/--
info: 'TopComb.HW.triangulates_subcomplexIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.triangulates_subcomplexIn

#check @TopComb.HW.subcomplexIn_mono
/--
info: 'TopComb.HW.subcomplexIn_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.subcomplexIn_mono

#check @TopComb.IsPLCone.image
/-- info: 'TopComb.IsPLCone.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPLCone.image

/-! ### The generic cones (`HW/SBBallCone.lean`) -/

#check @TopComb.HW.exists_sheetCone
/--
info: 'TopComb.HW.exists_sheetCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_sheetCone

#check @TopComb.HW.exists_ambientCone
/--
info: 'TopComb.HW.exists_ambientCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_ambientCone

/-! ### Lemma 3 (`HW/SBBall.lean`) -/

#check @TopComb.HW.TriangFullFamilyStmt

#check @TopComb.HW.properBall_section
/--
info: 'TopComb.HW.properBall_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.properBall_section

#check @TopComb.HW.exists_contact_image
/--
info: 'TopComb.HW.exists_contact_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_contact_image

#check @TopComb.HW.exists_oneBall
/-- info: 'TopComb.HW.exists_oneBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_oneBall
