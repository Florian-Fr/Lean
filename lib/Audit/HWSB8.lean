import TopComb.HW.SBInjFillMain

/-! The injective filling of the single-ball proof of Step B (`TopComb/HW/SBInjFill.lean`,
`SBInjFillGP.lean`, `SBInjFillMain.lean`): definitions, and the main results with their
transitive axioms. `InjFillStmt` is proved from Lemma 1 for balls (`SignedCutBallStmt`) and the
facts `SignedPullbackStmt`, `SimplicialTriStmt`, taken as explicit hypotheses
(`injFillStmt_of`); with `joinFillStmt` this gives Lemma 4 in the cube model
(`fillEmbStmt_of_signedCut`). -/

#check TopComb.HW.InjFillStmt
#check TopComb.HW.SignedPullbackStmt
#check TopComb.HW.SimplicialTriStmt
#check TopComb.HW.FillEmbStmt

#check TopComb.HW.isCompactPolyhedron_wDisk
/--
info: 'TopComb.HW.isCompactPolyhedron_wDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_wDisk

#check TopComb.HW.convex_wDisk
/--
info: 'TopComb.HW.convex_wDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.convex_wDisk

#check TopComb.HW.dimLE_wDisk
/--
info: 'TopComb.HW.dimLE_wDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_wDisk

#check TopComb.HW.isPLCone_coneSet_of_isConeInjective
/--
info: 'TopComb.HW.isPLCone_coneSet_of_isConeInjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPLCone_coneSet_of_isConeInjective

#check TopComb.HW.norm_sum_lt_one
/--
info: 'TopComb.HW.norm_sum_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.norm_sum_lt_one

#check TopComb.HW.finrank_inf_comap_le
/--
info: 'TopComb.HW.finrank_inf_comap_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.finrank_inf_comap_le

#check TopComb.HW.dimLE_convexHull_inter_preimage
/--
info: 'TopComb.HW.dimLE_convexHull_inter_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_convexHull_inter_preimage

#check TopComb.HW.exists_derived_full_subdiv
/--
info: 'TopComb.HW.exists_derived_full_subdiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_derived_full_subdiv

#check TopComb.HW.nonempty_of_mem_convexHull
/--
info: 'TopComb.HW.nonempty_of_mem_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.nonempty_of_mem_convexHull

#check TopComb.HW.isPiecewiseAffineOn_of_affOn
/--
info: 'TopComb.HW.isPiecewiseAffineOn_of_affOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isPiecewiseAffineOn_of_affOn

#check TopComb.HW.card_le_of_mem_faces
/--
info: 'TopComb.HW.card_le_of_mem_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.card_le_of_mem_faces

#check TopComb.HW.exists_fillTri
/--
info: 'TopComb.HW.exists_fillTri' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_fillTri

#check TopComb.HW.injOn_convexHull_of_relGeneric
/--
info: 'TopComb.HW.injOn_convexHull_of_relGeneric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injOn_convexHull_of_relGeneric

#check TopComb.HW.exists_singSet_cover
/--
info: 'TopComb.HW.exists_singSet_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_singSet_cover

#check TopComb.HW.exists_injFill_gp
/--
info: 'TopComb.HW.exists_injFill_gp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_injFill_gp

#check TopComb.HW.exists_injFill_cones
/--
info: 'TopComb.HW.exists_injFill_cones' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_injFill_cones

#check TopComb.HW.exists_emb_of_signedCut
/--
info: 'TopComb.HW.exists_emb_of_signedCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_emb_of_signedCut

#check TopComb.HW.injFillStmt_of
/--
info: 'TopComb.HW.injFillStmt_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injFillStmt_of

#check TopComb.HW.fillEmbStmt_of
/--
info: 'TopComb.HW.fillEmbStmt_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fillEmbStmt_of

#check TopComb.HW.fillEmbStmt_of_signedCut
/--
info: 'TopComb.HW.fillEmbStmt_of_signedCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.fillEmbStmt_of_signedCut
