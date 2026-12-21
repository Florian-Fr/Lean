module

import TopComb.Unknot.SignedCut
import TopComb.Unknot.SignedCutBase
import TopComb.Unknot.SignedCutBall
import TopComb.Unknot.SignedCutInduct
import TopComb.Unknot.SignedCutStar
import TopComb.Unknot.SignedCutLink
import TopComb.Unknot.SignedCutExchange
import TopComb.Unknot.SignedCutFamily
import TopComb.Unknot.SignedCutPullback

/-! # Axiom audit of the library: signed cuts (Lemma 1 of the single-ball proof, first part)

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWSB1.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

For the single-ball proof of Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636): the
definitions and statements of Lemma 1, its facts on simplices, the case without zero vertices,
and the ball case from the sphere case; the induction on the zero vertices; the star exchange,
the link of an embedded cone at a base vertex, and Lemma 1 in full (`signedCutSphereStmt`,
`signedCutBallStmt`); full
triangulations of finite families (`triangFullFamily`), the pullback of a signed function
(`signedPullback`) and the simplicial triangulations for it (`simplicialTri`).
`SignedCutSphereStmt m`, `SignedCutBallStmt`, `SignedCutExchangeStmt m`, `TriangFullFamilyStmt`,
`SignedPullbackStmt` and `SimplicialTriStmt` are statements (`Prop`s), proved here. -/

#check @TopComb.IsPLCone
#check @TopComb.IsFullSub
#check @TopComb.IsSignedFn
#check @TopComb.SignedCutSphereStmt
#check @TopComb.SignedCutBallStmt
#check @TopComb.SignedCutExchangeStmt

#check @TopComb.IsPLCone.nonempty
/--
info: 'TopComb.IsPLCone.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPLCone.nonempty

#check @TopComb.IsPLCone.of_pairPLHomeomorphic
/--
info: 'TopComb.IsPLCone.of_pairPLHomeomorphic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPLCone.of_pairPLHomeomorphic

#check @TopComb.IsPLCone.exists_collapses
/--
info: 'TopComb.IsPLCone.exists_collapses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPLCone.exists_collapses

#check @TopComb.IsFullSub.subset_space
/--
info: 'TopComb.IsFullSub.subset_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullSub.subset_space

#check @TopComb.IsFullSub.convexHull_subset
/--
info: 'TopComb.IsFullSub.convexHull_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullSub.convexHull_subset

#check @TopComb.IsFullSub.exists_face
/--
info: 'TopComb.IsFullSub.exists_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullSub.exists_face

#check @TopComb.IsFullSub.restrict
/--
info: 'TopComb.IsFullSub.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullSub.restrict

#check @TopComb.IsSignedFn.exists_weights
/--
info: 'TopComb.IsSignedFn.exists_weights' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.exists_weights

#check @TopComb.IsSignedFn.mem_Icc
/--
info: 'TopComb.IsSignedFn.mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.mem_Icc

#check @TopComb.IsSignedFn.eq_zero_of_mem
/--
info: 'TopComb.IsSignedFn.eq_zero_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.eq_zero_of_mem

#check @TopComb.IsSignedFn.pos_of_mem
/--
info: 'TopComb.IsSignedFn.pos_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.pos_of_mem

#check @TopComb.IsSignedFn.nonneg_of_mem
/--
info: 'TopComb.IsSignedFn.nonneg_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.nonneg_of_mem

#check @TopComb.IsSignedFn.mem_of_nonneg
/--
info: 'TopComb.IsSignedFn.mem_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.mem_of_nonneg

#check @TopComb.IsSignedFn.inter_nonneg
/--
info: 'TopComb.IsSignedFn.inter_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.inter_nonneg

#check @TopComb.IsSignedFn.restrict
/--
info: 'TopComb.IsSignedFn.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.restrict

#check @TopComb.IsSignedFn.eq_one_iff
/--
info: 'TopComb.IsSignedFn.eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSignedFn.eq_one_iff

#check @TopComb.isPiecewiseAffineOn_of_faces
/--
info: 'TopComb.isPiecewiseAffineOn_of_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPiecewiseAffineOn_of_faces

#check @TopComb.IsSublevelBall.of_level
/--
info: 'TopComb.IsSublevelBall.of_level' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSublevelBall.of_level

#check @TopComb.isPLInteriorPoint_of_isPLSphere
/--
info: 'TopComb.isPLInteriorPoint_of_isPLSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPLInteriorPoint_of_isPLSphere

#check @TopComb.pos_of_isPLCone_of_dimLE
/--
info: 'TopComb.pos_of_isPLCone_of_dimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_of_isPLCone_of_dimLE

#check @TopComb.isSublevelBall_signedFn_of_noZero
/--
info: 'TopComb.isSublevelBall_signedFn_of_noZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSublevelBall_signedFn_of_noZero

#check @TopComb.signedCutSphere_of_noZero
/--
info: 'TopComb.signedCutSphere_of_noZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutSphere_of_noZero

#check @TopComb.SignedCutBall.isFullSub_incl
/--
info: 'TopComb.SignedCutBall.isFullSub_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedCutBall.isFullSub_incl

#check @TopComb.SignedCutBall.isPLSphere_union_coneSet
/--
info: 'TopComb.SignedCutBall.isPLSphere_union_coneSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SignedCutBall.isPLSphere_union_coneSet

#check @TopComb.signedCutBallStmt_of_sphere
/--
info: 'TopComb.signedCutBallStmt_of_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutBallStmt_of_sphere

#check @TopComb.isFullSub_restrict
/--
info: 'TopComb.isFullSub_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullSub_restrict

#check @TopComb.exists_isSignedFn
/--
info: 'TopComb.exists_isSignedFn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSignedFn

#check @TopComb.signedCutSphereStmt_zero
/--
info: 'TopComb.signedCutSphereStmt_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutSphereStmt_zero

#check @TopComb.signedCutSphereStmt_of_exchange
/--
info: 'TopComb.signedCutSphereStmt_of_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutSphereStmt_of_exchange

#check @TopComb.signedCutSphereStmt_all
/--
info: 'TopComb.signedCutSphereStmt_all' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutSphereStmt_all

#check @TopComb.signedCutBallStmt_of_exchange
/--
info: 'TopComb.signedCutBallStmt_of_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutBallStmt_of_exchange

#check @TopComb.plBoundary_coneSet_of_isPLBall
/--
info: 'TopComb.plBoundary_coneSet_of_isPLBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plBoundary_coneSet_of_isPLBall

#check @TopComb.exists_plEquiv_coneExchange
/--
info: 'TopComb.exists_plEquiv_coneExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_plEquiv_coneExchange

#check @TopComb.isSublevelBall_of_starExchange
/--
info: 'TopComb.isSublevelBall_of_starExchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSublevelBall_of_starExchange

#check @TopComb.space_faceLink_cone
/--
info: 'TopComb.space_faceLink_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.space_faceLink_cone

#check @TopComb.IsFullIn.cone
/--
info: 'TopComb.IsFullIn.cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFullIn.cone

#check @TopComb.exists_triangulation_full_affine
/--
info: 'TopComb.exists_triangulation_full_affine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_triangulation_full_affine

#check @TopComb.isConeNbhd_image_faceLink
/--
info: 'TopComb.isConeNbhd_image_faceLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConeNbhd_image_faceLink

#check @TopComb.card_le_of_dimLE_convexHull
/--
info: 'TopComb.card_le_of_dimLE_convexHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_dimLE_convexHull

#check @TopComb.dimLE_inter_faceLink
/--
info: 'TopComb.dimLE_inter_faceLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dimLE_inter_faceLink

#check @TopComb.exists_isPLCone_inter_faceLink
/--
info: 'TopComb.exists_isPLCone_inter_faceLink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPLCone_inter_faceLink

#check @TopComb.signedCutExchangeStmt_succ
/--
info: 'TopComb.signedCutExchangeStmt_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutExchangeStmt_succ

#check @TopComb.signedCutSphereStmt
/--
info: 'TopComb.signedCutSphereStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutSphereStmt

#check @TopComb.signedCutBallStmt
/--
info: 'TopComb.signedCutBallStmt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedCutBallStmt

#check @TopComb.exists_triangulation_full_family
/--
info: 'TopComb.exists_triangulation_full_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_triangulation_full_family

#check @TopComb.triangFullFamily
/--
info: 'TopComb.triangFullFamily' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.triangFullFamily

#check @TopComb.isFullSub_preimage
/--
info: 'TopComb.isFullSub_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFullSub_preimage

#check @TopComb.SignedPullbackStmt
#check @TopComb.signedPullback
/--
info: 'TopComb.signedPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.signedPullback

#check @TopComb.exists_isFullIn_derived
/--
info: 'TopComb.exists_isFullIn_derived' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isFullIn_derived

#check @TopComb.SimplicialTriStmt
#check @TopComb.simplicialTri
/--
info: 'TopComb.simplicialTri' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicialTri
