module

import TopComb.FaceRingLocalCohomology.Overview

/-! Depth and local cohomology of face rings: Hochster's formula, Buchsbaum complexes and Schenzel's
formula, Gorenstein face rings. -/

#check TopComb.FaceRingLocalCohomology.acyc_linkAvoiding
/--
info: 'TopComb.FaceRingLocalCohomology.acyc_linkAvoiding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.acyc_linkAvoiding

#check TopComb.FaceRingLocalCohomology.forall_koszulExact_iff
/--
info: 'TopComb.FaceRingLocalCohomology.forall_koszulExact_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.forall_koszulExact_iff

#check TopComb.FaceRingLocalCohomology.le_depth_iff
/--
info: 'TopComb.FaceRingLocalCohomology.le_depth_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.le_depth_iff

#check TopComb.FaceRingLocalCohomology.faceDepth_le_dimension
/--
info: 'TopComb.FaceRingLocalCohomology.faceDepth_le_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceDepth_le_dimension

#check TopComb.FaceRingLocalCohomology.succ_le_depth_iff_skeleton
/--
info: 'TopComb.FaceRingLocalCohomology.succ_le_depth_iff_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.succ_le_depth_iff_skeleton

#check TopComb.FaceRingLocalCohomology.depth_eq_iff_skeleton
/--
info: 'TopComb.FaceRingLocalCohomology.depth_eq_iff_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.depth_eq_iff_skeleton

#check TopComb.FaceRingLocalCohomology.faceDepth_eq_iff_isCohenMacaulay
/--
info: 'TopComb.FaceRingLocalCohomology.faceDepth_eq_iff_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceDepth_eq_iff_isCohenMacaulay

#check TopComb.FaceRingLocalCohomology.succ_le_depth_iff_of_homeomorph
/--
info: 'TopComb.FaceRingLocalCohomology.succ_le_depth_iff_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.succ_le_depth_iff_of_homeomorph

#check TopComb.FaceRingLocalCohomology.depth_congr
/--
info: 'TopComb.FaceRingLocalCohomology.depth_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.depth_congr

#check TopComb.FaceRingLocalCohomology.cechDiff_cechDiff
/--
info: 'TopComb.FaceRingLocalCohomology.cechDiff_cechDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.cechDiff_cechDiff

#check TopComb.FaceRingLocalCohomology.laurentCoeff_cechDiff
/--
info: 'TopComb.FaceRingLocalCohomology.laurentCoeff_cechDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.laurentCoeff_cechDiff

#check TopComb.FaceRingLocalCohomology.cechCohomologyEquiv
/--
info: 'TopComb.FaceRingLocalCohomology.cechCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.cechCohomologyEquiv

#check TopComb.FaceRingLocalCohomology.cechCohomologyEquiv_apply
/--
info: 'TopComb.FaceRingLocalCohomology.cechCohomologyEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.cechCohomologyEquiv_apply

#check TopComb.FaceRingLocalCohomology.subsingleton_cechCohomology_iff_acyc
/--
info: 'TopComb.FaceRingLocalCohomology.subsingleton_cechCohomology_iff_acyc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.subsingleton_cechCohomology_iff_acyc

#check TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_cechCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_cechCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_cechCohomology

#check TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_cechCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_cechCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_cechCohomology

#check TopComb.FaceRingLocalCohomology.finite_cechCohomology_iff
/--
info: 'TopComb.FaceRingLocalCohomology.finite_cechCohomology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finite_cechCohomology_iff

#check TopComb.FaceRingLocalCohomology.finrank_cechCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_cechCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_cechCohomology

#check TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_cechCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_cechCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_cechCohomology

#check TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_isBuchsbaum
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_isBuchsbaum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_isBuchsbaum

#check TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_chartedSpace
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_cechCohomology_of_chartedSpace

#check TopComb.FaceRingLocalCohomology.map_koszulExtClass
/--
info: 'TopComb.FaceRingLocalCohomology.map_koszulExtClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.map_koszulExtClass

#check TopComb.FaceRingLocalCohomology.localCohomologyEquivCech
/--
info: 'TopComb.FaceRingLocalCohomology.localCohomologyEquivCech' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.localCohomologyEquivCech

#check TopComb.FaceRingLocalCohomology.localCohomologyEquivCechX
/--
info: 'TopComb.FaceRingLocalCohomology.localCohomologyEquivCechX' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.localCohomologyEquivCechX

#check TopComb.FaceRingLocalCohomology.faceLocalCohomologyEquiv
/--
info: 'TopComb.FaceRingLocalCohomology.faceLocalCohomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceLocalCohomologyEquiv

#check TopComb.FaceRingLocalCohomology.subsingleton_faceLocalCohomology_iff
/--
info: 'TopComb.FaceRingLocalCohomology.subsingleton_faceLocalCohomology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.subsingleton_faceLocalCohomology_iff

#check TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_faceLocalCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_faceLocalCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.natCast_le_faceDepth_iff_faceLocalCohomology

#check TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_faceLocalCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_faceLocalCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.ringIsCohenMacaulay_iff_faceLocalCohomology

#check TopComb.FaceRingLocalCohomology.finite_faceLocalCohomology_iff
/--
info: 'TopComb.FaceRingLocalCohomology.finite_faceLocalCohomology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finite_faceLocalCohomology_iff

#check TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_faceLocalCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_faceLocalCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_finite_faceLocalCohomology

#check TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_of_isBuchsbaum
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_of_isBuchsbaum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_of_isBuchsbaum

#check TopComb.FaceRingLocalCohomology.isFiniteLength_iff_finite
/--
info: 'TopComb.FaceRingLocalCohomology.isFiniteLength_iff_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.isFiniteLength_iff_finite

#check TopComb.FaceRingLocalCohomology.isFiniteLength_localCohomology_iff
/--
info: 'TopComb.FaceRingLocalCohomology.isFiniteLength_localCohomology_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.isFiniteLength_localCohomology_iff

#check TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_isFiniteLength_localCohomology
/--
info: 'TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_isFiniteLength_localCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.isBuchsbaum_iff_isFiniteLength_localCohomology

#check TopComb.FaceRingLocalCohomology.finrank_homologyOfCard_ringHom
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_homologyOfCard_ringHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_homologyOfCard_ringHom

#check TopComb.FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum

#check TopComb.FaceRingLocalCohomology.choose_mul_finrank_le_gradedPiece
/--
info: 'TopComb.FaceRingLocalCohomology.choose_mul_finrank_le_gradedPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.choose_mul_finrank_le_gradedPiece

#check TopComb.FaceRingLocalCohomology.schenzelNumber_nonneg
/--
info: 'TopComb.FaceRingLocalCohomology.schenzelNumber_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.schenzelNumber_nonneg

#check TopComb.FaceRingLocalCohomology.exists_isMSequence_schenzelNumber
/--
info: 'TopComb.FaceRingLocalCohomology.exists_isMSequence_schenzelNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.exists_isMSequence_schenzelNumber

#check TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber
/--
info: 'TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber

#check TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber_of_chartedSpace
/--
info: 'TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber_of_chartedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber_of_chartedSpace

#check TopComb.FaceRingLocalCohomology.exists_isSphereLike_of_sum_eq_one
/--
info: 'TopComb.FaceRingLocalCohomology.exists_isSphereLike_of_sum_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.exists_isSphereLike_of_sum_eq_one

#check TopComb.FaceRingLocalCohomology.finrank_koszulHomology_eq_sum_avoidRank
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_koszulHomology_eq_sum_avoidRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_koszulHomology_eq_sum_avoidRank

#check TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff
/--
info: 'TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff

#check TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_of_forall_exists
/--
info: 'TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_of_forall_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_of_forall_exists

#check TopComb.FaceRingLocalCohomology.finrank_socle_paramQuotient
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_socle_paramQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_socle_paramQuotient

#check TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_finrank_socle
/--
info: 'TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_finrank_socle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceRingIsGorenstein_iff_finrank_socle

#check TopComb.FaceRingLocalCohomology.faceDepth_disjointEdges
/--
info: 'TopComb.FaceRingLocalCohomology.faceDepth_disjointEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.faceDepth_disjointEdges

#check TopComb.FaceRingLocalCohomology.isBuchsbaum_disjointEdges
/--
info: 'TopComb.FaceRingLocalCohomology.isBuchsbaum_disjointEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.isBuchsbaum_disjointEdges

#check TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_disjointEdges
/--
info: 'TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_disjointEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRingLocalCohomology.finrank_faceLocalCohomology_disjointEdges

#check TopComb.IsBuchsbaum.ringHom
/--
info: 'TopComb.IsBuchsbaum.ringHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsBuchsbaum.ringHom

#check TopComb.IsGorensteinStar.faceRingIsGorenstein
/--
info: 'TopComb.IsGorensteinStar.faceRingIsGorenstein' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGorensteinStar.faceRingIsGorenstein
