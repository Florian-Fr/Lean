module

import TopComb.FaceRing.Overview

/-! Face rings: Hilbert series, systems of parameters, the theorems of Kind and Kleinschmidt, of Reisner
and of Hochster. -/

#check TopComb.FaceRing.monomialBasis
/--
info: 'TopComb.FaceRing.monomialBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.monomialBasis

#check TopComb.FaceRing.finrank_facePiece
/--
info: 'TopComb.FaceRing.finrank_facePiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finrank_facePiece

#check TopComb.FaceRing.finrank_facePiece_succ
/--
info: 'TopComb.FaceRing.finrank_facePiece_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finrank_facePiece_succ

#check TopComb.FaceRing.hilbertSeries_mul_one_sub_pow
/--
info: 'TopComb.FaceRing.hilbertSeries_mul_one_sub_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.hilbertSeries_mul_one_sub_pow

#check TopComb.FaceRing.ringKrullDim_stanleyReisnerRing
/--
info: 'TopComb.FaceRing.ringKrullDim_stanleyReisnerRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.ringKrullDim_stanleyReisnerRing

#check TopComb.FaceRing.ringKrullDim_stanleyReisnerRing_field
/--
info: 'TopComb.FaceRing.ringKrullDim_stanleyReisnerRing_field' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.ringKrullDim_stanleyReisnerRing_field

#check TopComb.FaceRing.finite_paramMap_iff
/--
info: 'TopComb.FaceRing.finite_paramMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finite_paramMap_iff

#check TopComb.FaceRing.exists_finite_paramMap
/--
info: 'TopComb.FaceRing.exists_finite_paramMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.exists_finite_paramMap

#check TopComb.FaceRing.existsUnique_sum_paramMap_mul_restrictionMonomial
/--
info: 'TopComb.FaceRing.existsUnique_sum_paramMap_mul_restrictionMonomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.existsUnique_sum_paramMap_mul_restrictionMonomial

#check TopComb.FaceRing.restrictionBasis
/--
info: 'TopComb.FaceRing.restrictionBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.restrictionBasis

#check TopComb.FaceRing.restrictionQuotientBasis
/--
info: 'TopComb.FaceRing.restrictionQuotientBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.restrictionQuotientBasis

#check TopComb.FaceRing.finrank_gradedPiece_le
/--
info: 'TopComb.FaceRing.finrank_gradedPiece_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finrank_gradedPiece_le

#check TopComb.FaceRing.isWeaklyRegular_of_exact
/--
info: 'TopComb.FaceRing.isWeaklyRegular_of_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_of_exact

#check TopComb.FaceRing.isWeaklyRegular_starIdeal
/--
info: 'TopComb.FaceRing.isWeaklyRegular_starIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_starIdeal

#check TopComb.FaceRing.isRegular_paramMap_of_isCohenMacaulay
/--
info: 'TopComb.FaceRing.isRegular_paramMap_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isRegular_paramMap_of_isCohenMacaulay

#check TopComb.FaceRing.finrank_gradedPiece_of_isCohenMacaulay
/--
info: 'TopComb.FaceRing.finrank_gradedPiece_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finrank_gradedPiece_of_isCohenMacaulay

#check TopComb.FaceRing.koszulExact_of_isWeaklyRegular
/--
info: 'TopComb.FaceRing.koszulExact_of_isWeaklyRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulExact_of_isWeaklyRegular

#check TopComb.FaceRing.acyc_restriction_of_koszulExact
/--
info: 'TopComb.FaceRing.acyc_restriction_of_koszulExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.acyc_restriction_of_koszulExact

#check TopComb.FaceRing.isCohenMacaulay_of_isWeaklyRegular
/--
info: 'TopComb.FaceRing.isCohenMacaulay_of_isWeaklyRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isCohenMacaulay_of_isWeaklyRegular

#check TopComb.FaceRing.isCohenMacaulay_iff_exists_isWeaklyRegular
/--
info: 'TopComb.FaceRing.isCohenMacaulay_iff_exists_isWeaklyRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isCohenMacaulay_iff_exists_isWeaklyRegular

#check TopComb.FaceRing.free_of_isWeaklyRegular
/--
info: 'TopComb.FaceRing.free_of_isWeaklyRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.free_of_isWeaklyRegular

#check TopComb.FaceRing.isWeaklyRegular_of_localization
/--
info: 'TopComb.FaceRing.isWeaklyRegular_of_localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_of_localization

#check TopComb.FaceRing.isWeaklyRegular_of_ringIsCohenMacaulay
/--
info: 'TopComb.FaceRing.isWeaklyRegular_of_ringIsCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_of_ringIsCohenMacaulay

#check TopComb.FaceRing.ringIsCohenMacaulay_of_isWeaklyRegular
/--
info: 'TopComb.FaceRing.ringIsCohenMacaulay_of_isWeaklyRegular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.ringIsCohenMacaulay_of_isWeaklyRegular

#check TopComb.FaceRing.finite_universalParam
/--
info: 'TopComb.FaceRing.finite_universalParam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finite_universalParam

#check TopComb.FaceRing.height_irrelevantIdeal
/--
info: 'TopComb.FaceRing.height_irrelevantIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.height_irrelevantIdeal

#check TopComb.FaceRing.isWeaklyRegular_of_baseChange
/--
info: 'TopComb.FaceRing.isWeaklyRegular_of_baseChange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_of_baseChange

#check TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff
/--
info: 'TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff

#check TopComb.FaceRing.isWeaklyRegular_universalParam_iff
/--
info: 'TopComb.FaceRing.isWeaklyRegular_universalParam_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_universalParam_iff

#check TopComb.FaceRing.isWeaklyRegular_paramMap_of_spansFace
/--
info: 'TopComb.FaceRing.isWeaklyRegular_paramMap_of_spansFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.isWeaklyRegular_paramMap_of_spansFace

#check TopComb.FaceRing.finrank_gradedPiece_of_spansFace
/--
info: 'TopComb.FaceRing.finrank_gradedPiece_of_spansFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finrank_gradedPiece_of_spansFace

#check TopComb.FaceRing.free_paramModule_of_isCohenMacaulay
/--
info: 'TopComb.FaceRing.free_paramModule_of_isCohenMacaulay' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.free_paramModule_of_isCohenMacaulay

#check TopComb.FaceRing.koszulHomologyEquiv
/--
info: 'TopComb.FaceRing.koszulHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.koszulHomologyEquiv

#check TopComb.FaceRing.finrank_koszulHomology
/--
info: 'TopComb.FaceRing.finrank_koszulHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.finrank_koszulHomology

#check TopComb.FaceRing.two_mul_faceCount_three_le
/--
info: 'TopComb.FaceRing.two_mul_faceCount_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.two_mul_faceCount_three_le

#check TopComb.FaceRing.not_ringIsCohenMacaulay_disjointEdges
/--
info: 'TopComb.FaceRing.not_ringIsCohenMacaulay_disjointEdges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FaceRing.not_ringIsCohenMacaulay_disjointEdges
