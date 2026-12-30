module

import TopComb.GNumbers.AffineStresses
import TopComb.GNumbers.Basic
import TopComb.GNumbers.CycleJoins
import TopComb.GNumbers.DegreeTwo
import TopComb.GNumbers.Duality
import TopComb.GNumbers.FaceGrowth
import TopComb.GNumbers.FlagPseudomanifolds
import TopComb.GNumbers.FlagSpheres
import TopComb.GNumbers.FourSpheres
import TopComb.GNumbers.GammaNumbers
import TopComb.GNumbers.GenericEmbeddings
import TopComb.GNumbers.IndependenceNumber
import TopComb.GNumbers.IndependentFaces
import TopComb.GNumbers.InducedEdges
import TopComb.GNumbers.JoinBoundaries
import TopComb.GNumbers.JoinExamples
import TopComb.GNumbers.JoinPolytopes
import TopComb.GNumbers.JoinSocles
import TopComb.GNumbers.LevelAlgebras
import TopComb.GNumbers.LevelSpheres
import TopComb.GNumbers.LowerBound
import TopComb.GNumbers.MSequenceGrowth
import TopComb.GNumbers.Socle
import TopComb.GNumbers.SphereContraction
import TopComb.GNumbers.SphereDecomposition
import TopComb.GNumbers.SphereGluing
import TopComb.GNumbers.StarDimension
import TopComb.GNumbers.StarFunctionals
import TopComb.GNumbers.StressDimension
import TopComb.GNumbers.SumsOfMSequences
import TopComb.GNumbers.ThreeSpheres
import TopComb.GNumbers.VertexStresses
import TopComb.GNumbers.VertexSums
import TopComb.GTheorem.Necessity

/-! # Axiom audit: g-numbers of spheres without large missing faces -/

#check @TopComb.GNumbers.IsSphereInClass.one_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.one_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.one_le_gNumber

#check @TopComb.GNumbers.sum_gNumber_link
/--
info: 'TopComb.GNumbers.sum_gNumber_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sum_gNumber_link

#check @TopComb.GNumbers.faceCount_zero_le_mul_gNumber
/--
info: 'TopComb.GNumbers.faceCount_zero_le_mul_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.faceCount_zero_le_mul_gNumber

#check @TopComb.GNumbers.faceCount_zero_le_four_mul_gNumber
/--
info: 'TopComb.GNumbers.faceCount_zero_le_four_mul_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.faceCount_zero_le_four_mul_gNumber

#check @TopComb.GNumbers.sum_gammaNumber_link_of_isGorensteinStar
/--
info: 'TopComb.GNumbers.sum_gammaNumber_link_of_isGorensteinStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sum_gammaNumber_link_of_isGorensteinStar

#check @TopComb.GNumbers.gammaNumber_nonneg_of_forall
/--
info: 'TopComb.GNumbers.gammaNumber_nonneg_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.gammaNumber_nonneg_of_forall

#check @TopComb.GNumbers.three_mul_gammaNumber_add_nonneg_of_forall
/--
info: 'TopComb.GNumbers.three_mul_gammaNumber_add_nonneg_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.three_mul_gammaNumber_add_nonneg_of_forall

#check @TopComb.GNumbers.finrank_soclePiece_eq
/--
info: 'TopComb.GNumbers.finrank_soclePiece_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.finrank_soclePiece_eq

#check @TopComb.GNumbers.missingFaceCount_le_finrank_soclePiece
/--
info: 'TopComb.GNumbers.missingFaceCount_le_finrank_soclePiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.missingFaceCount_le_finrank_soclePiece

#check @TopComb.GNumbers.IsSphereInClass.mem_stressIdeal_of_isSocle
/--
info: 'TopComb.GNumbers.IsSphereInClass.mem_stressIdeal_of_isSocle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.mem_stressIdeal_of_isSocle

#check @TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber

#check @TopComb.GNumbers.IsLevelSequence.truncate
/--
info: 'TopComb.GNumbers.IsLevelSequence.truncate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsLevelSequence.truncate

#check @TopComb.GNumbers.IsLevelSequence.le_mul
/--
info: 'TopComb.GNumbers.IsLevelSequence.le_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsLevelSequence.le_mul

#check @TopComb.GNumbers.IsLevelSequence.exists_isMSequence_sum_reverse
/--
info: 'TopComb.GNumbers.IsLevelSequence.exists_isMSequence_sum_reverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsLevelSequence.exists_isMSequence_sum_reverse

#check @TopComb.GNumbers.IsLevelSequence.symm
/--
info: 'TopComb.GNumbers.IsLevelSequence.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsLevelSequence.symm

#check @TopComb.GNumbers.isMSequence_sum
/--
info: 'TopComb.GNumbers.isMSequence_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isMSequence_sum

#check @TopComb.GNumbers.exists_isMSequence_sum_eq_finrank
/--
info: 'TopComb.GNumbers.exists_isMSequence_sum_eq_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_isMSequence_sum_eq_finrank

#check @TopComb.GNumbers.IsSphereInClass.gNumber_le_mul
/--
info: 'TopComb.GNumbers.IsSphereInClass.gNumber_le_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.gNumber_le_mul

#check @TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar
/--
info: 'TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTheorem.exists_isMSequence_of_isGorensteinStar

#check @TopComb.GNumbers.IsSphereInClass.isMSequence_gNumber_reverse
/--
info: 'TopComb.GNumbers.IsSphereInClass.isMSequence_gNumber_reverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.isMSequence_gNumber_reverse

#check @TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber_two_mul
/--
info: 'TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.isLevelSequence_gNumber_two_mul

#check @TopComb.GNumbers.IsSphereInClass.gNumber_two_mul_symm
/--
info: 'TopComb.GNumbers.IsSphereInClass.gNumber_two_mul_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.gNumber_two_mul_symm

#check @TopComb.GNumbers.finrank_stressPiece_closedStar
/--
info: 'TopComb.GNumbers.finrank_stressPiece_closedStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.finrank_stressPiece_closedStar

#check @TopComb.GNumbers.exists_functional_closedStar
/--
info: 'TopComb.GNumbers.exists_functional_closedStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_functional_closedStar

#check @TopComb.GNumbers.IsSphereInClass.stressPiece_link
/--
info: 'TopComb.GNumbers.IsSphereInClass.stressPiece_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.stressPiece_link

#check @TopComb.GNumbers.IsSphereInClass.indepNum_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.indepNum_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.indepNum_le_gNumber

#check @TopComb.GNumbers.IsSphereInClass.card_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.card_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.card_le_gNumber

#check @TopComb.GNumbers.mul_indepNum_le_gNumber_two
/--
info: 'TopComb.GNumbers.mul_indepNum_le_gNumber_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.mul_indepNum_le_gNumber_two

#check @TopComb.GNumbers.sqrt_mul_faceCount_zero_le_gNumber_two
/--
info: 'TopComb.GNumbers.sqrt_mul_faceCount_zero_le_gNumber_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sqrt_mul_faceCount_zero_le_gNumber_two

#check @TopComb.GNumbers.half_sub_mul_faceCount_zero_le_gNumber_two
/--
info: 'TopComb.GNumbers.half_sub_mul_faceCount_zero_le_gNumber_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.half_sub_mul_faceCount_zero_le_gNumber_two

#check @TopComb.GNumbers.exists_tendsto_half_sub_mul_faceCount_zero_le_gNumber_two
/--
info: 'TopComb.GNumbers.exists_tendsto_half_sub_mul_faceCount_zero_le_gNumber_two'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_tendsto_half_sub_mul_faceCount_zero_le_gNumber_two

#check @TopComb.GNumbers.isLevel_truncationIdeal
/--
info: 'TopComb.GNumbers.isLevel_truncationIdeal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isLevel_truncationIdeal

#check @TopComb.GNumbers.IsSphereInClass.mul_indepNum_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.mul_indepNum_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.mul_indepNum_le_gNumber

#check @TopComb.GNumbers.IsSphereInClass.two_mul_indepNum_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.two_mul_indepNum_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.two_mul_indepNum_le_gNumber

#check @TopComb.GNumbers.exists_mul_rpow_le_gNumber
/--
info: 'TopComb.GNumbers.exists_mul_rpow_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_mul_rpow_le_gNumber

#check @TopComb.GNumbers.IsSphereInClass.mul_rpow_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.mul_rpow_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.mul_rpow_le_gNumber

#check @TopComb.GNumbers.IsSphereInClass.gNumber_two_eq_one_iff
/--
info: 'TopComb.GNumbers.IsSphereInClass.gNumber_two_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.gNumber_two_eq_one_iff

#check @TopComb.GNumbers.isGorensteinStar_map_contractTo
/--
info: 'TopComb.GNumbers.isGorensteinStar_map_contractTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isGorensteinStar_map_contractTo

#check @TopComb.GNumbers.exists_isSphereInClass_of_boundaryJoin
/--
info: 'TopComb.GNumbers.exists_isSphereInClass_of_boundaryJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_isSphereInClass_of_boundaryJoin

#check @TopComb.GNumbers.le_gNumber_two_of_forall_isReduced
/--
info: 'TopComb.GNumbers.le_gNumber_two_of_forall_isReduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.le_gNumber_two_of_forall_isReduced

#check @TopComb.GNumbers.IsReduced.exists_isMissingFace_of_mem_cycle
/--
info: 'TopComb.GNumbers.IsReduced.exists_isMissingFace_of_mem_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsReduced.exists_isMissingFace_of_mem_cycle

#check @TopComb.GNumbers.IsReduced.false_of_mem_cycle_of_faceCount_eq_three
/--
info: 'TopComb.GNumbers.IsReduced.false_of_mem_cycle_of_faceCount_eq_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsReduced.false_of_mem_cycle_of_faceCount_eq_three

#check @TopComb.GNumbers.IsReduced.false_of_mem_cycle
/--
info: 'TopComb.GNumbers.IsReduced.false_of_mem_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsReduced.false_of_mem_cycle

#check @TopComb.GNumbers.false_of_mem_triangle
/--
info: 'TopComb.GNumbers.false_of_mem_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.false_of_mem_triangle

#check @TopComb.GNumbers.IsReduced.two_le_gNumber_link
/--
info: 'TopComb.GNumbers.IsReduced.two_le_gNumber_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsReduced.two_le_gNumber_link

#check @TopComb.GNumbers.IsReduced.two_mul_faceCount_zero_le
/--
info: 'TopComb.GNumbers.IsReduced.two_mul_faceCount_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsReduced.two_mul_faceCount_zero_le

#check @TopComb.GNumbers.IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le
/--
info: 'TopComb.GNumbers.IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.two_fifths_mul_faceCount_zero_sub_le

#check @TopComb.GNumbers.IsSphereInClass.two_fifths_mul_gNumber_one_add_le
/--
info: 'TopComb.GNumbers.IsSphereInClass.two_fifths_mul_gNumber_one_add_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.two_fifths_mul_gNumber_one_add_le

#check @TopComb.GNumbers.affineStress_eq_span_pderiv_iff
/--
info: 'TopComb.GNumbers.affineStress_eq_span_pderiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.affineStress_eq_span_pderiv_iff

#check @TopComb.GNumbers.gNumber_joinBoundary
/--
info: 'TopComb.GNumbers.gNumber_joinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.gNumber_joinBoundary

#check @TopComb.GNumbers.isSphereInClass_joinBoundary_sub
/--
info: 'TopComb.GNumbers.isSphereInClass_joinBoundary_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isSphereInClass_joinBoundary_sub

#check @TopComb.GNumbers.exists_sphere_not_isLevel
/--
info: 'TopComb.GNumbers.exists_sphere_not_isLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_sphere_not_isLevel

#check @TopComb.GNumbers.exists_polynomial_not_isLevel
/--
info: 'TopComb.GNumbers.exists_polynomial_not_isLevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_polynomial_not_isLevel

#check @TopComb.GNumbers.exists_algebraicIndependent_real
/--
info: 'TopComb.GNumbers.exists_algebraicIndependent_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_algebraicIndependent_real

#check @TopComb.GNumbers.exists_polytope_face_not_participates
/--
info: 'TopComb.GNumbers.exists_polytope_face_not_participates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_polytope_face_not_participates

#check @TopComb.GNumbers.not_participates_joinVertex
/--
info: 'TopComb.GNumbers.not_participates_joinVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.not_participates_joinVertex

#check @TopComb.GNumbers.finrank_stressPiece
/--
info: 'TopComb.GNumbers.finrank_stressPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.finrank_stressPiece

#check @TopComb.GNumbers.stressPiece_eq_bot
/--
info: 'TopComb.GNumbers.stressPiece_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.stressPiece_eq_bot

#check @TopComb.GNumbers.IsSphereInClass.link
/--
info: 'TopComb.GNumbers.IsSphereInClass.link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.link

#check @TopComb.GNumbers.IsSphereInClass.link_vertex
/--
info: 'TopComb.GNumbers.IsSphereInClass.link_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.link_vertex

#check @TopComb.GNumbers.IsSphereInClass.mono
/--
info: 'TopComb.GNumbers.IsSphereInClass.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.mono

#check @TopComb.GNumbers.exists_isMissingFace_of_isSocle
/--
info: 'TopComb.GNumbers.exists_isMissingFace_of_isSocle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_isMissingFace_of_isSocle

#check @TopComb.GNumbers.isDegreeFunctional_degreeMap
/--
info: 'TopComb.GNumbers.isDegreeFunctional_degreeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isDegreeFunctional_degreeMap

#check @TopComb.GNumbers.sum_hPolynomial_link
/--
info: 'TopComb.GNumbers.sum_hPolynomial_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sum_hPolynomial_link

#check @TopComb.GNumbers.sum_gammaNumber_link
/--
info: 'TopComb.GNumbers.sum_gammaNumber_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sum_gammaNumber_link

#check @TopComb.GNumbers.isGammaVector_gammaNumber_of_isGorensteinStar
/--
info: 'TopComb.GNumbers.isGammaVector_gammaNumber_of_isGorensteinStar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isGammaVector_gammaNumber_of_isGorensteinStar

#check @TopComb.GNumbers.isLevelSequence_finrank
/--
info: 'TopComb.GNumbers.isLevelSequence_finrank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isLevelSequence_finrank

#check @TopComb.GNumbers.IsSphereInClass.gNumber_symm
/--
info: 'TopComb.GNumbers.IsSphereInClass.gNumber_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.gNumber_symm

#check @TopComb.GNumbers.IsSphereInClass.soclePiece_eq_bot
/--
info: 'TopComb.GNumbers.IsSphereInClass.soclePiece_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.soclePiece_eq_bot

#check @TopComb.GNumbers.card_le_finrank_of_functionals
/--
info: 'TopComb.GNumbers.card_le_finrank_of_functionals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.card_le_finrank_of_functionals

#check @TopComb.GNumbers.card_le_finrank_of_faces
/--
info: 'TopComb.GNumbers.card_le_finrank_of_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.card_le_finrank_of_faces

#check @TopComb.GNumbers.exists_functional_closedStar_monomial
/--
info: 'TopComb.GNumbers.exists_functional_closedStar_monomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_functional_closedStar_monomial

#check @TopComb.GNumbers.card_le_finrank_stressPiece
/--
info: 'TopComb.GNumbers.card_le_finrank_stressPiece' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.card_le_finrank_stressPiece

#check @TopComb.GNumbers.IsSphereInClass.mul_card_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.mul_card_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.mul_card_le_gNumber

#check @TopComb.GNumbers.mul_card_le_gNumber_two
/--
info: 'TopComb.GNumbers.mul_card_le_gNumber_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.mul_card_le_gNumber_two

#check @TopComb.GNumbers.IsSphereInClass.two_mul_card_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.two_mul_card_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.two_mul_card_le_gNumber

#check @TopComb.GNumbers.IsSphereInClass.two_le_gNumber_one
/--
info: 'TopComb.GNumbers.IsSphereInClass.two_le_gNumber_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.two_le_gNumber_one

#check @TopComb.GNumbers.finrank_stressPiece_two
/--
info: 'TopComb.GNumbers.finrank_stressPiece_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.finrank_stressPiece_two

#check @TopComb.GNumbers.stressPiece_two_ne_bot
/--
info: 'TopComb.GNumbers.stressPiece_two_ne_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.stressPiece_two_ne_bot

#check @TopComb.GNumbers.exists_isMissingFace_of_isStacked
/--
info: 'TopComb.GNumbers.exists_isMissingFace_of_isStacked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_isMissingFace_of_isStacked

#check @TopComb.GNumbers.sq_card_le_indepNum_mul
/--
info: 'TopComb.GNumbers.sq_card_le_indepNum_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sq_card_le_indepNum_mul

#check @TopComb.GNumbers.sq_faceCount_zero_le
/--
info: 'TopComb.GNumbers.sq_faceCount_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sq_faceCount_zero_le

#check @TopComb.GNumbers.IsSphereInClass.card_faces_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.card_faces_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.card_faces_le_gNumber

#check @TopComb.GNumbers.IsSphereInClass.indepNum_faceGraph_le_gNumber
/--
info: 'TopComb.GNumbers.IsSphereInClass.indepNum_faceGraph_le_gNumber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.indepNum_faceGraph_le_gNumber

#check @TopComb.GNumbers.sq_faceCount_le_indepNum_mul
/--
info: 'TopComb.GNumbers.sq_faceCount_le_indepNum_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.sq_faceCount_le_indepNum_mul

#check @TopComb.GNumbers.isMSequence_le_multichoose
/--
info: 'TopComb.GNumbers.isMSequence_le_multichoose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isMSequence_le_multichoose

#check @TopComb.GNumbers.exists_pow_le_of_isMSequence
/--
info: 'TopComb.GNumbers.exists_pow_le_of_isMSequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_pow_le_of_isMSequence

#check @TopComb.GNumbers.IsSphereInClass.two_mul_faceCount_zero_sub_six_le
/--
info: 'TopComb.GNumbers.IsSphereInClass.two_mul_faceCount_zero_sub_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.two_mul_faceCount_zero_sub_six_le

#check @TopComb.GNumbers.IsSphereInClass.exists_isCycleJoinTriangle
/--
info: 'TopComb.GNumbers.IsSphereInClass.exists_isCycleJoinTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.exists_isCycleJoinTriangle

#check @TopComb.GNumbers.IsSphereInClass.isCycleJoinTriangle
/--
info: 'TopComb.GNumbers.IsSphereInClass.isCycleJoinTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.isCycleJoinTriangle

#check @TopComb.GNumbers.IsCycleJoinTriangle.gNumber_two_eq_one
/--
info: 'TopComb.GNumbers.IsCycleJoinTriangle.gNumber_two_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsCycleJoinTriangle.gNumber_two_eq_one

#check @TopComb.GNumbers.exists_isSeparation
/--
info: 'TopComb.GNumbers.exists_isSeparation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_isSeparation

#check @TopComb.GNumbers.IsSeparation.isGorensteinStar_left
/--
info: 'TopComb.GNumbers.IsSeparation.isGorensteinStar_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSeparation.isGorensteinStar_left

#check @TopComb.GNumbers.IsSeparation.isSphereInClass_left
/--
info: 'TopComb.GNumbers.IsSeparation.isSphereInClass_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSeparation.isSphereInClass_left

#check @TopComb.GNumbers.gNumber_two_map_contractTo
/--
info: 'TopComb.GNumbers.gNumber_two_map_contractTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.gNumber_two_map_contractTo

#check @TopComb.GNumbers.IsSphereInClass.gNumber_two_map_contractTo_add_one_le
/--
info: 'TopComb.GNumbers.IsSphereInClass.gNumber_two_map_contractTo_add_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsSphereInClass.gNumber_two_map_contractTo_add_one_le

#check @TopComb.GNumbers.isGorensteinStar_boundaryJoin
/--
info: 'TopComb.GNumbers.isGorensteinStar_boundaryJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isGorensteinStar_boundaryJoin

#check @TopComb.GNumbers.card_edgesIn_add_choose_le
/--
info: 'TopComb.GNumbers.card_edgesIn_add_choose_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.card_edgesIn_add_choose_le

#check @TopComb.GNumbers.IsReduced.false_of_mem_link
/--
info: 'TopComb.GNumbers.IsReduced.false_of_mem_link' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.IsReduced.false_of_mem_link

#check @TopComb.GNumbers.isMissingFace_joinBoundary_iff
/--
info: 'TopComb.GNumbers.isMissingFace_joinBoundary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isMissingFace_joinBoundary_iff

#check @TopComb.GNumbers.isSphereInClass_joinBoundary
/--
info: 'TopComb.GNumbers.isSphereInClass_joinBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isSphereInClass_joinBoundary

#check @TopComb.GNumbers.isNaturalEmbedding_joinVertex
/--
info: 'TopComb.GNumbers.isNaturalEmbedding_joinVertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.isNaturalEmbedding_joinVertex

#check @TopComb.GNumbers.zero_mem_interior_joinPolytope
/--
info: 'TopComb.GNumbers.zero_mem_interior_joinPolytope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.zero_mem_interior_joinPolytope

#check @TopComb.GNumbers.finrank_affineStress
/--
info: 'TopComb.GNumbers.finrank_affineStress' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.finrank_affineStress

#check @TopComb.GNumbers.mem_affineStress_affineRows
/--
info: 'TopComb.GNumbers.mem_affineStress_affineRows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.mem_affineStress_affineRows

#check @TopComb.GNumbers.exists_polynomial_finrank_quotientPiece_le
/--
info: 'TopComb.GNumbers.exists_polynomial_finrank_quotientPiece_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GNumbers.exists_polynomial_finrank_quotientPiece_le
