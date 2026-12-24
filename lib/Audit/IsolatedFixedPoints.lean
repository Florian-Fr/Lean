module

import TopComb.KTheory.IsolatedFixedPoints.OrderThreeSpheres

/-! # Axiom audit of the library: actions of the group of order 3 with isolated fixed points

Prints the statements on smooth actions of the group of order 3 used for Theorems VII.9.2 and VII.9.3
of Bredon's *Introduction to Compact Transformation Groups* and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/IsolatedFixedPoints.lean`.

The theorems are in `TopComb/TransformationGroups/FixedPointDimensionCohomology.lean`,
`TopComb/CechBorel/SphereProductDegrees.lean`,
`TopComb/TransformationGroups/OrderThreeSphereProducts.lean` and
`TopComb/KTheory/IsolatedFixedPoints/`. -/

#check TopComb.finrank_fixedTangentSubspace_eq_of_cohomology
/-- info: 'TopComb.finrank_fixedTangentSubspace_eq_of_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedTangentSubspace_eq_of_cohomology

#check TopComb.Cech.hasDegrees_of_rankENat
/-- info: 'TopComb.Cech.hasDegrees_of_rankENat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasDegrees_of_rankENat

#check TopComb.Cech.HasDegrees.of_isClopen
/-- info: 'TopComb.Cech.HasDegrees.of_isClopen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.HasDegrees.of_isClopen

#check TopComb.Cech.IsCohomologySphereProduct.of_homeomorph
/-- info: 'TopComb.Cech.IsCohomologySphereProduct.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsCohomologySphereProduct.of_homeomorph

#check TopComb.Cech.isCohomologySphereProduct_spheres_swap
/-- info: 'TopComb.Cech.isCohomologySphereProduct_spheres_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isCohomologySphereProduct_spheres_swap

#check TopComb.CechBorel.finiteDimensional_fixedPoints_sphereProduct
/-- info: 'TopComb.CechBorel.finiteDimensional_fixedPoints_sphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.finiteDimensional_fixedPoints_sphereProduct

#check TopComb.CechBorel.sphereProduct_of_point_add_projectivePlane
/-- info: 'TopComb.CechBorel.sphereProduct_of_point_add_projectivePlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphereProduct_of_point_add_projectivePlane

#check TopComb.CechBorel.sphereProduct_of_point_add_sphere
/-- info: 'TopComb.CechBorel.sphereProduct_of_point_add_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CechBorel.sphereProduct_of_point_add_sphere

#check TopComb.two_mul_three_pow_dvd_finrank_sub_sphere_prod
/-- info: 'TopComb.two_mul_three_pow_dvd_finrank_sub_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_mul_three_pow_dvd_finrank_sub_sphere_prod

#check TopComb.four_mul_add_three_lt_three_pow
/-- info: 'TopComb.four_mul_add_three_lt_three_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.four_mul_add_three_lt_three_pow

#check TopComb.finrank_fixedTangentSubspace_sphere_prod
/-- info: 'TopComb.finrank_fixedTangentSubspace_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_fixedTangentSubspace_sphere_prod

#check TopComb.not_point_add_projectivePlane_sphere_prod
/-- info: 'TopComb.not_point_add_projectivePlane_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_point_add_projectivePlane_sphere_prod

#check TopComb.point_add_sphere_sphere_prod
/-- info: 'TopComb.point_add_sphere_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.point_add_sphere_sphere_prod

#check TopComb.of_idemImage_eq_add
/-- info: 'TopComb.of_idemImage_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_idemImage_eq_add

#check TopComb.IdemRep.Equivalent.exists_corner
/-- info: 'TopComb.IdemRep.Equivalent.exists_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.Equivalent.exists_corner

#check TopComb.IdemRep.toK_eq_of
/-- info: 'TopComb.IdemRep.toK_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_eq_of

#check TopComb.IdemRep.exists_bundle
/-- info: 'TopComb.IdemRep.exists_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.exists_bundle

#check TopComb.IdemRep.Equivalent.trans
/-- info: 'TopComb.IdemRep.Equivalent.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.Equivalent.trans

#check TopComb.IdemRep.toK_eq_of_equiv
/-- info: 'TopComb.IdemRep.toK_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_eq_of_equiv

#check TopComb.IdemRep.toK_kron
/-- info: 'TopComb.IdemRep.toK_kron' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_kron

#check TopComb.IdemRep.resK_toK
/-- info: 'TopComb.IdemRep.resK_toK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.resK_toK

#check TopComb.IdemRep.toK_eq_of_homotopy
/-- info: 'TopComb.IdemRep.toK_eq_of_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_eq_of_homotopy

#check TopComb.IdemRep.toK_one_unit
/-- info: 'TopComb.IdemRep.toK_one_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_one_unit

#check TopComb.IdemRep.toK_eq_add
/-- info: 'TopComb.IdemRep.toK_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_eq_add

#check TopComb.IdemRep.exists_toK_const
/-- info: 'TopComb.IdemRep.exists_toK_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.exists_toK_const

#check TopComb.IdemRep.toK_kron_corner
/-- info: 'TopComb.IdemRep.toK_kron_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_kron_corner

#check TopComb.IdemRep.toK_blockSum
/-- info: 'TopComb.IdemRep.toK_blockSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_blockSum

#check TopComb.IdemRep.toK_add_const
/-- info: 'TopComb.IdemRep.toK_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_add_const

#check TopComb.IdemRep.toK_sub_const_eq_sum
/-- info: 'TopComb.IdemRep.toK_sub_const_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_sub_const_eq_sum

#check TopComb.IdemRep.toK_congr
/-- info: 'TopComb.IdemRep.toK_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_congr

#check TopComb.IdemRep.toK_one_two
/-- info: 'TopComb.IdemRep.toK_one_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IdemRep.toK_one_two

#check TopComb.Clifford.exists_eq_kronecker_one
/-- info: 'TopComb.Clifford.exists_eq_kronecker_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.exists_eq_kronecker_one

#check TopComb.Clifford.exists_eq_kronecker_one_of_dbl
/-- info: 'TopComb.Clifford.exists_eq_kronecker_one_of_dbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.exists_eq_kronecker_one_of_dbl

#check TopComb.Clifford.cl_mul_self
/-- info: 'TopComb.Clifford.cl_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.cl_mul_self

#check TopComb.Clifford.cl_mul_add
/-- info: 'TopComb.Clifford.cl_mul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.cl_mul_add

#check TopComb.Clifford.exists_eq_smul_one
/-- info: 'TopComb.Clifford.exists_eq_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.exists_eq_smul_one

#check TopComb.Clifford.IsGrading.eq_or_eq_neg
/-- info: 'TopComb.Clifford.IsGrading.eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.IsGrading.eq_or_eq_neg

#check TopComb.Clifford.cprod_mul_cl_of_mem_span
/-- info: 'TopComb.Clifford.cprod_mul_cl_of_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.cprod_mul_cl_of_mem_span

#check TopComb.Clifford.isGrading_smul_gam_mul_cprod
/-- info: 'TopComb.Clifford.isGrading_smul_gam_mul_cprod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.isGrading_smul_gam_mul_cprod

#check TopComb.Clifford.spinRep_mul_cl
/-- info: 'TopComb.Clifford.spinRep_mul_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.spinRep_mul_cl

#check TopComb.Clifford.trace_mul_line
/-- info: 'TopComb.Clifford.trace_mul_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.trace_mul_line

#check TopComb.Clifford.IsGrading.exists_trace_eq
/-- info: 'TopComb.Clifford.IsGrading.exists_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.IsGrading.exists_trace_eq

#check TopComb.lineProj_conj
/-- info: 'TopComb.lineProj_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineProj_conj

#check TopComb.isOpenEmbedding_planeChart
/-- info: 'TopComb.isOpenEmbedding_planeChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_planeChart

#check TopComb.continuous_diskFun
/-- info: 'TopComb.continuous_diskFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_diskFun

#check TopComb.diskFun_one
/-- info: 'TopComb.diskFun_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diskFun_one

#check TopComb.toK_diskLine
/-- info: 'TopComb.toK_diskLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toK_diskLine

#check TopComb.toK_diskConjLine
/-- info: 'TopComb.toK_diskConjLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toK_diskConjLine

#check TopComb.continuousOn_tubeIdem
/-- info: 'TopComb.continuousOn_tubeIdem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_tubeIdem

#check TopComb.tubeIdem_local
/-- info: 'TopComb.tubeIdem_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeIdem_local

#check TopComb.exists_localTube
/-- info: 'TopComb.exists_localTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_localTube

#check TopComb.pull_sphereSlice
/-- info: 'TopComb.pull_sphereSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_sphereSlice

#check TopComb.exists_pull_sphereZeroIncl_eq
/-- info: 'TopComb.exists_pull_sphereZeroIncl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pull_sphereZeroIncl_eq

#check TopComb.continuous_extend_of_isCompact
/-- info: 'TopComb.continuous_extend_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extend_of_isCompact

#check TopComb.character_lambda_scalarRep
/-- info: 'TopComb.character_lambda_scalarRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.character_lambda_scalarRep

#check TopComb.TubeDatum.eq_of_mem_ball
/-- info: 'TopComb.TubeDatum.eq_of_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeDatum.eq_of_mem_ball

#check TopComb.TubeDatum.exists_disk
/-- info: 'TopComb.TubeDatum.exists_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeDatum.exists_disk

#check TopComb.TubeDatum.exists_sum_trace_eq
/-- info: 'TopComb.TubeDatum.exists_sum_trace_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TubeDatum.exists_sum_trace_eq

#check TopComb.Clifford.exists_continuous_isGrading
/-- info: 'TopComb.Clifford.exists_continuous_isGrading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.exists_continuous_isGrading

#check TopComb.Clifford.IsGrading.lowMat
/-- info: 'TopComb.Clifford.IsGrading.lowMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.IsGrading.lowMat

#check TopComb.Clifford.IsGrading.exists_eq_kronecker_sigma
/-- info: 'TopComb.Clifford.IsGrading.exists_eq_kronecker_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Clifford.IsGrading.exists_eq_kronecker_sigma

#check TopComb.isGrading_conj
/-- info: 'TopComb.isGrading_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGrading_conj

#check TopComb.tubeRep_mul_grading
/-- info: 'TopComb.tubeRep_mul_grading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tubeRep_mul_grading

#check TopComb.three_mul_eq_sum
/-- info: 'TopComb.three_mul_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.three_mul_eq_sum

#check TopComb.shift_eq_of_charCoord
/-- info: 'TopComb.shift_eq_of_charCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.shift_eq_of_charCoord

#check TopComb.eq_zero_of_coords
/-- info: 'TopComb.eq_zero_of_coords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_coords

#check TopComb.charMap_eq
/-- info: 'TopComb.charMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.charMap_eq

#check TopComb.fderiv_charMap_eq_zero
/-- info: 'TopComb.fderiv_charMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fderiv_charMap_eq_zero

#check TopComb.exists_characterEmbedding
/-- info: 'TopComb.exists_characterEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_characterEmbedding

#check TopComb.StableFrame.exists_isGrading
/-- info: 'TopComb.StableFrame.exists_isGrading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableFrame.exists_isGrading

#check TopComb.wtVec_mfderiv
/-- info: 'TopComb.wtVec_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wtVec_mfderiv

#check TopComb.StableFrame.exists_equivariant_isGrading
/-- info: 'TopComb.StableFrame.exists_equivariant_isGrading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableFrame.exists_equivariant_isGrading

#check TopComb.isIntegral_repRingCharacter
/-- info: 'TopComb.isIntegral_repRingCharacter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIntegral_repRingCharacter

#check TopComb.exists_eq_consVec
/-- info: 'TopComb.exists_eq_consVec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_consVec

#check TopComb.exists_grading_complexPart
/-- info: 'TopComb.exists_grading_complexPart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_grading_complexPart

#check TopComb.exists_tubeDatum
/-- info: 'TopComb.exists_tubeDatum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tubeDatum

#check TopComb.StableFrame.exists_signs_isolated_fixedPoints
/-- info: 'TopComb.StableFrame.exists_signs_isolated_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableFrame.exists_signs_isolated_fixedPoints

#check TopComb.StableFrame.three_pow_le_sq_card_fixedPoints
/-- info: 'TopComb.StableFrame.three_pow_le_sq_card_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableFrame.three_pow_le_sq_card_fixedPoints

#check TopComb.contMDiffAt_sphere_of_coe
/-- info: 'TopComb.contMDiffAt_sphere_of_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffAt_sphere_of_coe

#check TopComb.eq_zero_of_mfderiv_radialProj
/-- info: 'TopComb.eq_zero_of_mfderiv_radialProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_mfderiv_radialProj

#check TopComb.isOpen_singleton_of_isLocallyEuclideanAt_zero
/-- info: 'TopComb.isOpen_singleton_of_isLocallyEuclideanAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_singleton_of_isLocallyEuclideanAt_zero

#check TopComb.natCard_and_finrank_fixedTangentSubspace_sphere_prod
/-- info: 'TopComb.natCard_and_finrank_fixedTangentSubspace_sphere_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_and_finrank_fixedTangentSubspace_sphere_prod

#check TopComb.point_add_sphere_sphere_prod_eq
/-- info: 'TopComb.point_add_sphere_sphere_prod_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.point_add_sphere_sphere_prod_eq
