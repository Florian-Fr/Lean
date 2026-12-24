module

import TopComb.Smooth.HaarAverage
import TopComb.Smooth.IsotopyPolynomial
import TopComb.Smooth.IsotopyRealAction
import TopComb.Smooth.IsotopyLocalHomeomorph
import TopComb.Smooth.IsotopyEquivariant
import TopComb.Smooth.IsotopyFixedPoints

/-! # Axiom audit of the library: smooth averages and equivariant isotopies

Prints the statements on smooth Haar averages, equivariant isotopies and the related results of
Chapter VI of Bredon's *Introduction to Compact Transformation Groups*, and checks that each
depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/SmoothIsotopy.lean`. -/

#check TopComb.contMDiff_integral_haar
/-- info: 'TopComb.contMDiff_integral_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_integral_haar

#check TopComb.contMDiff_totalSpace_integral
/-- info: 'TopComb.contMDiff_totalSpace_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_totalSpace_integral

#check TopComb.averageVectorFieldIntegrand
/-- info: 'TopComb.averageVectorFieldIntegrand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.averageVectorFieldIntegrand

#check TopComb.averageVectorField
/-- info: 'TopComb.averageVectorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.averageVectorField

#check TopComb.tangentBundle_mk_congr
/-- info: 'TopComb.tangentBundle_mk_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tangentBundle_mk_congr

#check TopComb.mfderiv_apply_congr_point
/-- info: 'TopComb.mfderiv_apply_congr_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_apply_congr_point

#check TopComb.mfderiv_apply_congr_map
/-- info: 'TopComb.mfderiv_apply_congr_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_apply_congr_map

#check TopComb.averageVectorField_eq_of_forall
/-- info: 'TopComb.averageVectorField_eq_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.averageVectorField_eq_of_forall

#check TopComb.mfderiv_smul_averageVectorField
/-- info: 'TopComb.mfderiv_smul_averageVectorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_smul_averageVectorField

#check TopComb.contMDiff_averageVectorField_family
/-- info: 'TopComb.contMDiff_averageVectorField_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_averageVectorField_family

#check TopComb.contMDiff_averageVectorField
/-- info: 'TopComb.contMDiff_averageVectorField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_averageVectorField

#check TopComb.X_sub_one_pow_dvd_comp_X_pow_iff
/-- info: 'TopComb.X_sub_one_pow_dvd_comp_X_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.X_sub_one_pow_dvd_comp_X_pow_iff

#check TopComb.one_sub_X_pow_dvd_comp_X_pow_iff
/-- info: 'TopComb.one_sub_X_pow_dvd_comp_X_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.one_sub_X_pow_dvd_comp_X_pow_iff

#check TopComb.mfderiv_vadd_const_eq_zero_iff
/-- info: 'TopComb.mfderiv_vadd_const_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_vadd_const_eq_zero_iff

#check TopComb.setOf_forall_vadd_eq_eq_setOf_mfderiv_eq_zero
/-- info: 'TopComb.setOf_forall_vadd_eq_eq_setOf_mfderiv_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.setOf_forall_vadd_eq_eq_setOf_mfderiv_eq_zero

#check TopComb.exists_isOpen_injOn_of_isLocalHomeomorph
/-- info: 'TopComb.exists_isOpen_injOn_of_isLocalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_injOn_of_isLocalHomeomorph

#check TopComb.exists_isOpenEmbedding_restrict_of_isLocalHomeomorph
/-- info: 'TopComb.exists_isOpenEmbedding_restrict_of_isLocalHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpenEmbedding_restrict_of_isLocalHomeomorph

#check TopComb.contMDiff_totalSpace_sub
/-- info: 'TopComb.contMDiff_totalSpace_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_totalSpace_sub

#check TopComb.diffeotopyOfReal
/-- info: 'TopComb.diffeotopyOfReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diffeotopyOfReal

#check TopComb.diffeotopyOfReal_apply
/-- info: 'TopComb.diffeotopyOfReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diffeotopyOfReal_apply

#check TopComb.isotopyVelocity
/-- info: 'TopComb.isotopyVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyVelocity

#check TopComb.isotopyVelocity_apply
/-- info: 'TopComb.isotopyVelocity_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyVelocity_apply

#check TopComb.contMDiff_isotopyVelocity
/-- info: 'TopComb.contMDiff_isotopyVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_isotopyVelocity

#check TopComb.hasMFDerivAt_isotopyVelocity
/-- info: 'TopComb.hasMFDerivAt_isotopyVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasMFDerivAt_isotopyVelocity

#check TopComb.mfderiv_inv_smul_apply_mfderiv_smul
/-- info: 'TopComb.mfderiv_inv_smul_apply_mfderiv_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_inv_smul_apply_mfderiv_smul

#check TopComb.mfderiv_motion_apply_mfderiv_inverse
/-- info: 'TopComb.mfderiv_motion_apply_mfderiv_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_motion_apply_mfderiv_inverse

#check TopComb.averagedIsotopyVelocity
/-- info: 'TopComb.averagedIsotopyVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.averagedIsotopyVelocity

#check TopComb.isotopyCorrection
/-- info: 'TopComb.isotopyCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyCorrection

#check TopComb.contMDiff_averagedIsotopyVelocity
/-- info: 'TopComb.contMDiff_averagedIsotopyVelocity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_averagedIsotopyVelocity

#check TopComb.averagedIsotopyVelocity_eq
/-- info: 'TopComb.averagedIsotopyVelocity_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.averagedIsotopyVelocity_eq

#check TopComb.contMDiff_isotopyCorrection
/-- info: 'TopComb.contMDiff_isotopyCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_isotopyCorrection

#check TopComb.isotopyCorrection_eq_zero
/-- info: 'TopComb.isotopyCorrection_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyCorrection_eq_zero

#check TopComb.isotopyCorrection_eq_zero_of_stationary
/-- info: 'TopComb.isotopyCorrection_eq_zero_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyCorrection_eq_zero_of_stationary

#check TopComb.hasMFDerivAt_motion_correctionFlow
/-- info: 'TopComb.hasMFDerivAt_motion_correctionFlow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasMFDerivAt_motion_correctionFlow

#check TopComb.motion_correctionFlow_smul
/-- info: 'TopComb.motion_correctionFlow_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.motion_correctionFlow_smul

#check TopComb.contMDiff_comp_projIcc
/-- info: 'TopComb.contMDiff_comp_projIcc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_comp_projIcc

#check TopComb.exists_equivariant_diffeotopy_of_real
/-- info: 'TopComb.exists_equivariant_diffeotopy_of_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_diffeotopy_of_real

#check TopComb.exists_equivariant_diffeotopy
/-- info: 'TopComb.exists_equivariant_diffeotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_diffeotopy

#check TopComb.diffeotopy_symm_apply_apply
/-- info: 'TopComb.diffeotopy_symm_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diffeotopy_symm_apply_apply

#check TopComb.diffeotopy_apply_symm_apply
/-- info: 'TopComb.diffeotopy_apply_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diffeotopy_apply_symm_apply

#check TopComb.isotopyChartField
/-- info: 'TopComb.isotopyChartField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyChartField

#check TopComb.isotopyChartField_of_mem
/-- info: 'TopComb.isotopyChartField_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyChartField_of_mem

#check TopComb.isotopyChartField_eq_zero
/-- info: 'TopComb.isotopyChartField_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyChartField_eq_zero

#check TopComb.isInvertible_mfderiv_of_mem_source
/-- info: 'TopComb.isInvertible_mfderiv_of_mem_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInvertible_mfderiv_of_mem_source

#check TopComb.mfderiv_apply_mfderiv_symm
/-- info: 'TopComb.mfderiv_apply_mfderiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mfderiv_apply_mfderiv_symm

#check TopComb.isotopyChartField_symm
/-- info: 'TopComb.isotopyChartField_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotopyChartField_symm

#check TopComb.contMDiff_isotopyChartField
/-- info: 'TopComb.contMDiff_isotopyChartField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_isotopyChartField

#check TopComb.hasMFDerivAt_isotopyChartField
/-- info: 'TopComb.hasMFDerivAt_isotopyChartField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasMFDerivAt_isotopyChartField

#check TopComb.EquivariantlyIsotopic
/-- info: 'TopComb.EquivariantlyIsotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantlyIsotopic

#check TopComb.EquivariantlyIsotopic.refl
/-- info: 'TopComb.EquivariantlyIsotopic.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantlyIsotopic.refl

#check TopComb.EquivariantlyIsotopic.symm
/-- info: 'TopComb.EquivariantlyIsotopic.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantlyIsotopic.symm

#check TopComb.EquivariantlyIsotopic.trans
/-- info: 'TopComb.EquivariantlyIsotopic.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantlyIsotopic.trans

#check TopComb.eventually_equivariantlyIsotopic
/-- info: 'TopComb.eventually_equivariantlyIsotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_equivariantlyIsotopic

#check TopComb.exists_equivariant_diffeotopy_apply_eq
/-- info: 'TopComb.exists_equivariant_diffeotopy_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_diffeotopy_apply_eq
