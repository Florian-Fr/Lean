module

import TopComb.CompactLie.KernelSpectrum

/-! # Axiom audit of the library: characteristic functions of a symmetric kernel

Prints the statements of `TopComb.CompactLie.KernelSpectrum` (the facts (a)–(c) of Section 0.4
of Bredon's *Introduction to Compact Transformation Groups*, with the integral operator of a
continuous kernel on `L²` and on continuous functions) and checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/KernelSpectrum.lean`. -/

#check TopComb.finite_setOf_le_abs_of_orthonormal
/-- info: 'TopComb.finite_setOf_le_abs_of_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_le_abs_of_orthonormal

#check TopComb.finite_setOf_le_abs_hasEigenvalue
/-- info: 'TopComb.finite_setOf_le_abs_hasEigenvalue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_le_abs_hasEigenvalue

#check TopComb.countable_setOf_hasEigenvalue_ne_zero
/-- info: 'TopComb.countable_setOf_hasEigenvalue_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_setOf_hasEigenvalue_ne_zero

#check TopComb.exists_orthonormal_eigenvectors_of_isCompactOperator
/-- info: 'TopComb.exists_orthonormal_eigenvectors_of_isCompactOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthonormal_eigenvectors_of_isCompactOperator

#check TopComb.integrable_lpTwo
/-- info: 'TopComb.integrable_lpTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integrable_lpTwo

#check TopComb.integrable_smul_lpTwo
/-- info: 'TopComb.integrable_smul_lpTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integrable_smul_lpTwo

#check TopComb.integral_norm_le_norm_lpTwo
/-- info: 'TopComb.integral_norm_le_norm_lpTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integral_norm_le_norm_lpTwo

#check TopComb.norm_integral_smul_le
/-- info: 'TopComb.norm_integral_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_integral_smul_le

#check TopComb.integralSmulCLM
/-- info: 'TopComb.integralSmulCLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralSmulCLM

#check TopComb.integralSmulCLM_apply
/-- info: 'TopComb.integralSmulCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralSmulCLM_apply

#check TopComb.kernelSection
/-- info: 'TopComb.kernelSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelSection

#check TopComb.kernelSection_apply
/-- info: 'TopComb.kernelSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelSection_apply

#check TopComb.norm_kernelSection_le
/-- info: 'TopComb.norm_kernelSection_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_kernelSection_le

#check TopComb.kernelIntegralₗ
/-- info: 'TopComb.kernelIntegralₗ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelIntegralₗ

#check TopComb.norm_kernelIntegralₗ_le
/-- info: 'TopComb.norm_kernelIntegralₗ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_kernelIntegralₗ_le

#check TopComb.kernelIntegral
/-- info: 'TopComb.kernelIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelIntegral

#check TopComb.kernelIntegral_apply
/-- info: 'TopComb.kernelIntegral_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelIntegral_apply

#check TopComb.norm_kernelIntegral_apply_le
/-- info: 'TopComb.norm_kernelIntegral_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_kernelIntegral_apply_le

#check TopComb.norm_kernelIntegral_apply_sub_le
/-- info: 'TopComb.norm_kernelIntegral_apply_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_kernelIntegral_apply_sub_le

#check TopComb.kernelUnitBallImage
/-- info: 'TopComb.kernelUnitBallImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelUnitBallImage

#check TopComb.kernelUnitBallImage_apply_mem
/-- info: 'TopComb.kernelUnitBallImage_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelUnitBallImage_apply_mem

#check TopComb.equicontinuous_kernelUnitBallImage
/-- info: 'TopComb.equicontinuous_kernelUnitBallImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equicontinuous_kernelUnitBallImage

#check TopComb.isCompactOperator_kernelIntegral
/-- info: 'TopComb.isCompactOperator_kernelIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactOperator_kernelIntegral

#check TopComb.kernelOperatorL2
/-- info: 'TopComb.kernelOperatorL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperatorL2

#check TopComb.kernelOperatorL2_apply
/-- info: 'TopComb.kernelOperatorL2_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperatorL2_apply

#check TopComb.isCompactOperator_kernelOperatorL2
/-- info: 'TopComb.isCompactOperator_kernelOperatorL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompactOperator_kernelOperatorL2

#check TopComb.kernelIntegralOperator
/-- info: 'TopComb.kernelIntegralOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelIntegralOperator

#check TopComb.kernelIntegralOperator_eq
/-- info: 'TopComb.kernelIntegralOperator_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelIntegralOperator_eq

#check TopComb.kernelIntegralOperator_apply
/-- info: 'TopComb.kernelIntegralOperator_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelIntegralOperator_apply

#check TopComb.toLp_kernelIntegralOperator
/-- info: 'TopComb.toLp_kernelIntegralOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toLp_kernelIntegralOperator

#check TopComb.inner_toLp_toLp
/-- info: 'TopComb.inner_toLp_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_toLp_toLp

#check TopComb.weightedKernelSection
/-- info: 'TopComb.weightedKernelSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightedKernelSection

#check TopComb.weightedKernelSection_apply
/-- info: 'TopComb.weightedKernelSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weightedKernelSection_apply

#check TopComb.inner_kernelOperatorL2_toLp
/-- info: 'TopComb.inner_kernelOperatorL2_toLp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_kernelOperatorL2_toLp

#check TopComb.integral_weightedKernelSection
/-- info: 'TopComb.integral_weightedKernelSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integral_weightedKernelSection

#check TopComb.isSymmetric_kernelOperatorL2
/-- info: 'TopComb.isSymmetric_kernelOperatorL2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSymmetric_kernelOperatorL2

#check TopComb.integral_inner_kernelIntegralOperator_comm
/-- info: 'TopComb.integral_inner_kernelIntegralOperator_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integral_inner_kernelIntegralOperator_comm

#check TopComb.kernelOperatorL2_toLp_eq_smul
/-- info: 'TopComb.kernelOperatorL2_toLp_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.kernelOperatorL2_toLp_eq_smul

#check TopComb.finite_setOf_charValue
/-- info: 'TopComb.finite_setOf_charValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_charValue

#check TopComb.finiteDimensional_eigenspace_kernelIntegralOperator
/-- info: 'TopComb.finiteDimensional_eigenspace_kernelIntegralOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteDimensional_eigenspace_kernelIntegralOperator

#check TopComb.exists_orthonormal_charFunction_hasSum
/-- info: 'TopComb.exists_orthonormal_charFunction_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthonormal_charFunction_hasSum
