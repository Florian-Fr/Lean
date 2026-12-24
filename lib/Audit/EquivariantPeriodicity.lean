module

import TopComb.KTheory.EquivariantPeriodicity.BottClass
import TopComb.KTheory.EquivariantPeriodicity.CompressedIdempotents
import TopComb.KTheory.EquivariantPeriodicity.CompressedInverse
import TopComb.KTheory.EquivariantPeriodicity.FibreIntegral
import TopComb.KTheory.EquivariantPeriodicity.HopfIndex
import TopComb.KTheory.EquivariantPeriodicity.IndexBundles
import TopComb.KTheory.EquivariantPeriodicity.IndexExistence
import TopComb.KTheory.EquivariantPeriodicity.IndexMap
import TopComb.KTheory.EquivariantPeriodicity.IndexOperations
import TopComb.KTheory.EquivariantPeriodicity.IndexUnique
import TopComb.KTheory.EquivariantPeriodicity.IntegralDegrees
import TopComb.KTheory.EquivariantPeriodicity.OperatorKernels
import TopComb.KTheory.EquivariantPeriodicity.PairPeriodicity
import TopComb.KTheory.EquivariantPeriodicity.PolynomialProjection
import TopComb.KTheory.EquivariantPeriodicity.ProjectiveLine
import TopComb.KTheory.EquivariantPeriodicity.ReducedPeriodicity
import TopComb.KTheory.EquivariantPeriodicity.SphereExchange
import TopComb.KTheory.EquivariantPeriodicity.SphereKernel
import TopComb.KTheory.EquivariantPeriodicity.SphereProduct
import TopComb.KTheory.EquivariantPeriodicity.SphereQuotient

/-! # Axiom audit of Bott periodicity in equivariant K-theory

Prints the definitions and main results of `KTheory/EquivariantPeriodicity/` (the index homomorphism
`K_G(X × S²) → K_G(X)` from the projections onto homogeneous polynomials, the product theorem
`K_G(X) ⊗ K(S²) ≅ K_G(X × S²)`, Bott periodicity for the groups of pairs, and the groups in all
integral degrees; T. tom Dieck, *Transformation Groups*, IV.(10.21)) and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/EquivariantPeriodicity.lean`.
-/

#check @TopComb.SphereKernel.Param
/--
info: 'TopComb.SphereKernel.Param'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.Param

#check @TopComb.SphereKernel.coordZero
/--
info: 'TopComb.SphereKernel.coordZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coordZero

#check @TopComb.SphereKernel.coordOne
/--
info: 'TopComb.SphereKernel.coordOne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coordOne

#check @TopComb.SphereKernel.continuous_coordZero
/--
info: 'TopComb.SphereKernel.continuous_coordZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_coordZero

#check @TopComb.SphereKernel.continuous_coordOne
/--
info: 'TopComb.SphereKernel.continuous_coordOne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_coordOne

#check @TopComb.SphereKernel.conj_mul_coordZero
/--
info: 'TopComb.SphereKernel.conj_mul_coordZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.conj_mul_coordZero

#check @TopComb.SphereKernel.conj_exp_mul
/--
info: 'TopComb.SphereKernel.conj_exp_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.conj_exp_mul

#check @TopComb.SphereKernel.conj_mul_coordOne
/--
info: 'TopComb.SphereKernel.conj_mul_coordOne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.conj_mul_coordOne

#check @TopComb.SphereKernel.integral_unitInterval
/--
info: 'TopComb.SphereKernel.integral_unitInterval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_unitInterval

#check @TopComb.SphereKernel.integral_exp_int
/--
info: 'TopComb.SphereKernel.integral_exp_int'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_exp_int

#check @TopComb.SphereKernel.integral_pow_mul_one_sub_pow
/--
info: 'TopComb.SphereKernel.integral_pow_mul_one_sub_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_pow_mul_one_sub_pow

#check @TopComb.SphereKernel.monomial
/--
info: 'TopComb.SphereKernel.monomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.monomial

#check @TopComb.SphereKernel.dualMonomial
/--
info: 'TopComb.SphereKernel.dualMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.dualMonomial

#check @TopComb.SphereKernel.continuous_monomial
/--
info: 'TopComb.SphereKernel.continuous_monomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_monomial

#check @TopComb.SphereKernel.continuous_dualMonomial
/--
info: 'TopComb.SphereKernel.continuous_dualMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_dualMonomial

#check @TopComb.SphereKernel.integral_conj_monomial_mul
/--
info: 'TopComb.SphereKernel.integral_conj_monomial_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_conj_monomial_mul

#check @TopComb.SphereKernel.integral_conj_monomial_mul_self
/--
info: 'TopComb.SphereKernel.integral_conj_monomial_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_conj_monomial_mul_self

#check @TopComb.SphereKernel.integral_dualMonomial_mul_monomial
/--
info: 'TopComb.SphereKernel.integral_dualMonomial_mul_monomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_dualMonomial_mul_monomial

#check @TopComb.SphereKernel.pairing
/--
info: 'TopComb.SphereKernel.pairing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.pairing

#check @TopComb.SphereKernel.kernel
/--
info: 'TopComb.SphereKernel.kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.kernel

#check @TopComb.SphereKernel.continuous_pairing
/--
info: 'TopComb.SphereKernel.continuous_pairing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_pairing

#check @TopComb.SphereKernel.continuous_kernel
/--
info: 'TopComb.SphereKernel.continuous_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_kernel

#check @TopComb.SphereKernel.continuous_kernel_right
/--
info: 'TopComb.SphereKernel.continuous_kernel_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_kernel_right

#check @TopComb.SphereKernel.kernel_eq_sum
/--
info: 'TopComb.SphereKernel.kernel_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.kernel_eq_sum

#check @TopComb.SphereKernel.pairing_self
/--
info: 'TopComb.SphereKernel.pairing_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.pairing_self

#check @TopComb.SphereKernel.conj_pairing
/--
info: 'TopComb.SphereKernel.conj_pairing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.conj_pairing

#check @TopComb.SphereKernel.norm_pairing_le
/--
info: 'TopComb.SphereKernel.norm_pairing_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_pairing_le

#check @TopComb.SphereKernel.integrable_of_continuous
/--
info: 'TopComb.SphereKernel.integrable_of_continuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integrable_of_continuous

#check @TopComb.SphereKernel.integral_kernel_mul_kernel
/--
info: 'TopComb.SphereKernel.integral_kernel_mul_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_kernel_mul_kernel

#check @TopComb.SphereKernel.integral_norm_pairing_pow_even
/--
info: 'TopComb.SphereKernel.integral_norm_pairing_pow_even'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_norm_pairing_pow_even

#check @TopComb.SphereKernel.integral_norm_pairing_pow_le
/--
info: 'TopComb.SphereKernel.integral_norm_pairing_pow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_norm_pairing_pow_le

#check @TopComb.SphereKernel.norm_kernel
/--
info: 'TopComb.SphereKernel.norm_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_kernel

#check @TopComb.SphereKernel.integral_norm_kernel_le
/--
info: 'TopComb.SphereKernel.integral_norm_kernel_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_norm_kernel_le

#check @TopComb.SphereKernel.eventually_integral_kernel_mul_le
/--
info: 'TopComb.SphereKernel.eventually_integral_kernel_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.eventually_integral_kernel_mul_le

#check @TopComb.SphereKernel.constSmul
/--
info: 'TopComb.SphereKernel.constSmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.constSmul

#check @TopComb.SphereKernel.constSmul_apply
/--
info: 'TopComb.SphereKernel.constSmul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.constSmul_apply

#check @TopComb.SphereKernel.integralSmul
/--
info: 'TopComb.SphereKernel.integralSmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integralSmul

#check @TopComb.SphereKernel.integralSmul_apply
/--
info: 'TopComb.SphereKernel.integralSmul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integralSmul_apply

#check @TopComb.SphereKernel.evalPoly
/--
info: 'TopComb.SphereKernel.evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.evalPoly

#check @TopComb.SphereKernel.coeffPoly
/--
info: 'TopComb.SphereKernel.coeffPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coeffPoly

#check @TopComb.SphereKernel.evalPoly_apply
/--
info: 'TopComb.SphereKernel.evalPoly_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.evalPoly_apply

#check @TopComb.SphereKernel.coeffPoly_apply
/--
info: 'TopComb.SphereKernel.coeffPoly_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coeffPoly_apply

#check @TopComb.SphereKernel.coeffPoly_comp_evalPoly
/--
info: 'TopComb.SphereKernel.coeffPoly_comp_evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coeffPoly_comp_evalPoly

#check @TopComb.SphereKernel.kernel_eq_sum_fin
/--
info: 'TopComb.SphereKernel.kernel_eq_sum_fin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.kernel_eq_sum_fin

#check @TopComb.SphereKernel.evalPoly_coeffPoly_apply
/--
info: 'TopComb.SphereKernel.evalPoly_coeffPoly_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.evalPoly_coeffPoly_apply

#check @TopComb.SphereKernel.norm_integral_kernel_smul_le
/--
info: 'TopComb.SphereKernel.norm_integral_kernel_smul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_integral_kernel_smul_le

#check @TopComb.SphereKernel.norm_evalPoly_comp_coeffPoly_le
/--
info: 'TopComb.SphereKernel.norm_evalPoly_comp_coeffPoly_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_evalPoly_comp_coeffPoly_le

#check @TopComb.SphereKernel.mulOp
/--
info: 'TopComb.SphereKernel.mulOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.mulOp

#check @TopComb.SphereKernel.mulOp_apply
/--
info: 'TopComb.SphereKernel.mulOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.mulOp_apply

#check @TopComb.SphereKernel.norm_mulOp_le
/--
info: 'TopComb.SphereKernel.norm_mulOp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_mulOp_le

#check @TopComb.SphereKernel.mulOp_mul
/--
info: 'TopComb.SphereKernel.mulOp_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.mulOp_mul

#check @TopComb.SphereKernel.continuous_mulOp
/--
info: 'TopComb.SphereKernel.continuous_mulOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_mulOp

#check @TopComb.SphereKernel.familyOp
/--
info: 'TopComb.SphereKernel.familyOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.familyOp

#check @TopComb.SphereKernel.familyOp_apply
/--
info: 'TopComb.SphereKernel.familyOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.familyOp_apply

#check @TopComb.SphereKernel.continuous_familyOp
/--
info: 'TopComb.SphereKernel.continuous_familyOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_familyOp

#check @TopComb.SphereKernel.norm_familyOp_le
/--
info: 'TopComb.SphereKernel.norm_familyOp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_familyOp_le

#check @TopComb.SphereKernel.eventually_norm_commutator_le
/--
info: 'TopComb.SphereKernel.eventually_norm_commutator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.eventually_norm_commutator_le

#check @TopComb.SphereKernel.fibreIntegral
/--
info: 'TopComb.SphereKernel.fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.fibreIntegral

#check @TopComb.SphereKernel.apply_fibreIntegral
/--
info: 'TopComb.SphereKernel.apply_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.apply_fibreIntegral

#check @TopComb.SphereKernel.ext_linearForm
/--
info: 'TopComb.SphereKernel.ext_linearForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.ext_linearForm

#check @TopComb.SphereKernel.map_fibreIntegral
/--
info: 'TopComb.SphereKernel.map_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.map_fibreIntegral

#check @TopComb.SphereKernel.fibreIntegral_add
/--
info: 'TopComb.SphereKernel.fibreIntegral_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.fibreIntegral_add

#check @TopComb.SphereKernel.fibreIntegral_const
/--
info: 'TopComb.SphereKernel.fibreIntegral_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.fibreIntegral_const

#check @TopComb.SphereKernel.continuous_integral_param
/--
info: 'TopComb.SphereKernel.continuous_integral_param'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_integral_param

#check @TopComb.SphereKernel.matrixContinuous_fibreIntegral
/--
info: 'TopComb.SphereKernel.matrixContinuous_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.matrixContinuous_fibreIntegral

#check @TopComb.SphereKernel.matrixContinuous_kernel_smul
/--
info: 'TopComb.SphereKernel.matrixContinuous_kernel_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.matrixContinuous_kernel_smul

#check @TopComb.SphereKernel.exists_bound_of_matrixContinuous
/--
info: 'TopComb.SphereKernel.exists_bound_of_matrixContinuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.exists_bound_of_matrixContinuous

#check @TopComb.SphereKernel.KernelNull.recOn
/--
info: 'TopComb.SphereKernel.KernelNull.recOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.recOn

#check @TopComb.SphereKernel.KernelNull
/--
info: 'TopComb.SphereKernel.KernelNull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull

#check @TopComb.SphereKernel.KernelNull.casesOn
/--
info: 'TopComb.SphereKernel.KernelNull.casesOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.casesOn

#check @TopComb.SphereKernel.KernelNull.linear
/--
info: 'TopComb.SphereKernel.KernelNull.linear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.linear

#check @TopComb.SphereKernel.KernelNull.add
/--
info: 'TopComb.SphereKernel.KernelNull.add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.add

#check @TopComb.SphereKernel.KernelNull.neg
/--
info: 'TopComb.SphereKernel.KernelNull.neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.neg

#check @TopComb.SphereKernel.KernelNull.congr
/--
info: 'TopComb.SphereKernel.KernelNull.congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.congr

#check @TopComb.SphereKernel.KernelNull.pull
/--
info: 'TopComb.SphereKernel.KernelNull.pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.pull

#check @TopComb.SphereKernel.KernelNull.family
/--
info: 'TopComb.SphereKernel.KernelNull.family'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.family

#check @TopComb.SphereKernel.KernelNull.kernel_smul
/--
info: 'TopComb.SphereKernel.KernelNull.kernel_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.kernel_smul

#check @TopComb.SphereKernel.toSphereVec
/--
info: 'TopComb.SphereKernel.toSphereVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.toSphereVec

#check @TopComb.SphereKernel.normSq_add_normSq
/--
info: 'TopComb.SphereKernel.normSq_add_normSq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.normSq_add_normSq

#check @TopComb.SphereKernel.toSphereVec_mem
/--
info: 'TopComb.SphereKernel.toSphereVec_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.toSphereVec_mem

#check @TopComb.SphereKernel.toSphere
/--
info: 'TopComb.SphereKernel.toSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.toSphere

#check @TopComb.SphereKernel.continuous_toSphere
/--
info: 'TopComb.SphereKernel.continuous_toSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_toSphere

#check @TopComb.SphereKernel.toSphere_eq_of_norm_pairing
/--
info: 'TopComb.SphereKernel.toSphere_eq_of_norm_pairing'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.toSphere_eq_of_norm_pairing

#check @TopComb.BurnsideRing.ambientFun_comp_apply
/--
info: 'TopComb.BurnsideRing.ambientFun_comp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_comp_apply

#check @TopComb.BurnsideRing.ambientFun_add_apply
/--
info: 'TopComb.BurnsideRing.ambientFun_add_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_add_apply

#check @TopComb.BurnsideRing.ambientFun_zero_apply
/--
info: 'TopComb.BurnsideRing.ambientFun_zero_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_zero_apply

#check @TopComb.BurnsideRing.ambientFun_injective
/--
info: 'TopComb.BurnsideRing.ambientFun_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_injective

#check @TopComb.BurnsideRing.idemFun
/--
info: 'TopComb.BurnsideRing.idemFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun

#check @TopComb.BurnsideRing.idemFun_comp_ambientFun
/--
info: 'TopComb.BurnsideRing.idemFun_comp_ambientFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_comp_ambientFun

#check @TopComb.BurnsideRing.ambientFun_comp_idemFun
/--
info: 'TopComb.BurnsideRing.ambientFun_comp_idemFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_comp_idemFun

#check @TopComb.BurnsideRing.idemFun_idem
/--
info: 'TopComb.BurnsideRing.idemFun_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_idem

#check @TopComb.BurnsideRing.matrixContinuous_idemFun
/--
info: 'TopComb.BurnsideRing.matrixContinuous_idemFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_idemFun

#check @TopComb.BurnsideRing.homOfAmbientFun
/--
info: 'TopComb.BurnsideRing.homOfAmbientFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOfAmbientFun

#check @TopComb.BurnsideRing.ambientFun_homOfAmbientFun
/--
info: 'TopComb.BurnsideRing.ambientFun_homOfAmbientFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_homOfAmbientFun

#check @TopComb.BurnsideRing.SphereProd
/--
info: 'TopComb.BurnsideRing.SphereProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.SphereProd

#check @TopComb.BurnsideRing.spherePt
/--
info: 'TopComb.BurnsideRing.spherePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.spherePt

#check @TopComb.BurnsideRing.smul_spherePt
/--
info: 'TopComb.BurnsideRing.smul_spherePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.smul_spherePt

#check @TopComb.BurnsideRing.continuous_spherePt
/--
info: 'TopComb.BurnsideRing.continuous_spherePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_spherePt

#check @TopComb.BurnsideRing.spherePt_eq
/--
info: 'TopComb.BurnsideRing.spherePt_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.spherePt_eq

#check @TopComb.BurnsideRing.IndexMaps
/--
info: 'TopComb.BurnsideRing.IndexMaps'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps

#check @TopComb.BurnsideRing.IndexMaps.noConfusion
/--
info: 'TopComb.BurnsideRing.IndexMaps.noConfusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.noConfusion

#check @TopComb.BurnsideRing.IndexMaps.recOn
/--
info: 'TopComb.BurnsideRing.IndexMaps.recOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.recOn

#check @TopComb.BurnsideRing.IndexMaps.casesOn
/--
info: 'TopComb.BurnsideRing.IndexMaps.casesOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.casesOn

#check @TopComb.BurnsideRing.IndexMaps.ext_iff
/--
info: 'TopComb.BurnsideRing.IndexMaps.ext_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.ext_iff

#check @TopComb.BurnsideRing.IndexMaps.ext
/--
info: 'TopComb.BurnsideRing.IndexMaps.ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.ext

#check @TopComb.BurnsideRing.IndexMaps.mk.noConfusion
/--
info: 'TopComb.BurnsideRing.IndexMaps.mk.noConfusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.mk.noConfusion

#check @TopComb.BurnsideRing.IndexDatum.noConfusion
/--
info: 'TopComb.BurnsideRing.IndexDatum.noConfusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.noConfusion

#check @TopComb.BurnsideRing.IndexDatum
/--
info: 'TopComb.BurnsideRing.IndexDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum

#check @TopComb.BurnsideRing.IndexDatum.recOn
/--
info: 'TopComb.BurnsideRing.IndexDatum.recOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.recOn

#check @TopComb.BurnsideRing.IndexDatum.casesOn
/--
info: 'TopComb.BurnsideRing.IndexDatum.casesOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.casesOn

#check @TopComb.BurnsideRing.IndexDatum.mk.noConfusion
/--
info: 'TopComb.BurnsideRing.IndexDatum.mk.noConfusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.mk.noConfusion

#check @TopComb.BurnsideRing.IndexMaps.kernelFun
/--
info: 'TopComb.BurnsideRing.IndexMaps.kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.kernelFun

#check @TopComb.BurnsideRing.IndexMaps.continuous_kernelFun
/--
info: 'TopComb.BurnsideRing.IndexMaps.continuous_kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.continuous_kernelFun

#check @TopComb.BurnsideRing.IndexMaps.modelFun
/--
info: 'TopComb.BurnsideRing.IndexMaps.modelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.modelFun

#check @TopComb.BurnsideRing.IndexMaps.continuous_modelFun
/--
info: 'TopComb.BurnsideRing.IndexMaps.continuous_modelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.continuous_modelFun

#check @TopComb.BurnsideRing.indexDefect
/--
info: 'TopComb.BurnsideRing.indexDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexDefect

#check @TopComb.BurnsideRing.continuous_indexDefect
/--
info: 'TopComb.BurnsideRing.continuous_indexDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_indexDefect

#check @TopComb.BurnsideRing.IsIndex
/--
info: 'TopComb.BurnsideRing.IsIndex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex

#check @TopComb.BurnsideRing.sandwich
/--
info: 'TopComb.BurnsideRing.sandwich'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sandwich

#check @TopComb.BurnsideRing.sandwich_apply
/--
info: 'TopComb.BurnsideRing.sandwich_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sandwich_apply

#check @TopComb.BurnsideRing.IndexMaps.matrixContinuous_ambientFun_spherePt
/--
info: 'TopComb.BurnsideRing.IndexMaps.matrixContinuous_ambientFun_spherePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.matrixContinuous_ambientFun_spherePt

#check @TopComb.BurnsideRing.IndexMaps.map
/--
info: 'TopComb.BurnsideRing.IndexMaps.map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.map

#check @TopComb.BurnsideRing.IndexMaps.continuous_incl_comp_retr
/--
info: 'TopComb.BurnsideRing.IndexMaps.continuous_incl_comp_retr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.continuous_incl_comp_retr

#check @TopComb.BurnsideRing.IndexMaps.map_incl_comp_retr_eq_zero
/--
info: 'TopComb.BurnsideRing.IndexMaps.map_incl_comp_retr_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.map_incl_comp_retr_eq_zero

#check @TopComb.BurnsideRing.IndexMaps.map_retr_comp_incl_eq_zero
/--
info: 'TopComb.BurnsideRing.IndexMaps.map_retr_comp_incl_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.map_retr_comp_incl_eq_zero

#check @TopComb.BurnsideRing.IndexMaps.map_incl_comp_retr
/--
info: 'TopComb.BurnsideRing.IndexMaps.map_incl_comp_retr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.map_incl_comp_retr

#check @TopComb.BurnsideRing.IndexMaps.map_kernelFun
/--
info: 'TopComb.BurnsideRing.IndexMaps.map_kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.map_kernelFun

#check @TopComb.BurnsideRing.IndexMaps.integral_map_incl_comp_retr
/--
info: 'TopComb.BurnsideRing.IndexMaps.integral_map_incl_comp_retr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.integral_map_incl_comp_retr

#check @TopComb.BurnsideRing.IndexMaps.sum
/--
info: 'TopComb.BurnsideRing.IndexMaps.sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexMaps.sum

#check @TopComb.BurnsideRing.kernelNull_map
/--
info: 'TopComb.BurnsideRing.kernelNull_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.kernelNull_map

#check @TopComb.BurnsideRing.kernelNull_model
/--
info: 'TopComb.BurnsideRing.kernelNull_model'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.kernelNull_model

#check @TopComb.BurnsideRing.matrixContinuous_ambient_mul
/--
info: 'TopComb.BurnsideRing.matrixContinuous_ambient_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_ambient_mul

#check @TopComb.BurnsideRing.IndexDatum.ofIso
/--
info: 'TopComb.BurnsideRing.IndexDatum.ofIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.ofIso

#check @TopComb.BurnsideRing.IsIndex.of_iso
/--
info: 'TopComb.BurnsideRing.IsIndex.of_iso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex.of_iso

#check @TopComb.BurnsideRing.IndexDatum.biprod
/--
info: 'TopComb.BurnsideRing.IndexDatum.biprod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.biprod

#check @TopComb.BurnsideRing.IsIndex.biprod
/--
info: 'TopComb.BurnsideRing.IsIndex.biprod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex.biprod

#check @TopComb.BurnsideRing.sphereFst
/--
info: 'TopComb.BurnsideRing.sphereFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereFst

#check @TopComb.BurnsideRing.continuous_sphereFst
/--
info: 'TopComb.BurnsideRing.continuous_sphereFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_sphereFst

#check @TopComb.BurnsideRing.tensorFun
/--
info: 'TopComb.BurnsideRing.tensorFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.tensorFun

#check @TopComb.BurnsideRing.tensorFun_comp
/--
info: 'TopComb.BurnsideRing.tensorFun_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.tensorFun_comp

#check @TopComb.BurnsideRing.tensorLeftHom
/--
info: 'TopComb.BurnsideRing.tensorLeftHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.tensorLeftHom

#check @TopComb.BurnsideRing.tensorLeftHom_apply
/--
info: 'TopComb.BurnsideRing.tensorLeftHom_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.tensorLeftHom_apply

#check @TopComb.BurnsideRing.matrixContinuous_tensorFun
/--
info: 'TopComb.BurnsideRing.matrixContinuous_tensorFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_tensorFun

#check @TopComb.BurnsideRing.idemFun_tensor
/--
info: 'TopComb.BurnsideRing.idemFun_tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_tensor

#check @TopComb.BurnsideRing.idemFun_pull_sphereFst
/--
info: 'TopComb.BurnsideRing.idemFun_pull_sphereFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_pull_sphereFst

#check @TopComb.BurnsideRing.smul_tensorFun
/--
info: 'TopComb.BurnsideRing.smul_tensorFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.smul_tensorFun

#check @TopComb.BurnsideRing.IndexDatum.tensor
/--
info: 'TopComb.BurnsideRing.IndexDatum.tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.tensor

#check @TopComb.BurnsideRing.IsIndex.tensor
/--
info: 'TopComb.BurnsideRing.IsIndex.tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex.tensor

#check @TopComb.BurnsideRing.sphereMap
/--
info: 'TopComb.BurnsideRing.sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereMap

#check @TopComb.BurnsideRing.continuous_sphereMap
/--
info: 'TopComb.BurnsideRing.continuous_sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_sphereMap

#check @TopComb.BurnsideRing.IndexDatum.pull
/--
info: 'TopComb.BurnsideRing.IndexDatum.pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IndexDatum.pull

#check @TopComb.BurnsideRing.IsIndex.pull
/--
info: 'TopComb.BurnsideRing.IsIndex.pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex.pull

#check @TopComb.circleIntegral_partialFractions
/--
info: 'TopComb.circleIntegral_partialFractions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleIntegral_partialFractions

#check @TopComb.norm_nearIdem_sub_le
/--
info: 'TopComb.norm_nearIdem_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_nearIdem_sub_le

#check @TopComb.compressedIdem
/--
info: 'TopComb.compressedIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedIdem

#check @TopComb.compression_mul_self
/--
info: 'TopComb.compression_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compression_mul_self

#check @TopComb.norm_compression_defect_le
/--
info: 'TopComb.norm_compression_defect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_compression_defect_le

#check @TopComb.norm_nearIdem_compression_sub_le
/--
info: 'TopComb.norm_nearIdem_compression_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_nearIdem_compression_sub_le

#check @TopComb.compressedIdem_comp_self
/--
info: 'TopComb.compressedIdem_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedIdem_comp_self

#check @TopComb.norm_conj_compressedIdem_sub_le
/--
info: 'TopComb.norm_conj_compressedIdem_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_conj_compressedIdem_sub_le

#check @TopComb.compression_bounds
/--
info: 'TopComb.compression_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compression_bounds

#check @TopComb.eq_zero_of_compression
/--
info: 'TopComb.eq_zero_of_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_compression

#check @TopComb.norm_inverse_compression_sub_le
/--
info: 'TopComb.norm_inverse_compression_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_inverse_compression_sub_le

#check @TopComb.compressedUnit
/--
info: 'TopComb.compressedUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedUnit

#check @TopComb.compressedInv
/--
info: 'TopComb.compressedInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedInv

#check @TopComb.isUnit_compressedUnit
/--
info: 'TopComb.isUnit_compressedUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isUnit_compressedUnit

#check @TopComb.compressedInv_mul_idem
/--
info: 'TopComb.compressedInv_mul_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedInv_mul_idem

#check @TopComb.idem_mul_compressedInv
/--
info: 'TopComb.idem_mul_compressedInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.idem_mul_compressedInv

#check @TopComb.compressedInv_mul_compression
/--
info: 'TopComb.compressedInv_mul_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedInv_mul_compression

#check @TopComb.norm_compressedInv_sub_le
/--
info: 'TopComb.norm_compressedInv_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_compressedInv_sub_le

#check @TopComb.compressedIdem_natural
/--
info: 'TopComb.compressedIdem_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedIdem_natural

#check @TopComb.compressedInv_natural
/--
info: 'TopComb.compressedInv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compressedInv_natural

#check @TopComb.continuous_compressedIdem
/--
info: 'TopComb.continuous_compressedIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_compressedIdem

#check @TopComb.continuous_compressedInv
/--
info: 'TopComb.continuous_compressedInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_compressedInv

#check @TopComb.SphereKernel.norm_integral_clm_apply_le
/--
info: 'TopComb.SphereKernel.norm_integral_clm_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.norm_integral_clm_apply_le

#check @TopComb.SphereKernel.eq_zero_of_integral_pairs
/--
info: 'TopComb.SphereKernel.eq_zero_of_integral_pairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.eq_zero_of_integral_pairs

#check @TopComb.SphereKernel.apply_eq_sum_coord
/--
info: 'TopComb.SphereKernel.apply_eq_sum_coord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.apply_eq_sum_coord

#check @TopComb.SphereKernel.continuous_linear_comp
/--
info: 'TopComb.SphereKernel.continuous_linear_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_linear_comp

#check @TopComb.SphereKernel.linear_fibreIntegral
/--
info: 'TopComb.SphereKernel.linear_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.linear_fibreIntegral

#check @TopComb.SphereKernel.KernelNull.norm
/--
info: 'TopComb.SphereKernel.KernelNull.norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.KernelNull.norm

#check @TopComb.BurnsideRing.CoordSpace
/--
info: 'TopComb.BurnsideRing.CoordSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.CoordSpace

#check @TopComb.BurnsideRing.coordEquiv
/--
info: 'TopComb.BurnsideRing.coordEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordEquiv

#check @TopComb.BurnsideRing.homOp
/--
info: 'TopComb.BurnsideRing.homOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp

#check @TopComb.BurnsideRing.homOp_apply
/--
info: 'TopComb.BurnsideRing.homOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_apply

#check @TopComb.BurnsideRing.homOp_comp
/--
info: 'TopComb.BurnsideRing.homOp_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_comp

#check @TopComb.BurnsideRing.homOp_id
/--
info: 'TopComb.BurnsideRing.homOp_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_id

#check @TopComb.BurnsideRing.homOp_injective
/--
info: 'TopComb.BurnsideRing.homOp_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_injective

#check @TopComb.BurnsideRing.endDet_ne_zero_of_injective
/--
info: 'TopComb.BurnsideRing.endDet_ne_zero_of_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.endDet_ne_zero_of_injective

#check @TopComb.BurnsideRing.compareFun
/--
info: 'TopComb.BurnsideRing.compareFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.compareFun

#check @TopComb.BurnsideRing.continuous_compare
/--
info: 'TopComb.BurnsideRing.continuous_compare'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_compare

#check @TopComb.BurnsideRing.continuous_compare_fibre
/--
info: 'TopComb.BurnsideRing.continuous_compare_fibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_compare_fibre

#check @TopComb.BurnsideRing.compareFun_naturality
/--
info: 'TopComb.BurnsideRing.compareFun_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.compareFun_naturality

#check @TopComb.BurnsideRing.compareHom
/--
info: 'TopComb.BurnsideRing.compareHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.compareHom

#check @TopComb.BurnsideRing.ambientFun_compareHom
/--
info: 'TopComb.BurnsideRing.ambientFun_compareHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_compareHom

#check @TopComb.BurnsideRing.homOp_compareFun_apply
/--
info: 'TopComb.BurnsideRing.homOp_compareFun_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_compareFun_apply

#check @TopComb.BurnsideRing.endDet_compareHom_ne_zero
/--
info: 'TopComb.BurnsideRing.endDet_compareHom_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.endDet_compareHom_ne_zero

#check @TopComb.BurnsideRing.exists_bound_kernelFun
/--
info: 'TopComb.BurnsideRing.exists_bound_kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_bound_kernelFun

#check @TopComb.BurnsideRing.IsIndex.eventually_nonempty_iso
/--
info: 'TopComb.BurnsideRing.IsIndex.eventually_nonempty_iso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex.eventually_nonempty_iso

#check @TopComb.SphereKernel.integral_norm_le_of_functional
/--
info: 'TopComb.SphereKernel.integral_norm_le_of_functional'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_norm_le_of_functional

#check @TopComb.SphereKernel.integral_norm_entry_le
/--
info: 'TopComb.SphereKernel.integral_norm_entry_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_norm_entry_le

#check @TopComb.SphereKernel.evalAt
/--
info: 'TopComb.SphereKernel.evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.evalAt

#check @TopComb.SphereKernel.coeffAt
/--
info: 'TopComb.SphereKernel.coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coeffAt

#check @TopComb.SphereKernel.evalAt_apply
/--
info: 'TopComb.SphereKernel.evalAt_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.evalAt_apply

#check @TopComb.SphereKernel.coeffAt_apply
/--
info: 'TopComb.SphereKernel.coeffAt_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coeffAt_apply

#check @TopComb.SphereKernel.continuous_evalAt
/--
info: 'TopComb.SphereKernel.continuous_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_evalAt

#check @TopComb.SphereKernel.continuous_coeffAt
/--
info: 'TopComb.SphereKernel.continuous_coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_coeffAt

#check @TopComb.SphereKernel.coeffPoly_eq_integral
/--
info: 'TopComb.SphereKernel.coeffPoly_eq_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.coeffPoly_eq_integral

#check @TopComb.SphereKernel.evalAt_comp_coeffAt
/--
info: 'TopComb.SphereKernel.evalAt_comp_coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.evalAt_comp_coeffAt

#check @TopComb.SphereKernel.continuous_coeffAt_comp_evalAt
/--
info: 'TopComb.SphereKernel.continuous_coeffAt_comp_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.continuous_coeffAt_comp_evalAt

#check @TopComb.SphereKernel.integral_coeffAt_comp_evalAt
/--
info: 'TopComb.SphereKernel.integral_coeffAt_comp_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_coeffAt_comp_evalAt

#check @TopComb.SphereKernel.integral_kernel_sub_apply
/--
info: 'TopComb.SphereKernel.integral_kernel_sub_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.integral_kernel_sub_apply

#check @TopComb.SphereKernel.fibreIntegral_linear
/--
info: 'TopComb.SphereKernel.fibreIntegral_linear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereKernel.fibreIntegral_linear

#check @TopComb.BurnsideRing.ofOp
/--
info: 'TopComb.BurnsideRing.ofOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp

#check @TopComb.BurnsideRing.coordHom
/--
info: 'TopComb.BurnsideRing.coordHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordHom

#check @TopComb.BurnsideRing.coordInv
/--
info: 'TopComb.BurnsideRing.coordInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordInv

#check @TopComb.BurnsideRing.ofOp_comp
/--
info: 'TopComb.BurnsideRing.ofOp_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp_comp

#check @TopComb.BurnsideRing.coordInv_comp_coordHom
/--
info: 'TopComb.BurnsideRing.coordInv_comp_coordHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordInv_comp_coordHom

#check @TopComb.BurnsideRing.homOp_coordHom_comp
/--
info: 'TopComb.BurnsideRing.homOp_coordHom_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_coordHom_comp

#check @TopComb.BurnsideRing.matrixContinuous_ofOp
/--
info: 'TopComb.BurnsideRing.matrixContinuous_ofOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.matrixContinuous_ofOp

#check @TopComb.BurnsideRing.exists_bound_linearForm
/--
info: 'TopComb.BurnsideRing.exists_bound_linearForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_bound_linearForm

#check @TopComb.BurnsideRing.integral_norm_linearForm_le
/--
info: 'TopComb.BurnsideRing.integral_norm_linearForm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.integral_norm_linearForm_le

#check @TopComb.BurnsideRing.trivialRep
/--
info: 'TopComb.BurnsideRing.trivialRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialRep

#check @TopComb.BurnsideRing.actionHom_trivialRep
/--
info: 'TopComb.BurnsideRing.actionHom_trivialRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_trivialRep

#check @TopComb.BurnsideRing.trivialRepHom
/--
info: 'TopComb.BurnsideRing.trivialRepHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialRepHom

#check @TopComb.BurnsideRing.hopfMatrix
/--
info: 'TopComb.BurnsideRing.hopfMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfMatrix

#check @TopComb.BurnsideRing.sum_sq_sphere
/--
info: 'TopComb.BurnsideRing.sum_sq_sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sum_sq_sphere

#check @TopComb.BurnsideRing.hopfMatrix_mul_self
/--
info: 'TopComb.BurnsideRing.hopfMatrix_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfMatrix_mul_self

#check @TopComb.BurnsideRing.continuous_hopfMatrix
/--
info: 'TopComb.BurnsideRing.continuous_hopfMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_hopfMatrix

#check @TopComb.BurnsideRing.unitVec
/--
info: 'TopComb.BurnsideRing.unitVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitVec

#check @TopComb.BurnsideRing.continuous_unitVec
/--
info: 'TopComb.BurnsideRing.continuous_unitVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_unitVec

#check @TopComb.BurnsideRing.hopfMatrix_toSphere
/--
info: 'TopComb.BurnsideRing.hopfMatrix_toSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfMatrix_toSphere

#check @TopComb.BurnsideRing.hopfOp
/--
info: 'TopComb.BurnsideRing.hopfOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfOp

#check @TopComb.BurnsideRing.hopfOp_comp_self
/--
info: 'TopComb.BurnsideRing.hopfOp_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfOp_comp_self

#check @TopComb.BurnsideRing.continuous_hopfOp
/--
info: 'TopComb.BurnsideRing.continuous_hopfOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_hopfOp

#check @TopComb.BurnsideRing.unitForm
/--
info: 'TopComb.BurnsideRing.unitForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitForm

#check @TopComb.BurnsideRing.unitForm_apply
/--
info: 'TopComb.BurnsideRing.unitForm_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitForm_apply

#check @TopComb.BurnsideRing.continuous_unitForm
/--
info: 'TopComb.BurnsideRing.continuous_unitForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_unitForm

#check @TopComb.BurnsideRing.conjVec
/--
info: 'TopComb.BurnsideRing.conjVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.conjVec

#check @TopComb.BurnsideRing.continuous_conjVec
/--
info: 'TopComb.BurnsideRing.continuous_conjVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_conjVec

#check @TopComb.BurnsideRing.unitForm_conjVec
/--
info: 'TopComb.BurnsideRing.unitForm_conjVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitForm_conjVec

#check @TopComb.BurnsideRing.conjLine
/--
info: 'TopComb.BurnsideRing.conjLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.conjLine

#check @TopComb.BurnsideRing.conjLine_apply
/--
info: 'TopComb.BurnsideRing.conjLine_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.conjLine_apply

#check @TopComb.BurnsideRing.continuous_conjLine
/--
info: 'TopComb.BurnsideRing.continuous_conjLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_conjLine

#check @TopComb.BurnsideRing.hopfOp_toSphere
/--
info: 'TopComb.BurnsideRing.hopfOp_toSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfOp_toSphere

#check @TopComb.BurnsideRing.unitForm_comp_conjLine
/--
info: 'TopComb.BurnsideRing.unitForm_comp_conjLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitForm_comp_conjLine

#check @TopComb.BurnsideRing.hopfOp_comp_hopfOp
/--
info: 'TopComb.BurnsideRing.hopfOp_comp_hopfOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfOp_comp_hopfOp

#check @TopComb.BurnsideRing.HopfPresentation.noConfusion
/--
info: 'TopComb.BurnsideRing.HopfPresentation.noConfusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.HopfPresentation.noConfusion

#check @TopComb.BurnsideRing.HopfPresentation.recOn
/--
info: 'TopComb.BurnsideRing.HopfPresentation.recOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.HopfPresentation.recOn

#check @TopComb.BurnsideRing.HopfPresentation.casesOn
/--
info: 'TopComb.BurnsideRing.HopfPresentation.casesOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.HopfPresentation.casesOn

#check @TopComb.BurnsideRing.HopfPresentation
/--
info: 'TopComb.BurnsideRing.HopfPresentation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.HopfPresentation

#check @TopComb.BurnsideRing.HopfPresentation.mk.noConfusion
/--
info: 'TopComb.BurnsideRing.HopfPresentation.mk.noConfusion'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.HopfPresentation.mk.noConfusion

#check @TopComb.BurnsideRing.instNonemptyHopfPresentation
/--
info: 'TopComb.BurnsideRing.instNonemptyHopfPresentation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.instNonemptyHopfPresentation

#check @TopComb.BurnsideRing.hopfPresentation
/--
info: 'TopComb.BurnsideRing.hopfPresentation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfPresentation

#check @TopComb.BurnsideRing.hopfBundle
/--
info: 'TopComb.BurnsideRing.hopfBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfBundle

#check @TopComb.BurnsideRing.hopfIncl
/--
info: 'TopComb.BurnsideRing.hopfIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfIncl

#check @TopComb.BurnsideRing.hopfProj
/--
info: 'TopComb.BurnsideRing.hopfProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfProj

#check @TopComb.BurnsideRing.hopfIncl_comp_hopfOp
/--
info: 'TopComb.BurnsideRing.hopfIncl_comp_hopfOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfIncl_comp_hopfOp

#check @TopComb.BurnsideRing.hopfOp_comp_hopfProj
/--
info: 'TopComb.BurnsideRing.hopfOp_comp_hopfProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfOp_comp_hopfProj

#check @TopComb.BurnsideRing.hopf_integrand
/--
info: 'TopComb.BurnsideRing.hopf_integrand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopf_integrand

#check @TopComb.BurnsideRing.hopf_integral
/--
info: 'TopComb.BurnsideRing.hopf_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopf_integral

#check @TopComb.BurnsideRing.hopf_kernel
/--
info: 'TopComb.BurnsideRing.hopf_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopf_kernel

#check @TopComb.BurnsideRing.hopf_diagonal
/--
info: 'TopComb.BurnsideRing.hopf_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopf_diagonal

#check @TopComb.BurnsideRing.sphereSnd
/--
info: 'TopComb.BurnsideRing.sphereSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereSnd

#check @TopComb.BurnsideRing.continuous_sphereSnd
/--
info: 'TopComb.BurnsideRing.continuous_sphereSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_sphereSnd

#check @TopComb.BurnsideRing.hopfPull
/--
info: 'TopComb.BurnsideRing.hopfPull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfPull

#check @TopComb.BurnsideRing.idemFun_trivial
/--
info: 'TopComb.BurnsideRing.idemFun_trivial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_trivial

#check @TopComb.BurnsideRing.idemFun_hopfPull
/--
info: 'TopComb.BurnsideRing.idemFun_hopfPull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemFun_hopfPull

#check @TopComb.BurnsideRing.actionHom_hopfPull
/--
info: 'TopComb.BurnsideRing.actionHom_hopfPull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_hopfPull

#check @TopComb.BurnsideRing.comp_trivialAction
/--
info: 'TopComb.BurnsideRing.comp_trivialAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.comp_trivialAction

#check @TopComb.BurnsideRing.unitDatum
/--
info: 'TopComb.BurnsideRing.unitDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.unitDatum

#check @TopComb.BurnsideRing.isIndex_unit
/--
info: 'TopComb.BurnsideRing.isIndex_unit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIndex_unit

#check @TopComb.BurnsideRing.hopfDatum
/--
info: 'TopComb.BurnsideRing.hopfDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.hopfDatum

#check @TopComb.BurnsideRing.kernelNull_pairing_pow
/--
info: 'TopComb.BurnsideRing.kernelNull_pairing_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.kernelNull_pairing_pow

#check @TopComb.BurnsideRing.isIndex_hopf
/--
info: 'TopComb.BurnsideRing.isIndex_hopf'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIndex_hopf

#check @TopComb.BurnsideRing.comp_squares
/-- info: 'TopComb.BurnsideRing.comp_squares' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.comp_squares

#check @TopComb.BurnsideRing.ofOp_compression
/--
info: 'TopComb.BurnsideRing.ofOp_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp_compression

#check @TopComb.BurnsideRing.norm_apply_le_of_opNorm
/--
info: 'TopComb.BurnsideRing.norm_apply_le_of_opNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.norm_apply_le_of_opNorm

#check @TopComb.BurnsideRing.coordAction
/--
info: 'TopComb.BurnsideRing.coordAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordAction

#check @TopComb.BurnsideRing.coordAction_mul
/--
info: 'TopComb.BurnsideRing.coordAction_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordAction_mul

#check @TopComb.BurnsideRing.coordAction_one
/--
info: 'TopComb.BurnsideRing.coordAction_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coordAction_one

#check @TopComb.BurnsideRing.polyAction
/--
info: 'TopComb.BurnsideRing.polyAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyAction

#check @TopComb.BurnsideRing.polyAction_apply
/--
info: 'TopComb.BurnsideRing.polyAction_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyAction_apply

#check @TopComb.BurnsideRing.polyAction_mul
/--
info: 'TopComb.BurnsideRing.polyAction_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyAction_mul

#check @TopComb.BurnsideRing.polyAction_one
/--
info: 'TopComb.BurnsideRing.polyAction_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyAction_one

#check @TopComb.BurnsideRing.polyRep
/--
info: 'TopComb.BurnsideRing.polyRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyRep

#check @TopComb.BurnsideRing.actionHom_polyRep
/--
info: 'TopComb.BurnsideRing.actionHom_polyRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_polyRep

#check @TopComb.BurnsideRing.functionAction
/--
info: 'TopComb.BurnsideRing.functionAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.functionAction

#check @TopComb.BurnsideRing.functionAction_mul
/--
info: 'TopComb.BurnsideRing.functionAction_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.functionAction_mul

#check @TopComb.BurnsideRing.functionAction_one
/--
info: 'TopComb.BurnsideRing.functionAction_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.functionAction_one

#check @TopComb.BurnsideRing.functionAction_comp_evalPoly
/--
info: 'TopComb.BurnsideRing.functionAction_comp_evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.functionAction_comp_evalPoly

#check @TopComb.BurnsideRing.polyAction_comp_coeffPoly
/--
info: 'TopComb.BurnsideRing.polyAction_comp_coeffPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyAction_comp_coeffPoly

#check @TopComb.BurnsideRing.evalAt_naturality
/--
info: 'TopComb.BurnsideRing.evalAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.evalAt_naturality

#check @TopComb.BurnsideRing.coeffAt_naturality
/--
info: 'TopComb.BurnsideRing.coeffAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coeffAt_naturality

#check @TopComb.BurnsideRing.ofOp_evalAt_naturality
/--
info: 'TopComb.BurnsideRing.ofOp_evalAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp_evalAt_naturality

#check @TopComb.BurnsideRing.ofOp_coeffAt_naturality
/--
info: 'TopComb.BurnsideRing.ofOp_coeffAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp_coeffAt_naturality

#check @TopComb.BurnsideRing.actionHom_comp_coordHom
/--
info: 'TopComb.BurnsideRing.actionHom_comp_coordHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.actionHom_comp_coordHom

#check @TopComb.BurnsideRing.ofOp_comp_coordInv
/--
info: 'TopComb.BurnsideRing.ofOp_comp_coordInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp_comp_coordInv

#check @TopComb.BurnsideRing.idemOp
/--
info: 'TopComb.BurnsideRing.idemOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemOp

#check @TopComb.BurnsideRing.idemOp_apply
/--
info: 'TopComb.BurnsideRing.idemOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemOp_apply

#check @TopComb.BurnsideRing.familyOp_idemOp_mul_self
/--
info: 'TopComb.BurnsideRing.familyOp_idemOp_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.familyOp_idemOp_mul_self

#check @TopComb.BurnsideRing.familyOp_idemOp_naturality
/--
info: 'TopComb.BurnsideRing.familyOp_idemOp_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.familyOp_idemOp_naturality

#check @TopComb.BurnsideRing.idemCommutator
/--
info: 'TopComb.BurnsideRing.idemCommutator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemCommutator

#check @TopComb.BurnsideRing.polyIdem
/--
info: 'TopComb.BurnsideRing.polyIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyIdem

#check @TopComb.BurnsideRing.polyInv
/--
info: 'TopComb.BurnsideRing.polyInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyInv

#check @TopComb.BurnsideRing.idemBound
/--
info: 'TopComb.BurnsideRing.idemBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.idemBound

#check @TopComb.BurnsideRing.one_le_idemBound
/--
info: 'TopComb.BurnsideRing.one_le_idemBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.one_le_idemBound

#check @TopComb.BurnsideRing.norm_familyOp_idemOp_le
/--
info: 'TopComb.BurnsideRing.norm_familyOp_idemOp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.norm_familyOp_idemOp_le

#check @TopComb.BurnsideRing.polyIdem_comp_self
/--
info: 'TopComb.BurnsideRing.polyIdem_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyIdem_comp_self

#check @TopComb.BurnsideRing.polyIdem_comp_polyInv
/--
info: 'TopComb.BurnsideRing.polyIdem_comp_polyInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyIdem_comp_polyInv

#check @TopComb.BurnsideRing.polyInv_comp_compression
/--
info: 'TopComb.BurnsideRing.polyInv_comp_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyInv_comp_compression

#check @TopComb.BurnsideRing.compression_defect_lt
/--
info: 'TopComb.BurnsideRing.compression_defect_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.compression_defect_lt

#check @TopComb.BurnsideRing.continuous_polyIdem
/--
info: 'TopComb.BurnsideRing.continuous_polyIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_polyIdem

#check @TopComb.BurnsideRing.continuous_polyInv
/--
info: 'TopComb.BurnsideRing.continuous_polyInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_polyInv

#check @TopComb.BurnsideRing.polyIdem_naturality
/--
info: 'TopComb.BurnsideRing.polyIdem_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyIdem_naturality

#check @TopComb.BurnsideRing.polyInv_naturality
/--
info: 'TopComb.BurnsideRing.polyInv_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.polyInv_naturality

#check @TopComb.BurnsideRing.coeffPoly_familyOp_evalPoly
/--
info: 'TopComb.BurnsideRing.coeffPoly_familyOp_evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.coeffPoly_familyOp_evalPoly

#check @TopComb.BurnsideRing.exists_image_polyIdem
/--
info: 'TopComb.BurnsideRing.exists_image_polyIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_image_polyIdem

#check @TopComb.BurnsideRing.ofOp_polyInv_naturality
/--
info: 'TopComb.BurnsideRing.ofOp_polyInv_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ofOp_polyInv_naturality

#check @TopComb.BurnsideRing.integral_evalAt_coeffAt
/--
info: 'TopComb.BurnsideRing.integral_evalAt_coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.integral_evalAt_coeffAt

#check @TopComb.BurnsideRing.homOp_kernel
/--
info: 'TopComb.BurnsideRing.homOp_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.homOp_kernel

#check @TopComb.BurnsideRing.exists_indexDatum_of_small
/--
info: 'TopComb.BurnsideRing.exists_indexDatum_of_small'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_indexDatum_of_small

#check @TopComb.BurnsideRing.norm_integral_defect_le
/--
info: 'TopComb.BurnsideRing.norm_integral_defect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.norm_integral_defect_le

#check @TopComb.BurnsideRing.zeroDatum
/--
info: 'TopComb.BurnsideRing.zeroDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.zeroDatum

#check @TopComb.BurnsideRing.exists_indexDatum
/--
info: 'TopComb.BurnsideRing.exists_indexDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_indexDatum

#check @TopComb.BurnsideRing.exists_isIndex
/--
info: 'TopComb.BurnsideRing.exists_isIndex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_isIndex

#check @TopComb.BurnsideRing.trivialRepSucc
/--
info: 'TopComb.BurnsideRing.trivialRepSucc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.trivialRepSucc

#check @TopComb.BurnsideRing.of_trivial_succ
/--
info: 'TopComb.BurnsideRing.of_trivial_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.of_trivial_succ

#check @TopComb.BurnsideRing.indexBundle
/--
info: 'TopComb.BurnsideRing.indexBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexBundle

#check @TopComb.BurnsideRing.isIndex_indexBundle
/--
info: 'TopComb.BurnsideRing.isIndex_indexBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isIndex_indexBundle

#check @TopComb.BurnsideRing.bundleGerm
/--
info: 'TopComb.BurnsideRing.bundleGerm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bundleGerm

#check @TopComb.BurnsideRing.IsIndex.bundleGerm_eq
/--
info: 'TopComb.BurnsideRing.IsIndex.bundleGerm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.IsIndex.bundleGerm_eq

#check @TopComb.BurnsideRing.indexInvariant
/--
info: 'TopComb.BurnsideRing.indexInvariant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexInvariant

#check @TopComb.BurnsideRing.indexK
/--
info: 'TopComb.BurnsideRing.indexK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK

#check @TopComb.BurnsideRing.indexK_of
/--
info: 'TopComb.BurnsideRing.indexK_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_of

#check @TopComb.BurnsideRing.indexK_mul
/--
info: 'TopComb.BurnsideRing.indexK_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_mul

#check @TopComb.BurnsideRing.indexK_pull
/--
info: 'TopComb.BurnsideRing.indexK_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_pull

#check @TopComb.BurnsideRing.bottK
/--
info: 'TopComb.BurnsideRing.bottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bottK

#check @TopComb.BurnsideRing.sphereK
/--
info: 'TopComb.BurnsideRing.sphereK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereK

#check @TopComb.BurnsideRing.bottClass
/--
info: 'TopComb.BurnsideRing.bottClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bottClass

#check @TopComb.BurnsideRing.bottClass_eq
/--
info: 'TopComb.BurnsideRing.bottClass_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bottClass_eq

#check @TopComb.BurnsideRing.indexK_one
/--
info: 'TopComb.BurnsideRing.indexK_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_one

#check @TopComb.BurnsideRing.indexK_bottClass
/--
info: 'TopComb.BurnsideRing.indexK_bottClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_bottClass

#check @TopComb.BurnsideRing.indexK_mul_bottClass
/--
info: 'TopComb.BurnsideRing.indexK_mul_bottClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_mul_bottClass

#check @TopComb.suspension_map_constHom
/--
info: 'TopComb.suspension_map_constHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspension_map_constHom

#check @TopComb.eq_zero_of_restrictions
/--
info: 'TopComb.eq_zero_of_restrictions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_restrictions

#check @TopComb.RetractWedge
/--
info: 'TopComb.RetractWedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractWedge

#check @TopComb.RetractWedge.casesOn
/--
info: 'TopComb.RetractWedge.casesOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractWedge.casesOn

#check @TopComb.RetractWedge.recOn
/--
info: 'TopComb.RetractWedge.recOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractWedge.recOn

#check @TopComb.RetractWedge.surjective_suspension
/--
info: 'TopComb.RetractWedge.surjective_suspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractWedge.surjective_suspension

#check @TopComb.reducedKMap_injective_of_retracts
/--
info: 'TopComb.reducedKMap_injective_of_retracts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_injective_of_retracts

#check @TopComb.exists_reducedKMap_eq_of_retracts
/--
info: 'TopComb.exists_reducedKMap_eq_of_retracts'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_reducedKMap_eq_of_retracts

#check @TopComb.sphereCoord
/--
info: 'TopComb.sphereCoord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCoord

#check @TopComb.spherePole
/--
info: 'TopComb.spherePole'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.spherePole

#check @TopComb.sphereCoord_eq_infty_iff
/--
info: 'TopComb.sphereCoord_eq_infty_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereCoord_eq_infty_iff

#check @TopComb.sphereQuot
/--
info: 'TopComb.sphereQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereQuot

#check @TopComb.continuous_sphereQuot
/--
info: 'TopComb.continuous_sphereQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sphereQuot

#check @TopComb.poleIncl
/--
info: 'TopComb.poleIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleIncl

#check @TopComb.continuous_poleIncl
/--
info: 'TopComb.continuous_poleIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_poleIncl

#check @TopComb.SphereQuotient.prod
/--
info: 'TopComb.SphereQuotient.prod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.prod

#check @TopComb.SphereQuotient.sphere
/--
info: 'TopComb.SphereQuotient.sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.sphere

#check @TopComb.SphereQuotient.wedgeSet
/--
info: 'TopComb.SphereQuotient.wedgeSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.wedgeSet

#check @TopComb.SphereQuotient.wedge
/--
info: 'TopComb.SphereQuotient.wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.wedge

#check @TopComb.SphereQuotient.sphereIn
/--
info: 'TopComb.SphereQuotient.sphereIn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.sphereIn

#check @TopComb.SphereQuotient.wedgeFst
/--
info: 'TopComb.SphereQuotient.wedgeFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.wedgeFst

#check @TopComb.SphereQuotient.spaceIn
/--
info: 'TopComb.SphereQuotient.spaceIn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.spaceIn

#check @TopComb.SphereQuotient.wedgeIncl
/--
info: 'TopComb.SphereQuotient.wedgeIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.wedgeIncl

#check @TopComb.SphereQuotient.quot
/--
info: 'TopComb.SphereQuotient.quot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.quot

#check @TopComb.SphereQuotient.prodSnd
/--
info: 'TopComb.SphereQuotient.prodSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.prodSnd

#check @TopComb.SphereQuotient.prodFst
/--
info: 'TopComb.SphereQuotient.prodFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.prodFst

#check @TopComb.SphereQuotient.isCompactT2_prod
/--
info: 'TopComb.SphereQuotient.isCompactT2_prod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.isCompactT2_prod

#check @TopComb.SphereQuotient.isClosed_wedgeSet
/--
info: 'TopComb.SphereQuotient.isClosed_wedgeSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.isClosed_wedgeSet

#check @TopComb.SphereQuotient.isCompactT2_wedge
/--
info: 'TopComb.SphereQuotient.isCompactT2_wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.isCompactT2_wedge

#check @TopComb.SphereQuotient.isCompactT2_sphere
/--
info: 'TopComb.SphereQuotient.isCompactT2_sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.isCompactT2_sphere

#check @TopComb.SphereQuotient.retractWedge
/--
info: 'TopComb.SphereQuotient.retractWedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereQuotient.retractWedge

#check @TopComb.pull_sphereQuot_injective
/--
info: 'TopComb.pull_sphereQuot_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_sphereQuot_injective

#check @TopComb.exists_pull_sphereQuot_eq
/--
info: 'TopComb.exists_pull_sphereQuot_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_pull_sphereQuot_eq

#check @TopComb.BurnsideRing.spherePoint
/--
info: 'TopComb.BurnsideRing.spherePoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.spherePoint

#check @TopComb.BurnsideRing.continuous_spherePoint
/--
info: 'TopComb.BurnsideRing.continuous_spherePoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.continuous_spherePoint

#check @TopComb.BurnsideRing.ambientFun_id
/--
info: 'TopComb.BurnsideRing.ambientFun_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.ambientFun_id

#check @TopComb.BurnsideRing.nonempty_iso_hopf_point
/--
info: 'TopComb.BurnsideRing.nonempty_iso_hopf_point'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.nonempty_iso_hopf_point

#check @TopComb.BurnsideRing.instPreconnectedSpaceSphere2
/--
info: 'TopComb.BurnsideRing.instPreconnectedSpaceSphere2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.instPreconnectedSpaceSphere2

#check @TopComb.BurnsideRing.pull_spherePoint_bottK
/--
info: 'TopComb.BurnsideRing.pull_spherePoint_bottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_spherePoint_bottK

#check @TopComb.BurnsideRing.pull_sphereMap_sphereK
/--
info: 'TopComb.BurnsideRing.pull_sphereMap_sphereK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_sphereMap_sphereK

#check @TopComb.BurnsideRing.pull_sphereMap_bottClass
/--
info: 'TopComb.BurnsideRing.pull_sphereMap_bottClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_sphereMap_bottClass

#check @TopComb.BurnsideRing.pull_poleIncl_bottClass
/--
info: 'TopComb.BurnsideRing.pull_poleIncl_bottClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_poleIncl_bottClass

#check @TopComb.BurnsideRing.pull_poleIncl_sphereFst
/--
info: 'TopComb.BurnsideRing.pull_poleIncl_sphereFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_poleIncl_sphereFst

#check @TopComb.BurnsideRing.pull_sphereMap_sphereFst
/--
info: 'TopComb.BurnsideRing.pull_sphereMap_sphereFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_sphereMap_sphereFst

#check @TopComb.BurnsideRing.bottProd
/--
info: 'TopComb.BurnsideRing.bottProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bottProd

#check @TopComb.BurnsideRing.bottProd_apply
/--
info: 'TopComb.BurnsideRing.bottProd_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bottProd_apply

#check @TopComb.BurnsideRing.pull_sphereMap_bottProd
/--
info: 'TopComb.BurnsideRing.pull_sphereMap_bottProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_sphereMap_bottProd

#check @TopComb.BurnsideRing.pull_poleIncl_bottProd
/--
info: 'TopComb.BurnsideRing.pull_poleIncl_bottProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_poleIncl_bottProd

#check @TopComb.BurnsideRing.indexK_bottProd
/--
info: 'TopComb.BurnsideRing.indexK_bottProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.indexK_bottProd

#check @TopComb.BurnsideRing.bottProd_injective
/--
info: 'TopComb.BurnsideRing.bottProd_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.bottProd_injective

#check @TopComb.exchangePath
/--
info: 'TopComb.exchangePath'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchangePath

#check @TopComb.planeComplexEquiv
/--
info: 'TopComb.planeComplexEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeComplexEquiv

#check @TopComb.planeExchange
/--
info: 'TopComb.planeExchange'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeExchange

#check @TopComb.planeExchange_zero
/--
info: 'TopComb.planeExchange_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeExchange_zero

#check @TopComb.planeExchange_one
/--
info: 'TopComb.planeExchange_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeExchange_one

#check @TopComb.continuous_planeExchange
/--
info: 'TopComb.continuous_planeExchange'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_planeExchange

#check @TopComb.exchangeTwo
/--
info: 'TopComb.exchangeTwo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchangeTwo

#check @TopComb.exchangeTwo_mk
/--
info: 'TopComb.exchangeTwo_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchangeTwo_mk

#check @TopComb.homotopic_exchangeTwo
/--
info: 'TopComb.homotopic_exchangeTwo'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_exchangeTwo

#check @TopComb.exchangeProd
/--
info: 'TopComb.exchangeProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchangeProd

#check @TopComb.continuous_exchangeProd
/--
info: 'TopComb.continuous_exchangeProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_exchangeProd

#check @TopComb.pull_exchangeProd_bottProd
/--
info: 'TopComb.pull_exchangeProd_bottProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_exchangeProd_bottProd

#check @TopComb.pull_baseMap_bottProd
/--
info: 'TopComb.pull_baseMap_bottProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_baseMap_bottProd

#check @TopComb.exists_bott
/--
info: 'TopComb.exists_bott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_bott

#check @TopComb.bottMap
/--
info: 'TopComb.bottMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottMap

#check @TopComb.pull_bottMap
/--
info: 'TopComb.pull_bottMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_bottMap

#check @TopComb.bottMap_injective
/--
info: 'TopComb.bottMap_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottMap_injective

#check @TopComb.exchange_bottProd_sphereQuot
/--
info: 'TopComb.exchange_bottProd_sphereQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchange_bottProd_sphereQuot

#check @TopComb.pull_baseMap_sphereQuot
/--
info: 'TopComb.pull_baseMap_sphereQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_baseMap_sphereQuot

#check @TopComb.bottMap_surjective
/--
info: 'TopComb.bottMap_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottMap_surjective

#check @TopComb.bottEquiv
/--
info: 'TopComb.bottEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottEquiv

#check @TopComb.pull_bottEquiv
/--
info: 'TopComb.pull_bottEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_bottEquiv

#check @TopComb.bottEquiv_eq_iff
/--
info: 'TopComb.bottEquiv_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottEquiv_eq_iff

#check @TopComb.bottEquiv_natural
/--
info: 'TopComb.bottEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bottEquiv_natural

#check @TopComb.planeSuspension
/--
info: 'TopComb.planeSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspension

#check @TopComb.planeSuspensionInv
/--
info: 'TopComb.planeSuspensionInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionInv

#check @TopComb.planeSuspension_mk
/--
info: 'TopComb.planeSuspension_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspension_mk

#check @TopComb.lineSuspension_mk
/--
info: 'TopComb.lineSuspension_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspension_mk

#check @TopComb.planeSuspension_naturality
/--
info: 'TopComb.planeSuspension_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspension_naturality

#check @TopComb.planeSuspensionK
/--
info: 'TopComb.planeSuspensionK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionK

#check @TopComb.planeSuspensionK_apply
/--
info: 'TopComb.planeSuspensionK_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionK_apply

#check @TopComb.reducedKMap_comp_apply
/--
info: 'TopComb.reducedKMap_comp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedKMap_comp_apply

#check @TopComb.planeSuspensionK_natural
/--
info: 'TopComb.planeSuspensionK_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionK_natural

#check @TopComb.linePlaneExchange
/--
info: 'TopComb.linePlaneExchange'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linePlaneExchange

#check @TopComb.linePlaneExchange_mk
/--
info: 'TopComb.linePlaneExchange_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linePlaneExchange_mk

#check @TopComb.lineSuspension_planeSuspension
/--
info: 'TopComb.lineSuspension_planeSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lineSuspension_planeSuspension

#check @TopComb.coneSlice
/--
info: 'TopComb.coneSlice'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSlice

#check @TopComb.coneSuspension
/--
info: 'TopComb.coneSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSuspension

#check @TopComb.coneSuspension_conePoint
/--
info: 'TopComb.coneSuspension_conePoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSuspension_conePoint

#check @TopComb.coneSuspension_comp_coneToLine
/--
info: 'TopComb.coneSuspension_comp_coneToLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSuspension_comp_coneToLine

#check @TopComb.coneSuspension_comp_coneToCofibre
/--
info: 'TopComb.coneSuspension_comp_coneToCofibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSuspension_comp_coneToCofibre

#check @TopComb.cofibreBoundary_bottEquiv
/--
info: 'TopComb.cofibreBoundary_bottEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cofibreBoundary_bottEquiv

#check @TopComb.degreeKBott
/--
info: 'TopComb.degreeKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKBott

#check @TopComb.planeSuspensionK_degreeKBott
/--
info: 'TopComb.planeSuspensionK_degreeKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.planeSuspensionK_degreeKBott

#check @TopComb.pull_degreeKBott
/--
info: 'TopComb.pull_degreeKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pull_degreeKBott

#check @TopComb.degreeKBott_natural
/--
info: 'TopComb.degreeKBott_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKBott_natural

#check @TopComb.degreeKBoundary_degreeKBott
/--
info: 'TopComb.degreeKBoundary_degreeKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKBoundary_degreeKBott

#check @TopComb.integralK
/--
info: 'TopComb.integralK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralK

#check @TopComb.integralKMap
/--
info: 'TopComb.integralKMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap

#check @TopComb.integralKMap_id
/--
info: 'TopComb.integralKMap_id'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_id

#check @TopComb.integralKMap_comp
/--
info: 'TopComb.integralKMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_comp

#check @TopComb.integralKMap_homotopic
/--
info: 'TopComb.integralKMap_homotopic'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKMap_homotopic

#check @TopComb.integralKCongr
/--
info: 'TopComb.integralKCongr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCongr

#check @TopComb.integralKCongr_rfl
/--
info: 'TopComb.integralKCongr_rfl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCongr_rfl

#check @TopComb.integralKBott
/--
info: 'TopComb.integralKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott

#check @TopComb.subBott
/--
info: 'TopComb.subBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subBott

#check @TopComb.integralSubBott
/--
info: 'TopComb.integralSubBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralSubBott

#check @TopComb.integralKBoundary
/--
info: 'TopComb.integralKBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary

#check @TopComb.integralKBott_natCast
/--
info: 'TopComb.integralKBott_natCast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_natCast

#check @TopComb.integralKBoundary_natCast
/--
info: 'TopComb.integralKBoundary_natCast'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_natCast

#check @TopComb.integralKBoundary_neg_one
/--
info: 'TopComb.integralKBoundary_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_neg_one

#check @TopComb.integralKBoundary_negSucc_succ
/--
info: 'TopComb.integralKBoundary_negSucc_succ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_negSucc_succ

#check @TopComb.subBott_natural_fromSub
/--
info: 'TopComb.subBott_natural_fromSub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subBott_natural_fromSub

#check @TopComb.degreeKBoundary_subBott
/--
info: 'TopComb.degreeKBoundary_subBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeKBoundary_subBott

#check @TopComb.exact_integralK_space
/--
info: 'TopComb.exact_integralK_space'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_integralK_space

#check @TopComb.exact_integralK_sub
/--
info: 'TopComb.exact_integralK_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_integralK_sub

#check @TopComb.exact_integralK_pair
/--
info: 'TopComb.exact_integralK_pair'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_integralK_pair

#check @TopComb.integralKBoundary_integralKBott
/--
info: 'TopComb.integralKBoundary_integralKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_integralKBott

#check @TopComb.integralKBott_natural
/--
info: 'TopComb.integralKBott_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBott_natural

#check @TopComb.integralKBoundary_natural
/--
info: 'TopComb.integralKBoundary_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKBoundary_natural

#check @TopComb.evenBoundary
/--
info: 'TopComb.evenBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.evenBoundary

#check @TopComb.exact_hexagon
/--
info: 'TopComb.exact_hexagon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_hexagon

#check @TopComb.integralKCartanEquiv
/--
info: 'TopComb.integralKCartanEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCartanEquiv

#check @TopComb.integralKCartanEquiv_bott
/--
info: 'TopComb.integralKCartanEquiv_bott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCartanEquiv_bott

#check @TopComb.integralKCartanEquiv_boundary
/--
info: 'TopComb.integralKCartanEquiv_boundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCartanEquiv_boundary

#check @TopComb.integralKCartanEquiv_natural
/--
info: 'TopComb.integralKCartanEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralKCartanEquiv_natural

#check @TopComb.BurnsideRing.withBasepoint
/--
info: 'TopComb.BurnsideRing.withBasepoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.withBasepoint

#check @TopComb.BurnsideRing.basepointIncl
/--
info: 'TopComb.BurnsideRing.basepointIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.basepointIncl

#check @TopComb.BurnsideRing.isCompactT2_withBasepoint
/--
info: 'TopComb.BurnsideRing.isCompactT2_withBasepoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isCompactT2_withBasepoint

#check @TopComb.BurnsideRing.isClopenDecomposition_withBasepoint
/--
info: 'TopComb.BurnsideRing.isClopenDecomposition_withBasepoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isClopenDecomposition_withBasepoint

#check @TopComb.BurnsideRing.range_sphereMap
/--
info: 'TopComb.BurnsideRing.range_sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.range_sphereMap

#check @TopComb.BurnsideRing.pull_poleIncl_sphereMap
/--
info: 'TopComb.BurnsideRing.pull_poleIncl_sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.pull_poleIncl_sphereMap

#check @TopComb.BurnsideRing.isClopenDecomposition_sphereMap
/--
info: 'TopComb.BurnsideRing.isClopenDecomposition_sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.isClopenDecomposition_sphereMap

#check @TopComb.BurnsideRing.exists_bottProd_eq
/--
info: 'TopComb.BurnsideRing.exists_bottProd_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_bottProd_eq

#check @TopComb.BurnsideRing.sphereSplit
/--
info: 'TopComb.BurnsideRing.sphereSplit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereSplit

#check @TopComb.BurnsideRing.sphereSplit_apply
/--
info: 'TopComb.BurnsideRing.sphereSplit_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereSplit_apply

#check @TopComb.BurnsideRing.sphereSplit_bijective
/--
info: 'TopComb.BurnsideRing.sphereSplit_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereSplit_bijective

#check @TopComb.BurnsideRing.sphereSplitEquiv
/--
info: 'TopComb.BurnsideRing.sphereSplitEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereSplitEquiv

#check @TopComb.BurnsideRing.exists_complexK_punit_eq
/--
info: 'TopComb.BurnsideRing.exists_complexK_punit_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_complexK_punit_eq

#check @TopComb.BurnsideRing.exists_eq_add_mul_bottK
/--
info: 'TopComb.BurnsideRing.exists_eq_add_mul_bottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_eq_add_mul_bottK

#check @TopComb.BurnsideRing.sphereExternal
/--
info: 'TopComb.BurnsideRing.sphereExternal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereExternal

#check @TopComb.BurnsideRing.sphereExternal_tmul
/--
info: 'TopComb.BurnsideRing.sphereExternal_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereExternal_tmul

#check @TopComb.BurnsideRing.exists_tmul_eq
/--
info: 'TopComb.BurnsideRing.exists_tmul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_tmul_eq

#check @TopComb.BurnsideRing.sphereExternal_normalForm
/--
info: 'TopComb.BurnsideRing.sphereExternal_normalForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereExternal_normalForm

#check @TopComb.BurnsideRing.sphereExternal_bijective
/--
info: 'TopComb.BurnsideRing.sphereExternal_bijective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereExternal_bijective

#check @TopComb.BurnsideRing.sphereProductEquiv
/--
info: 'TopComb.BurnsideRing.sphereProductEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereProductEquiv

#check @TopComb.BurnsideRing.sphereProductEquiv_tmul
/--
info: 'TopComb.BurnsideRing.sphereProductEquiv_tmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereProductEquiv_tmul

#check @TopComb.BurnsideRing.sphereProductEquiv_smul
/--
info: 'TopComb.BurnsideRing.sphereProductEquiv_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereProductEquiv_smul

#check @TopComb.BurnsideRing.sphereProductEquiv_natural
/--
info: 'TopComb.BurnsideRing.sphereProductEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.sphereProductEquiv_natural
