import TopComb.MassAssignments.SphereContinuity
import TopComb.MassAssignments.SphereScheme

/-!
# Audit: integrals over the spheres of a vector bundle and the scheme for equipartitions

P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
no. 1, 41–104, arXiv:2303.01085.
-/

open TopComb.MassAssignments

#check TopComb.MassAssignments.continuousAt_integral_of_ae_continuousAt
/-- info: 'TopComb.MassAssignments.continuousAt_integral_of_ae_continuousAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.continuousAt_integral_of_ae_continuousAt

#check TopComb.MassAssignments.integral_sphere_eq_smul_integral_stdGaussian
/-- info: 'TopComb.MassAssignments.integral_sphere_eq_smul_integral_stdGaussian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.integral_sphere_eq_smul_integral_stdGaussian

#check TopComb.MassAssignments.integral_sphere_comp_isometry
/-- info: 'TopComb.MassAssignments.integral_sphere_comp_isometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.integral_sphere_comp_isometry

#check TopComb.MassAssignments.toSphere_setOf_inner_eq_zero
/-- info: 'TopComb.MassAssignments.toSphere_setOf_inner_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.toSphere_setOf_inner_eq_zero

#check TopComb.MassAssignments.two_pow_mul_setIntegral_orthant
/-- info: 'TopComb.MassAssignments.two_pow_mul_setIntegral_orthant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.two_pow_mul_setIntegral_orthant

#check TopComb.MassAssignments.setIntegral_orthant_eq
/-- info: 'TopComb.MassAssignments.setIntegral_orthant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.setIntegral_orthant_eq

#check TopComb.MassAssignments.regionIntegral_eq
/-- info: 'TopComb.MassAssignments.regionIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.regionIntegral_eq

#check TopComb.MassAssignments.continuous_regionIntegral
/-- info: 'TopComb.MassAssignments.continuous_regionIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.continuous_regionIntegral

#check TopComb.MassAssignments.continuous_orthantIntegral
/-- info: 'TopComb.MassAssignments.continuous_orthantIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.continuous_orthantIntegral

#check TopComb.MassAssignments.sum_pull_w₁_eq_zero
/-- info: 'TopComb.MassAssignments.sum_pull_w₁_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.sum_pull_w₁_eq_zero

#check TopComb.MassAssignments.exists_forall_eq_zero
/-- info: 'TopComb.MassAssignments.exists_forall_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_forall_eq_zero

#check TopComb.MassAssignments.exists_setIntegral_orthant_eq
/-- info: 'TopComb.MassAssignments.exists_setIntegral_orthant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_setIntegral_orthant_eq

#check TopComb.MassAssignments.exists_regionIntegral_eq
/-- info: 'TopComb.MassAssignments.exists_regionIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_regionIntegral_eq

#check TopComb.MassAssignments.exists_orthantIntegral_eq
/-- info: 'TopComb.MassAssignments.exists_orthantIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthantIntegral_eq

#check TopComb.MassAssignments.exists_orthantIntegral_eq_orthantIntegral
/-- info: 'TopComb.MassAssignments.exists_orthantIntegral_eq_orthantIntegral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_orthantIntegral_eq_orthantIntegral
