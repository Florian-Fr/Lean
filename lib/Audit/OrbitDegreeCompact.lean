module

import TopComb.Index.OrbitDegreeCompact.CoefficientTransfer
import TopComb.Index.OrbitDegreeCompact.FiniteWeylGroup
import TopComb.Index.OrbitDegreeCompact.GenericIsotropy
import TopComb.Index.OrbitDegreeCompact.HomotopyExtension
import TopComb.Index.OrbitDegreeCompact.MaximalTorusDegree
import TopComb.Index.OrbitDegreeCompact.ModelRestriction
import TopComb.Index.OrbitDegreeCompact.NormalModelCompact
import TopComb.Index.OrbitDegreeCompact.RowTransfer
import TopComb.Index.OrbitDegreeCompact.TorusDegree
import TopComb.Index.OrbitDegreeCompact.TorusElements
import TopComb.Index.OrbitDegreeCompact.WeylAction
import TopComb.Index.OrbitDegreeCompact.WeylCoefficient

/-! Differences of the degrees of equivariant maps on fixed sets for compact Lie groups: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.OrbitDegreeCompact.rowTransfer_coeff
/--
info: 'TopComb.OrbitDegreeCompact.rowTransfer_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.rowTransfer_coeff

#check @TopComb.OrbitDegreeCompact.hasOrbitCoeff_zero
/--
info: 'TopComb.OrbitDegreeCompact.hasOrbitCoeff_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.hasOrbitCoeff_zero

#check @TopComb.OrbitDegreeCompact.hasOrbitCoeff_model
/--
info: 'TopComb.OrbitDegreeCompact.hasOrbitCoeff_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.hasOrbitCoeff_model

#check @TopComb.OrbitDegreeCompact.orbitCoeff_bot
/--
info: 'TopComb.OrbitDegreeCompact.orbitCoeff_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.orbitCoeff_bot

#check @TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_finite_weyl
/--
info: 'TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_finite_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_finite_weyl

#check @TopComb.OrbitDegreeCompact.finite_fixedCosets
/--
info: 'TopComb.OrbitDegreeCompact.finite_fixedCosets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.finite_fixedCosets

#check @TopComb.OrbitDegreeCompact.metrizableSpace_of_isLocallySmooth
/--
info: 'TopComb.OrbitDegreeCompact.metrizableSpace_of_isLocallySmooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.metrizableSpace_of_isLocallySmooth

#check @TopComb.OrbitDegreeCompact.exists_isotropy_eventually_eq
/--
info: 'TopComb.OrbitDegreeCompact.exists_isotropy_eventually_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_isotropy_eventually_eq

#check @TopComb.OrbitDegreeCompact.exists_generic_fix
/--
info: 'TopComb.OrbitDegreeCompact.exists_generic_fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_generic_fix

#check @TopComb.OrbitDegreeCompact.dimLE_weyl
/--
info: 'TopComb.OrbitDegreeCompact.dimLE_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.dimLE_weyl

#check @TopComb.OrbitDegreeCompact.related_of_homotopy
/--
info: 'TopComb.OrbitDegreeCompact.related_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.related_of_homotopy

#check @TopComb.OrbitDegreeCompact.exists_normalizer_stabilizer_eq
/--
info: 'TopComb.OrbitDegreeCompact.exists_normalizer_stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_normalizer_stabilizer_eq

#check @TopComb.OrbitDegreeCompact.finite_isotropy_fixed
/--
info: 'TopComb.OrbitDegreeCompact.finite_isotropy_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.finite_isotropy_fixed

#check @TopComb.OrbitDegreeCompact.degree_eq_of_isTorus
/--
info: 'TopComb.OrbitDegreeCompact.degree_eq_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.degree_eq_of_isTorus

#check @TopComb.OrbitDegreeCompact.degree_sub_eq_mul_of_isTorus
/--
info: 'TopComb.OrbitDegreeCompact.degree_sub_eq_mul_of_isTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.degree_sub_eq_mul_of_isTorus

#check @TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_isMaximalTorus
/--
info: 'TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_isMaximalTorus' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_degree_sub_eq_sum_of_isMaximalTorus

#check @TopComb.OrbitDegreeCompact.isoSub
/--
info: 'TopComb.OrbitDegreeCompact.isoSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.isoSub

#check @TopComb.OrbitDegreeCompact.ChartRestriction
/--
info: 'TopComb.OrbitDegreeCompact.ChartRestriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.ChartRestriction

#check @TopComb.OrbitDegreeCompact.ChartRestriction.model
/--
info: 'TopComb.OrbitDegreeCompact.ChartRestriction.model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.ChartRestriction.model

#check @TopComb.OrbitDegreeCompact.ChartRestriction.l_model_c
/--
info: 'TopComb.OrbitDegreeCompact.ChartRestriction.l_model_c' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.ChartRestriction.l_model_c

#check @TopComb.OrbitDegreeCompact.ChartRestriction.l_model_A
/--
info: 'TopComb.OrbitDegreeCompact.ChartRestriction.l_model_A' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.ChartRestriction.l_model_A

#check @TopComb.OrbitDegreeCompact.map_orthogonalProjection
/--
info: 'TopComb.OrbitDegreeCompact.map_orthogonalProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.map_orthogonalProjection

#check @TopComb.OrbitDegreeCompact.ChartRestriction.coeff_model
/--
info: 'TopComb.OrbitDegreeCompact.ChartRestriction.coeff_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.ChartRestriction.coeff_model

#check @TopComb.OrbitDegreeCompact.toRepresentation
/--
info: 'TopComb.OrbitDegreeCompact.toRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.toRepresentation

#check @TopComb.OrbitDegreeCompact.exists_sphere_map_of_isotropy
/--
info: 'TopComb.OrbitDegreeCompact.exists_sphere_map_of_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_sphere_map_of_isotropy

#check @TopComb.OrbitDegreeCompact.continuous_rep
/--
info: 'TopComb.OrbitDegreeCompact.continuous_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.continuous_rep

#check @TopComb.OrbitDegreeCompact.exists_normalModel_of_isClosed
/--
info: 'TopComb.OrbitDegreeCompact.exists_normalModel_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_normalModel_of_isClosed

#check @TopComb.OrbitDegreeCompact.exists_normalModel_of_dim
/--
info: 'TopComb.OrbitDegreeCompact.exists_normalModel_of_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_normalModel_of_dim

#check @TopComb.OrbitDegreeCompact.degree_comap_homeomorph
/--
info: 'TopComb.OrbitDegreeCompact.degree_comap_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.degree_comap_homeomorph

#check @TopComb.OrbitDegreeCompact.degree_conj_homeomorph
/--
info: 'TopComb.OrbitDegreeCompact.degree_conj_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.degree_conj_homeomorph

#check @TopComb.OrbitDegreeCompact.sphereHomeomorph
/--
info: 'TopComb.OrbitDegreeCompact.sphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.sphereHomeomorph

#check @TopComb.OrbitDegreeCompact.rowTransfer
/--
info: 'TopComb.OrbitDegreeCompact.rowTransfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.rowTransfer

#check @TopComb.OrbitDegreeCompact.transferMap
/--
info: 'TopComb.OrbitDegreeCompact.transferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.transferMap

#check @TopComb.OrbitDegreeCompact.rowTransfer_degree
/--
info: 'TopComb.OrbitDegreeCompact.rowTransfer_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.rowTransfer_degree

#check @TopComb.OrbitDegreeCompact.rowTransfer_deg
/--
info: 'TopComb.OrbitDegreeCompact.rowTransfer_deg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.rowTransfer_deg

#check @TopComb.OrbitDegreeCompact.rowTransfer_normalizerConcordant
/--
info: 'TopComb.OrbitDegreeCompact.rowTransfer_normalizerConcordant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.rowTransfer_normalizerConcordant

#check @TopComb.OrbitDegreeCompact.sameFix
/--
info: 'TopComb.OrbitDegreeCompact.sameFix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.sameFix

#check @TopComb.OrbitDegreeCompact.sameVec
/--
info: 'TopComb.OrbitDegreeCompact.sameVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.sameVec

#check @TopComb.OrbitDegreeCompact.mem_fixed_bot
/--
info: 'TopComb.OrbitDegreeCompact.mem_fixed_bot' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_fixed_bot

#check @TopComb.OrbitDegreeCompact.mem_fixedVec_bot
/--
info: 'TopComb.OrbitDegreeCompact.mem_fixedVec_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_fixedVec_bot

#check @TopComb.OrbitDegreeCompact.mem_fixed_top
/--
info: 'TopComb.OrbitDegreeCompact.mem_fixed_top' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_fixed_top

#check @TopComb.OrbitDegreeCompact.mem_fixedVec_top
/--
info: 'TopComb.OrbitDegreeCompact.mem_fixedVec_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_fixedVec_top

#check @TopComb.OrbitDegreeCompact.botRow
/--
info: 'TopComb.OrbitDegreeCompact.botRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.botRow

#check @TopComb.OrbitDegreeCompact.topRow
/--
info: 'TopComb.OrbitDegreeCompact.topRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.topRow

#check @TopComb.OrbitDegreeCompact.isEquiv_subgroup
/--
info: 'TopComb.OrbitDegreeCompact.isEquiv_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.isEquiv_subgroup

#check @TopComb.OrbitDegreeCompact.related_subgroup
/--
info: 'TopComb.OrbitDegreeCompact.related_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.related_subgroup

#check @TopComb.OrbitDegreeCompact.exists_model_subgroup
/--
info: 'TopComb.OrbitDegreeCompact.exists_model_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_model_subgroup

#check @TopComb.OrbitDegree.FixedRow.finrank_fix_add_one
/--
info: 'TopComb.OrbitDegree.FixedRow.finrank_fix_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.finrank_fix_add_one

#check @TopComb.OrbitDegree.FixedRow.dimLE
/--
info: 'TopComb.OrbitDegree.FixedRow.dimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.dimLE

#check @TopComb.OrbitDegreeCompact.degree_eq_of_dim_fixed_lt
/--
info: 'TopComb.OrbitDegreeCompact.degree_eq_of_dim_fixed_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.degree_eq_of_dim_fixed_lt

#check @TopComb.OrbitDegreeCompact.degree_sub_eq_mul_degree_fixed
/--
info: 'TopComb.OrbitDegreeCompact.degree_sub_eq_mul_degree_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.degree_sub_eq_mul_degree_fixed

#check @TopComb.OrbitDegreeCompact.dense_torus_pow_prime_eq_one
/--
info: 'TopComb.OrbitDegreeCompact.dense_torus_pow_prime_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.dense_torus_pow_prime_eq_one

#check @TopComb.OrbitDegreeCompact.exists_pow_prime_eq_one_notMem
/--
info: 'TopComb.OrbitDegreeCompact.exists_pow_prime_eq_one_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_pow_prime_eq_one_notMem

#check @TopComb.OrbitDegreeCompact.exists_element_of_prime_order
/--
info: 'TopComb.OrbitDegreeCompact.exists_element_of_prime_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_element_of_prime_order

#check @TopComb.OrbitDegreeCompact.linearTubeOfEmbedding
/--
info: 'TopComb.OrbitDegreeCompact.linearTubeOfEmbedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.linearTubeOfEmbedding

#check @TopComb.OrbitDegreeCompact.isLocallyLinear_of_surjective
/--
info: 'TopComb.OrbitDegreeCompact.isLocallyLinear_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.isLocallyLinear_of_surjective

#check @TopComb.OrbitDegreeCompact.isLocallyLinear_weyl
/--
info: 'TopComb.OrbitDegreeCompact.isLocallyLinear_weyl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.isLocallyLinear_weyl

#check @TopComb.OrbitDegreeCompact.weylIsometry
/--
info: 'TopComb.OrbitDegreeCompact.weylIsometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylIsometry

#check @TopComb.OrbitDegreeCompact.isEquiv_fixedMap
/--
info: 'TopComb.OrbitDegreeCompact.isEquiv_fixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.isEquiv_fixedMap

#check @TopComb.OrbitDegreeCompact.weylFix
/--
info: 'TopComb.OrbitDegreeCompact.weylFix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylFix

#check @TopComb.OrbitDegreeCompact.weylVec
/--
info: 'TopComb.OrbitDegreeCompact.weylVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylVec

#check @TopComb.OrbitDegreeCompact.weylRow
/--
info: 'TopComb.OrbitDegreeCompact.weylRow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylRow

#check @TopComb.OrbitDegreeCompact.weylRow_deg
/--
info: 'TopComb.OrbitDegreeCompact.weylRow_deg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylRow_deg

#check @TopComb.OrbitDegreeCompact.mem_weylPreimage_bot
/--
info: 'TopComb.OrbitDegreeCompact.mem_weylPreimage_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_weylPreimage_bot

#check @TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant
/--
info: 'TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.weylRow_normalizerConcordant

#check @TopComb.OrbitDegreeCompact.mem_fix_iff_smul
/--
info: 'TopComb.OrbitDegreeCompact.mem_fix_iff_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.mem_fix_iff_smul

#check @TopComb.OrbitDegreeCompact.exists_translate
/--
info: 'TopComb.OrbitDegreeCompact.exists_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_translate

#check @TopComb.OrbitDegreeCompact.exists_linearTube_of_mem
/--
info: 'TopComb.OrbitDegreeCompact.exists_linearTube_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_linearTube_of_mem

#check @TopComb.OrbitDegreeCompact.exists_weyl_model
/--
info: 'TopComb.OrbitDegreeCompact.exists_weyl_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegreeCompact.exists_weyl_model
