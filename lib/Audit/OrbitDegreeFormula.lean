module

import TopComb.Index.OrbitDegree.CoefficientTransport
import TopComb.Index.OrbitDegree.Concordance
import TopComb.Index.OrbitDegree.FixedDimension
import TopComb.Index.OrbitDegree.LocalChange
import TopComb.Index.OrbitDegree.LocallyLinear
import TopComb.Index.OrbitDegree.NormalModelExists
import TopComb.Index.OrbitDegree.OrbitInduction
import TopComb.Index.OrbitDegree.PGroup
import TopComb.Index.OrbitDegree.TypeSum

/-! Differences of the degrees of equivariant maps on fixed sets for finite groups: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.OrbitDegree.exists_degree_sub_eq_sum_orbits
/--
info: 'TopComb.OrbitDegree.exists_degree_sub_eq_sum_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_degree_sub_eq_sum_orbits

#check @TopComb.OrbitDegree.exists_change_over_ball
/--
info: 'TopComb.OrbitDegree.exists_change_over_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_change_over_ball

#check @TopComb.OrbitDegree.LinearTube.isOpenEmbedding_fix
/--
info: 'TopComb.OrbitDegree.LinearTube.isOpenEmbedding_fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.LinearTube.isOpenEmbedding_fix

#check @TopComb.OrbitDegree.exists_normalModel_of_isConnected
/--
info: 'TopComb.OrbitDegree.exists_normalModel_of_isConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_normalModel_of_isConnected

#check @TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_mul
/--
info: 'TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_mul

#check @TopComb.OrbitDegree.exists_equivariant_sphere_map
/--
info: 'TopComb.OrbitDegree.exists_equivariant_sphere_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_equivariant_sphere_map

#check @TopComb.OrbitDegree.exists_normalModel
/--
info: 'TopComb.OrbitDegree.exists_normalModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_normalModel

#check @TopComb.OrbitDegree.exists_normalModel_of_dimLE
/--
info: 'TopComb.OrbitDegree.exists_normalModel_of_dimLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_normalModel_of_dimLE

#check @TopComb.OrbitDegree.NormalModel.hasOrbitCoeff
/--
info: 'TopComb.OrbitDegree.NormalModel.hasOrbitCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.NormalModel.hasOrbitCoeff

#check @TopComb.OrbitDegree.exists_degree_sub_eq_sum_types
/--
info: 'TopComb.OrbitDegree.exists_degree_sub_eq_sum_types' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.exists_degree_sub_eq_sum_types

#check @TopComb.OrbitDegree.FixedRow.exists_sign_translate
/--
info: 'TopComb.OrbitDegree.FixedRow.exists_sign_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.exists_sign_translate

#check @TopComb.OrbitDegree.FixedRow.coeff_translate
/--
info: 'TopComb.OrbitDegree.FixedRow.coeff_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coeff_translate

#check @TopComb.OrbitDegree.FixedRow.normalizerConcordant_of_degree_eq
/--
info: 'TopComb.OrbitDegree.FixedRow.normalizerConcordant_of_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.normalizerConcordant_of_degree_eq

#check @TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_card_mul
/--
info: 'TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_card_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_card_mul

#check @TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_zero
/--
info: 'TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.orbitCoeff_eq_zero

#check @TopComb.orthogonalIsometryHom
/--
info: 'TopComb.orthogonalIsometryHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalIsometryHom

#check @TopComb.IsLocallySmooth.isLocallyLinear
/--
info: 'TopComb.IsLocallySmooth.isLocallyLinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.isLocallyLinear

#check @TopComb.OrbitDegree.isLocallyLinear_of_contMDiff
/--
info: 'TopComb.OrbitDegree.isLocallyLinear_of_contMDiff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.isLocallyLinear_of_contMDiff

#check @TopComb.OrbitDegree.IsLocallyLinear.metrizableSpace
/--
info: 'TopComb.OrbitDegree.IsLocallyLinear.metrizableSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.IsLocallyLinear.metrizableSpace

#check @TopComb.OrbitDegree.coveringDim_fixed_eq
/--
info: 'TopComb.OrbitDegree.coveringDim_fixed_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coveringDim_fixed_eq

#check @TopComb.OrbitDegree.coveringDim_fixedSphere
/--
info: 'TopComb.OrbitDegree.coveringDim_fixedSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coveringDim_fixedSphere

#check @TopComb.OrbitDegree.dimLE_of_coveringDim_le
/--
info: 'TopComb.OrbitDegree.dimLE_of_coveringDim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.dimLE_of_coveringDim_le

#check @TopComb.OrbitDegree.coveringDim_eq_of_dimEq
/--
info: 'TopComb.OrbitDegree.coveringDim_eq_of_dimEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.coveringDim_eq_of_dimEq

#check @TopComb.OrbitDegree.finrank_fix_eq_of_coveringDim_eq
/--
info: 'TopComb.OrbitDegree.finrank_fix_eq_of_coveringDim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.finrank_fix_eq_of_coveringDim_eq

#check @TopComb.OrbitDegree.FixedRow.coeff_modEq
/--
info: 'TopComb.OrbitDegree.FixedRow.coeff_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coeff_modEq

#check @TopComb.OrbitDegree.FixedRow.dvd_orbitCoeff
/--
info: 'TopComb.OrbitDegree.FixedRow.dvd_orbitCoeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.dvd_orbitCoeff

#check @TopComb.OrbitDegree.FixedRow.coeff_self
/--
info: 'TopComb.OrbitDegree.FixedRow.coeff_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.FixedRow.coeff_self

#check @TopComb.OrbitDegree.degree_modEq_of_not_dimEq
/--
info: 'TopComb.OrbitDegree.degree_modEq_of_not_dimEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.degree_modEq_of_not_dimEq

#check @TopComb.OrbitDegree.degree_sub_modEq_mul
/--
info: 'TopComb.OrbitDegree.degree_sub_modEq_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitDegree.degree_sub_modEq_mul
