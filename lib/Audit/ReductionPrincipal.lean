module

import TopComb.TransformationGroups.MaximalRankOrbits
import TopComb.TransformationGroups.ReductionPrincipal
import TopComb.TransformationGroups.FixedPrincipalOrbits

/-! # Axiom audit of the library: reduction to finite principal isotropy groups

Prints the results of the modules `TopComb.TransformationGroups.MaximalRankOrbits`,
`TopComb.TransformationGroups.ReductionPrincipal` and
`TopComb.TransformationGroups.FixedPrincipalOrbits` (Theorem IV.5.2 of Bredon's *Introduction to
Compact Transformation Groups*, and the effectiveness of an effective action on its principal
orbits, used for Corollary IV.5.4: maximal tori of closed subgroups, the union `X₀^T` of the
components of the torus fixed set meeting the principal orbit type, the homeomorphism
`X₀^T/N(T) ≅ X/G`, the principal isotropy group `N(T) ∩ H` and the correspondence of principal
orbits) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ReductionPrincipal.lean`. -/

#check TopComb.IsMaximalTorusOf
/-- info: 'TopComb.IsMaximalTorusOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf

#check TopComb.IsMaximalTorusOf.le
/-- info: 'TopComb.IsMaximalTorusOf.le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.le

#check TopComb.IsMaximalTorusOf.isTorus
/-- info: 'TopComb.IsMaximalTorusOf.isTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.isTorus

#check TopComb.IsMaximalTorusOf.eq_of_le
/-- info: 'TopComb.IsMaximalTorusOf.eq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.eq_of_le

#check TopComb.isMaximalTorusOf_of_forall
/-- info: 'TopComb.isMaximalTorusOf_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_of_forall

#check TopComb.isMaximalTorusOf_iff
/-- info: 'TopComb.isMaximalTorusOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_iff

#check TopComb.continuous_conj_toMonoidHom
/-- info: 'TopComb.continuous_conj_toMonoidHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_conj_toMonoidHom

#check TopComb.IsMaximalTorusOf.map_conj
/-- info: 'TopComb.IsMaximalTorusOf.map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.map_conj

#check TopComb.map_conj_eq_self_of_mem
/-- info: 'TopComb.map_conj_eq_self_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_eq_self_of_mem

#check TopComb.mem_normalizer_of_map_conj_eq
/-- info: 'TopComb.mem_normalizer_of_map_conj_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_map_conj_eq

#check TopComb.map_conj_eq_of_mem_normalizer
/-- info: 'TopComb.map_conj_eq_of_mem_normalizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_eq_of_mem_normalizer

#check TopComb.IsMaximalTorusOf.exists_mem_map_conj_le
/-- info: 'TopComb.IsMaximalTorusOf.exists_mem_map_conj_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.exists_mem_map_conj_le

#check TopComb.IsMaximalTorusOf.isClosed
/-- info: 'TopComb.IsMaximalTorusOf.isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.isClosed

#check TopComb.IsMaximalTorusOf.exists_mem_mul_mem_normalizer
/-- info: 'TopComb.IsMaximalTorusOf.exists_mem_mul_mem_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.exists_mem_mul_mem_normalizer

#check TopComb.IsMaximalTorusOf.exists_normalizer_smul
/-- info: 'TopComb.IsMaximalTorusOf.exists_normalizer_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.exists_normalizer_smul

#check TopComb.IsMaximalTorusOf.of_map_conj
/-- info: 'TopComb.IsMaximalTorusOf.of_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsMaximalTorusOf.of_map_conj

#check TopComb.le_normalizer_of_isMulCommutative
/-- info: 'TopComb.le_normalizer_of_isMulCommutative' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_normalizer_of_isMulCommutative

#check TopComb.isMaximalTorus_and_normalizer_le_of_fixedPoints
/-- info: 'TopComb.isMaximalTorus_and_normalizer_le_of_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorus_and_normalizer_le_of_fixedPoints

#check TopComb.locallyConnectedSpace_of_forall_exists_homeomorph
/-- info: 'TopComb.locallyConnectedSpace_of_forall_exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyConnectedSpace_of_forall_exists_homeomorph

#check TopComb.IsLocallySmooth.locallyConnectedSpace
/-- info: 'TopComb.IsLocallySmooth.locallyConnectedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.locallyConnectedSpace

#check TopComb.isClosed_univ_smul
/-- info: 'TopComb.isClosed_univ_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_univ_smul

#check TopComb.isOpen_setOf_forall_smul_mem
/-- info: 'TopComb.isOpen_setOf_forall_smul_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_setOf_forall_smul_mem

#check TopComb.isClosed_image_mk_of_isClosed
/-- info: 'TopComb.isClosed_image_mk_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_image_mk_of_isClosed

#check TopComb.principalFixedComponents
/-- info: 'TopComb.principalFixedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.principalFixedComponents

#check TopComb.mem_principalFixedComponents
/-- info: 'TopComb.mem_principalFixedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_principalFixedComponents

#check TopComb.mem_principalFixedComponents_of_mem
/-- info: 'TopComb.mem_principalFixedComponents_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_principalFixedComponents_of_mem

#check TopComb.mem_principalFixedComponents_of_mem_connectedComponentIn
/-- info: 'TopComb.mem_principalFixedComponents_of_mem_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_principalFixedComponents_of_mem_connectedComponentIn

#check TopComb.isClosed_principalFixedComponents
/-- info: 'TopComb.isClosed_principalFixedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_principalFixedComponents

#check TopComb.exists_mem_normalizer_stabilizer_eq
/-- info: 'TopComb.exists_mem_normalizer_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_normalizer_stabilizer_eq

#check TopComb.isMaximalTorusOf_stabilizer_of_mem_pointsOfType
/-- info: 'TopComb.isMaximalTorusOf_stabilizer_of_mem_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_stabilizer_of_mem_pointsOfType

#check TopComb.exists_normalizer_smul_eq
/-- info: 'TopComb.exists_normalizer_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizer_smul_eq

#check TopComb.notMaximalRankSet
/-- info: 'TopComb.notMaximalRankSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMaximalRankSet

#check TopComb.smul_mem_notMaximalRankSet_iff
/-- info: 'TopComb.smul_mem_notMaximalRankSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_notMaximalRankSet_iff

#check TopComb.mem_notMaximalRankSet_iff
/-- info: 'TopComb.mem_notMaximalRankSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_notMaximalRankSet_iff

#check TopComb.notMem_notMaximalRankSet_of_mem_pointsOfType
/-- info: 'TopComb.notMem_notMaximalRankSet_of_mem_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_notMaximalRankSet_of_mem_pointsOfType

#check TopComb.isMaximalTorusOf_stabilizer_of_orbitTypeOf_eq
/-- info: 'TopComb.isMaximalTorusOf_stabilizer_of_orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMaximalTorusOf_stabilizer_of_orbitTypeOf_eq

#check TopComb.orbitTypeOf_subMul
/-- info: 'TopComb.orbitTypeOf_subMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_subMul

#check TopComb.IsPrincipalIsotropy.isOpen_and_dense_pointsOfType
/-- info: 'TopComb.IsPrincipalIsotropy.isOpen_and_dense_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.isOpen_and_dense_pointsOfType

#check TopComb.principalFixedComponents_subset_closure
/-- info: 'TopComb.principalFixedComponents_subset_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.principalFixedComponents_subset_closure

#check TopComb.exists_isPreconnected_image_diff_notMaximalRankSet
/-- info: 'TopComb.exists_isPreconnected_image_diff_notMaximalRankSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isPreconnected_image_diff_notMaximalRankSet

#check TopComb.finite_setOf_orbit_normalizer
/-- info: 'TopComb.finite_setOf_orbit_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_setOf_orbit_normalizer

#check TopComb.fixedOrbitMap
/-- info: 'TopComb.fixedOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitMap

#check TopComb.fixedOrbitMap_mk
/-- info: 'TopComb.fixedOrbitMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitMap_mk

#check TopComb.continuous_fixedOrbitMap
/-- info: 'TopComb.continuous_fixedOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fixedOrbitMap

#check TopComb.isClosedMap_fixedOrbitMap
/-- info: 'TopComb.isClosedMap_fixedOrbitMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_fixedOrbitMap

#check TopComb.fixedOrbitMap_surjective
/-- info: 'TopComb.fixedOrbitMap_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitMap_surjective

#check TopComb.notMem_image_diff_of_mem
/-- info: 'TopComb.notMem_image_diff_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.notMem_image_diff_of_mem

#check TopComb.fixedOrbitMap_injective
/-- info: 'TopComb.fixedOrbitMap_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitMap_injective

#check TopComb.fixedOrbitHomeomorph
/-- info: 'TopComb.fixedOrbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitHomeomorph

#check TopComb.fixedOrbitHomeomorph_mk
/-- info: 'TopComb.fixedOrbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedOrbitHomeomorph_mk

#check TopComb.stabilizer_subgroup_eq_subgroupOf
/-- info: 'TopComb.stabilizer_subgroup_eq_subgroupOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_subgroup_eq_subgroupOf

#check TopComb.isOpen_setOf_mem_principalFixedComponents
/-- info: 'TopComb.isOpen_setOf_mem_principalFixedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_setOf_mem_principalFixedComponents

#check TopComb.isLocallySmooth_principalFixedComponents
/-- info: 'TopComb.isLocallySmooth_principalFixedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_principalFixedComponents

#check TopComb.isPrincipalIsotropy_principalFixedComponents
/-- info: 'TopComb.isPrincipalIsotropy_principalFixedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_principalFixedComponents

#check TopComb.isPrincipalOrbit_of_isPrincipalOrbit
/-- info: 'TopComb.isPrincipalOrbit_of_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_of_isPrincipalOrbit

#check TopComb.faithfulSMul_quotient_of_isPrincipalIsotropy
/-- info: 'TopComb.faithfulSMul_quotient_of_isPrincipalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faithfulSMul_quotient_of_isPrincipalIsotropy

#check TopComb.dense_pow_prime_eq_one
/-- info: 'TopComb.dense_pow_prime_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_pow_prime_eq_one

#check TopComb.forall_smul_eq_of_isTorus_of_type
/-- info: 'TopComb.forall_smul_eq_of_isTorus_of_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_of_isTorus_of_type

#check TopComb.forall_smul_eq_of_isTorus
/-- info: 'TopComb.forall_smul_eq_of_isTorus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_smul_eq_of_isTorus

#check TopComb.isPrincipalOrbit_of_isPrincipalOrbit_normalizer
/-- info: 'TopComb.isPrincipalOrbit_of_isPrincipalOrbit_normalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_of_isPrincipalOrbit_normalizer

#check TopComb.isPrincipalOrbit_smul_iff
/-- info: 'TopComb.isPrincipalOrbit_smul_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_smul_iff

#check TopComb.isPrincipalOrbit_normalizer_iff
/-- info: 'TopComb.isPrincipalOrbit_normalizer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_normalizer_iff

#check TopComb.image_fixedOrbitHomeomorph_principal
/-- info: 'TopComb.image_fixedOrbitHomeomorph_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_fixedOrbitHomeomorph_principal
