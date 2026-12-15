import TopComb.TransformationGroups.TopologicalGroup
import TopComb.TransformationGroups.HaarIntegral
import TopComb.TransformationGroups.Representation
import TopComb.TransformationGroups.OrbitSpace
import TopComb.TransformationGroups.Extension
import TopComb.TransformationGroups.Homogeneous

/-! Public statements of `TopComb.TransformationGroups` and their transitive axioms. -/

#check TopComb.exists_nhds_one_mul_mul_subset
/--
info: 'TopComb.exists_nhds_one_mul_mul_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_one_mul_mul_subset

#check TopComb.exists_nhds_one_pow_subset
/--
info: 'TopComb.exists_nhds_one_pow_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_one_pow_subset

#check TopComb.continuous_quotientKerEquivOfSurjective
/--
info: 'TopComb.continuous_quotientKerEquivOfSurjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_quotientKerEquivOfSurjective

#check TopComb.quotientKerContinuousMulEquiv
/--
info: 'TopComb.quotientKerContinuousMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientKerContinuousMulEquiv

#check TopComb.closure_range_pow_eq_topologicalClosure_zpowers
/--
info: 'TopComb.closure_range_pow_eq_topologicalClosure_zpowers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closure_range_pow_eq_topologicalClosure_zpowers

#check TopComb.inv_mem_closure_range_pow
/--
info: 'TopComb.inv_mem_closure_range_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_mem_closure_range_pow

#check TopComb.mem_normalizer_iff_forall_conj_mem
/--
info: 'TopComb.mem_normalizer_iff_forall_conj_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_iff_forall_conj_mem

#check TopComb.exists_nhds_one_conj_invariant_subset
/--
info: 'TopComb.exists_nhds_one_conj_invariant_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_nhds_one_conj_invariant_subset

#check TopComb.le_center_of_isTotallyDisconnected
/--
info: 'TopComb.le_center_of_isTotallyDisconnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_center_of_isTotallyDisconnected

#check TopComb.continuous_integral_of_compactSpace
/--
info: 'TopComb.continuous_integral_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_integral_of_compactSpace

#check TopComb.hasDerivAt_integral_of_compactSpace
/--
info: 'TopComb.hasDerivAt_integral_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_integral_of_compactSpace

#check TopComb.haarIntegral_eq_integral
/--
info: 'TopComb.haarIntegral_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.haarIntegral_eq_integral

#check TopComb.eq_haarIntegral_of_isMulLeftInvariant
/--
info: 'TopComb.eq_haarIntegral_of_isMulLeftInvariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_haarIntegral_of_isMulLeftInvariant

#check TopComb.existsUnique_haarIntegral
/--
info: 'TopComb.existsUnique_haarIntegral' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_haarIntegral

#check TopComb.exists_orthogonal_congr_euclideanSpace
/--
info: 'TopComb.exists_orthogonal_congr_euclideanSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_congr_euclideanSpace

#check TopComb.exists_isInternal_isSimpleModule_of_continuous
/--
info: 'TopComb.exists_isInternal_isSimpleModule_of_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isInternal_isSimpleModule_of_continuous

#check TopComb.isClosed_actionKernel
/--
info: 'TopComb.isClosed_actionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_actionKernel

#check TopComb.faithfulSMul_quotientActionKernel
/--
info: 'TopComb.faithfulSMul_quotientActionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.faithfulSMul_quotientActionKernel

#check TopComb.continuousSMul_quotientActionKernel
/--
info: 'TopComb.continuousSMul_quotientActionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_quotientActionKernel

#check TopComb.isClosedMap_smul_of_compactSpace
/--
info: 'TopComb.isClosedMap_smul_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_smul_of_compactSpace

#check TopComb.isClosed_univ_smul_of_compactSpace
/--
info: 'TopComb.isClosed_univ_smul_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_univ_smul_of_compactSpace

#check TopComb.isClosedMap_orbitRel_mk
/--
info: 'TopComb.isClosedMap_orbitRel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_orbitRel_mk

#check TopComb.isProperMap_orbitRel_mk
/--
info: 'TopComb.isProperMap_orbitRel_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperMap_orbitRel_mk

#check TopComb.t2Space_orbitRel_quotient
/--
info: 'TopComb.t2Space_orbitRel_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_orbitRel_quotient

#check TopComb.compactSpace_iff_orbitRel_quotient
/--
info: 'TopComb.compactSpace_iff_orbitRel_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_iff_orbitRel_quotient

#check TopComb.locallyCompactSpace_iff_orbitRel_quotient
/--
info: 'TopComb.locallyCompactSpace_iff_orbitRel_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyCompactSpace_iff_orbitRel_quotient

#check TopComb.exists_continuous_section_of_isClosed
/--
info: 'TopComb.exists_continuous_section_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuous_section_of_isClosed

#check TopComb.isClosed_range_of_section
/--
info: 'TopComb.isClosed_range_of_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_range_of_section

#check TopComb.existsUnique_equivariant_extension_of_isClosed
/--
info: 'TopComb.existsUnique_equivariant_extension_of_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_equivariant_extension_of_isClosed

#check TopComb.existsUnique_equivariant_extension_of_section
/--
info: 'TopComb.existsUnique_equivariant_extension_of_section' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.existsUnique_equivariant_extension_of_section

#check TopComb.exists_equivariant_extension_of_compactSpace
/--
info: 'TopComb.exists_equivariant_extension_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariant_extension_of_compactSpace

#check TopComb.quotientStabilizerHomeomorphOrbit
/--
info: 'TopComb.quotientStabilizerHomeomorphOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientStabilizerHomeomorphOrbit

#check TopComb.quotientStabilizerHomeomorphOrbit_mk
/--
info: 'TopComb.quotientStabilizerHomeomorphOrbit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientStabilizerHomeomorphOrbit_mk

#check TopComb.homogeneousMap
/--
info: 'TopComb.homogeneousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousMap

#check TopComb.exists_eq_homogeneousMap
/--
info: 'TopComb.exists_eq_homogeneousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_homogeneousMap

#check TopComb.nonempty_equivariantMap_iff
/--
info: 'TopComb.nonempty_equivariantMap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_equivariantMap_iff

#check TopComb.homogeneousMap_eq_iff
/--
info: 'TopComb.homogeneousMap_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousMap_eq_iff

#check TopComb.homogeneousMap_homogeneousMap
/--
info: 'TopComb.homogeneousMap_homogeneousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousMap_homogeneousMap

#check TopComb.homogeneousEquivariantHomeomorph
/--
info: 'TopComb.homogeneousEquivariantHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homogeneousEquivariantHomeomorph

#check TopComb.exists_mem_normalizer_of_equivariantMap
/--
info: 'TopComb.exists_mem_normalizer_of_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_normalizer_of_equivariantMap

#check TopComb.normalizerHom_ker
/--
info: 'TopComb.normalizerHom_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerHom_ker

#check TopComb.normalizerHom_surjective
/--
info: 'TopComb.normalizerHom_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerHom_surjective

#check TopComb.isClosed_normalizer
/--
info: 'TopComb.isClosed_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_normalizer

#check TopComb.normalizerQuotientMulEquiv
/--
info: 'TopComb.normalizerQuotientMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalizerQuotientMulEquiv

#check TopComb.isEmbedding_normalizerQuotientMulEquiv
/--
info: 'TopComb.isEmbedding_normalizerQuotientMulEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_normalizerQuotientMulEquiv

#check TopComb.equivariantHomeomorph_of_equivariantMap_of_equivariantMap
/--
info: 'TopComb.equivariantHomeomorph_of_equivariantMap_of_equivariantMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomeomorph_of_equivariantMap_of_equivariantMap
