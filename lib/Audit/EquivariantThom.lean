module

import TopComb.KTheory.EquivariantThom.ComplexRepresentations
import TopComb.KTheory.EquivariantThom.Compressions
import TopComb.KTheory.EquivariantThom.ContractibleComplexes
import TopComb.KTheory.EquivariantThom.DegreeThom
import TopComb.KTheory.EquivariantThom.FibreIntegral
import TopComb.KTheory.EquivariantThom.HomogeneousCharacters
import TopComb.KTheory.EquivariantThom.IndexBundles
import TopComb.KTheory.EquivariantThom.IndexExistence
import TopComb.KTheory.EquivariantThom.IndexMap
import TopComb.KTheory.EquivariantThom.IndexOperations
import TopComb.KTheory.EquivariantThom.IndexUnique
import TopComb.KTheory.EquivariantThom.KernelComparison
import TopComb.KTheory.EquivariantThom.KoszulBundles
import TopComb.KTheory.EquivariantThom.LineBundles
import TopComb.KTheory.EquivariantThom.OperatorKernels
import TopComb.KTheory.EquivariantThom.PairThom
import TopComb.KTheory.EquivariantThom.Projections
import TopComb.KTheory.EquivariantThom.ProjectiveCompletion
import TopComb.KTheory.EquivariantThom.Quantization
import TopComb.KTheory.EquivariantThom.RepQuotient
import TopComb.KTheory.EquivariantThom.SphereIntegrals
import TopComb.KTheory.EquivariantThom.SphereQuantization
import TopComb.KTheory.EquivariantThom.ThomClass
import TopComb.KTheory.EquivariantThom.ThomIsomorphism
import TopComb.KTheory.EquivariantThom.UnitSphere

/-! # Axiom audit of the Thom isomorphism in equivariant K-theory

Prints the definitions and main results of `KTheory/EquivariantThom/` (quantized spaces and their
index homomorphisms, the unit sphere of a hermitian space, the Koszul complex over a projective
completion, the Bott class of a complex representation and its Euler class, and the Thom
isomorphism, also for pairs in all integral degrees; T. tom Dieck, *Transformation Groups*, IV,
Section 10) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/EquivariantThom.lean`.
-/

#check @TopComb.EquivariantThom.UnitaryModel
/--
info: 'TopComb.EquivariantThom.UnitaryModel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel

#check @TopComb.EquivariantThom.UnitaryModel.orbitMap
/--
info: 'TopComb.EquivariantThom.UnitaryModel.orbitMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.orbitMap

#check @TopComb.EquivariantThom.UnitaryModel.orbitMap_apply
/--
info: 'TopComb.EquivariantThom.UnitaryModel.orbitMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.orbitMap_apply

#check @TopComb.EquivariantThom.UnitaryModel.orbitMap_injective
/--
info: 'TopComb.EquivariantThom.UnitaryModel.orbitMap_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.orbitMap_injective

#check @TopComb.EquivariantThom.UnitaryModel.norm_eq
/--
info: 'TopComb.EquivariantThom.UnitaryModel.norm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.norm_eq

#check @TopComb.EquivariantThom.UnitaryModel.norm_smul_rep
/--
info: 'TopComb.EquivariantThom.UnitaryModel.norm_smul_rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.norm_smul_rep

#check @TopComb.EquivariantThom.UnitaryModel.rep
/--
info: 'TopComb.EquivariantThom.UnitaryModel.rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.rep

#check @TopComb.EquivariantThom.UnitaryModel.equiv
/--
info: 'TopComb.EquivariantThom.UnitaryModel.equiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.equiv

#check @TopComb.EquivariantThom.UnitaryModel.equiv_smul
/--
info: 'TopComb.EquivariantThom.UnitaryModel.equiv_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.equiv_smul

#check @TopComb.EquivariantThom.UnitaryModel.sphereMap
/--
info: 'TopComb.EquivariantThom.UnitaryModel.sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.sphereMap

#check @TopComb.EquivariantThom.UnitaryModel.continuous_sphereMap
/--
info: 'TopComb.EquivariantThom.UnitaryModel.continuous_sphereMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.UnitaryModel.continuous_sphereMap

#check @TopComb.EquivariantThom.complexBottK
/--
info: 'TopComb.EquivariantThom.complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.complexBottK

#check @TopComb.EquivariantThom.pull_infty_complexBottK
/--
info: 'TopComb.EquivariantThom.pull_infty_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_infty_complexBottK

#check @TopComb.EquivariantThom.pull_origin_complexBottK
/--
info: 'TopComb.EquivariantThom.pull_origin_complexBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_origin_complexBottK

#check @TopComb.EquivariantThom.modelK
/--
info: 'TopComb.EquivariantThom.modelK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.modelK

#check @TopComb.EquivariantThom.complexThom
/--
info: 'TopComb.EquivariantThom.complexThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.complexThom

#check @TopComb.EquivariantThom.pull_complexThom
/--
info: 'TopComb.EquivariantThom.pull_complexThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_complexThom

#check @TopComb.EquivariantThom.complexThom_natural
/--
info: 'TopComb.EquivariantThom.complexThom_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.complexThom_natural

#check @TopComb.EquivariantThom.pull_repQuot_complex_injective
/--
info: 'TopComb.EquivariantThom.pull_repQuot_complex_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_repQuot_complex_injective

#check @TopComb.EquivariantThom.reducedKMap_zeroSection_complexThom
/--
info: 'TopComb.EquivariantThom.reducedKMap_zeroSection_complexThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.reducedKMap_zeroSection_complexThom

#check @TopComb.BoundedCompression.norm_compression_defect_le
/--
info: 'TopComb.BoundedCompression.norm_compression_defect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.norm_compression_defect_le

#check @TopComb.BoundedCompression.norm_nearIdem_compression_sub_le
/--
info: 'TopComb.BoundedCompression.norm_nearIdem_compression_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.norm_nearIdem_compression_sub_le

#check @TopComb.BoundedCompression.compressedIdem_comp_self
/--
info: 'TopComb.BoundedCompression.compressedIdem_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.compressedIdem_comp_self

#check @TopComb.BoundedCompression.norm_conj_compressedIdem_sub_le
/--
info: 'TopComb.BoundedCompression.norm_conj_compressedIdem_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.norm_conj_compressedIdem_sub_le

#check @TopComb.BoundedCompression.compression_bounds
/--
info: 'TopComb.BoundedCompression.compression_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.compression_bounds

#check @TopComb.BoundedCompression.eq_zero_of_compression
/--
info: 'TopComb.BoundedCompression.eq_zero_of_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.eq_zero_of_compression

#check @TopComb.BoundedCompression.norm_inverse_compression_sub_le
/--
info: 'TopComb.BoundedCompression.norm_inverse_compression_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.norm_inverse_compression_sub_le

#check @TopComb.BoundedCompression.isUnit_compressedUnit
/--
info: 'TopComb.BoundedCompression.isUnit_compressedUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.isUnit_compressedUnit

#check @TopComb.BoundedCompression.compressedInv_mul_idem
/--
info: 'TopComb.BoundedCompression.compressedInv_mul_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.compressedInv_mul_idem

#check @TopComb.BoundedCompression.idem_mul_compressedInv
/--
info: 'TopComb.BoundedCompression.idem_mul_compressedInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.idem_mul_compressedInv

#check @TopComb.BoundedCompression.compressedInv_mul_compression
/--
info: 'TopComb.BoundedCompression.compressedInv_mul_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.compressedInv_mul_compression

#check @TopComb.BoundedCompression.norm_compressedInv_sub_le
/--
info: 'TopComb.BoundedCompression.norm_compressedInv_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BoundedCompression.norm_compressedInv_sub_le

#check @TopComb.of_idemImage_comm
/--
info: 'TopComb.of_idemImage_comm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_idemImage_comm

#check @TopComb.of_idemImage_add
/--
info: 'TopComb.of_idemImage_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_idemImage_add

#check @TopComb.of_idemImage_zero
/--
info: 'TopComb.of_idemImage_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.of_idemImage_zero

#check @TopComb.sum_of_contraction
/--
info: 'TopComb.sum_of_contraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_of_contraction

#check @TopComb.ExteriorKoszul.contractLeft_mem
/--
info: 'TopComb.ExteriorKoszul.contractLeft_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.contractLeft_mem

#check @TopComb.ExteriorKoszul.ι_mul_mem
/--
info: 'TopComb.ExteriorKoszul.ι_mul_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.ι_mul_mem

#check @TopComb.ExteriorKoszul.wedge
/--
info: 'TopComb.ExteriorKoszul.wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.wedge

#check @TopComb.ExteriorKoszul.coe_wedge
/--
info: 'TopComb.ExteriorKoszul.coe_wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.coe_wedge

#check @TopComb.ExteriorKoszul.contract
/--
info: 'TopComb.ExteriorKoszul.contract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.contract

#check @TopComb.ExteriorKoszul.coe_contract
/--
info: 'TopComb.ExteriorKoszul.coe_contract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.coe_contract

#check @TopComb.ExteriorKoszul.wedge_wedge
/--
info: 'TopComb.ExteriorKoszul.wedge_wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.wedge_wedge

#check @TopComb.ExteriorKoszul.contract_wedge_zero
/--
info: 'TopComb.ExteriorKoszul.contract_wedge_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.contract_wedge_zero

#check @TopComb.ExteriorKoszul.contract_wedge_add
/--
info: 'TopComb.ExteriorKoszul.contract_wedge_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.contract_wedge_add

#check @TopComb.ExteriorKoszul.map_wedge
/--
info: 'TopComb.ExteriorKoszul.map_wedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.map_wedge

#check @TopComb.ExteriorKoszul.map_contractLeft
/--
info: 'TopComb.ExteriorKoszul.map_contractLeft'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.map_contractLeft

#check @TopComb.ExteriorKoszul.map_contract
/--
info: 'TopComb.ExteriorKoszul.map_contract'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExteriorKoszul.map_contract

#check @TopComb.EquivariantThom.repTwist
/--
info: 'TopComb.EquivariantThom.repTwist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwist

#check @TopComb.EquivariantThom.repTwist_mk
/--
info: 'TopComb.EquivariantThom.repTwist_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwist_mk

#check @TopComb.EquivariantThom.repTwist_comp
/--
info: 'TopComb.EquivariantThom.repTwist_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwist_comp

#check @TopComb.EquivariantThom.repTwist_naturality
/--
info: 'TopComb.EquivariantThom.repTwist_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwist_naturality

#check @TopComb.EquivariantThom.repTwistK
/--
info: 'TopComb.EquivariantThom.repTwistK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwistK

#check @TopComb.EquivariantThom.repTwistK_apply
/--
info: 'TopComb.EquivariantThom.repTwistK_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwistK_apply

#check @TopComb.EquivariantThom.repTwist_sum
/--
info: 'TopComb.EquivariantThom.repTwist_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repTwist_sum

#check @TopComb.EquivariantThom.repConeSuspension
/--
info: 'TopComb.EquivariantThom.repConeSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repConeSuspension

#check @TopComb.EquivariantThom.repConeSuspension_comp_coneToCofibre
/--
info: 'TopComb.EquivariantThom.repConeSuspension_comp_coneToCofibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repConeSuspension_comp_coneToCofibre

#check @TopComb.EquivariantThom.repConeSuspension_comp_coneToLine
/--
info: 'TopComb.EquivariantThom.repConeSuspension_comp_coneToLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repConeSuspension_comp_coneToLine

#check @TopComb.EquivariantThom.isClosedEmbedding_repSuspension
/--
info: 'TopComb.EquivariantThom.isClosedEmbedding_repSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isClosedEmbedding_repSuspension

#check @TopComb.EquivariantThom.isCollapse_repSuspension
/--
info: 'TopComb.EquivariantThom.isCollapse_repSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCollapse_repSuspension

#check @TopComb.EquivariantThom.pointedBott
/--
info: 'TopComb.EquivariantThom.pointedBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBott

#check @TopComb.EquivariantThom.pointedBoundary
/--
info: 'TopComb.EquivariantThom.pointedBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBoundary

#check @TopComb.EquivariantThom.degreeThom
/--
info: 'TopComb.EquivariantThom.degreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.degreeThom

#check @TopComb.EquivariantThom.degreeThom_apply
/--
info: 'TopComb.EquivariantThom.degreeThom_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.degreeThom_apply

#check @TopComb.EquivariantThom.degreeThom_natural
/--
info: 'TopComb.EquivariantThom.degreeThom_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.degreeThom_natural

#check @TopComb.EquivariantThom.thomEquiv_bottEquiv
/--
info: 'TopComb.EquivariantThom.thomEquiv_bottEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomEquiv_bottEquiv

#check @TopComb.EquivariantThom.pointedBott_degreeThom
/--
info: 'TopComb.EquivariantThom.pointedBott_degreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBott_degreeThom

#check @TopComb.EquivariantThom.isClosedEmbedding_repMap
/--
info: 'TopComb.EquivariantThom.isClosedEmbedding_repMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isClosedEmbedding_repMap

#check @TopComb.EquivariantThom.isCollapse_repMap
/--
info: 'TopComb.EquivariantThom.isCollapse_repMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCollapse_repMap

#check @TopComb.EquivariantThom.cofibreBoundary_thomEquiv
/--
info: 'TopComb.EquivariantThom.cofibreBoundary_thomEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.cofibreBoundary_thomEquiv

#check @TopComb.EquivariantThom.pointedBoundary_degreeThom
/--
info: 'TopComb.EquivariantThom.pointedBoundary_degreeThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBoundary_degreeThom

#check @TopComb.Quantization.fibreIntegral
/--
info: 'TopComb.Quantization.fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.fibreIntegral

#check @TopComb.Quantization.apply_fibreIntegral
/--
info: 'TopComb.Quantization.apply_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.apply_fibreIntegral

#check @TopComb.Quantization.map_fibreIntegral
/--
info: 'TopComb.Quantization.map_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.map_fibreIntegral

#check @TopComb.Quantization.fibreIntegral_add
/--
info: 'TopComb.Quantization.fibreIntegral_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.fibreIntegral_add

#check @TopComb.Quantization.fibreIntegral_const
/--
info: 'TopComb.Quantization.fibreIntegral_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.fibreIntegral_const

#check @TopComb.Quantization.continuous_integral_param
/--
info: 'TopComb.Quantization.continuous_integral_param'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_integral_param

#check @TopComb.Quantization.matrixContinuous_fibreIntegral
/--
info: 'TopComb.Quantization.matrixContinuous_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.matrixContinuous_fibreIntegral

#check @TopComb.Quantization.matrixContinuous_kernel_smul
/--
info: 'TopComb.Quantization.matrixContinuous_kernel_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.matrixContinuous_kernel_smul

#check @TopComb.Quantization.exists_bound_of_matrixContinuous
/--
info: 'TopComb.Quantization.exists_bound_of_matrixContinuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.exists_bound_of_matrixContinuous

#check @TopComb.Quantization.KernelNull
/--
info: 'TopComb.Quantization.KernelNull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull

#check @TopComb.Quantization.KernelNull.linear
/--
info: 'TopComb.Quantization.KernelNull.linear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.linear

#check @TopComb.Quantization.KernelNull.add
/--
info: 'TopComb.Quantization.KernelNull.add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.add

#check @TopComb.Quantization.KernelNull.neg
/--
info: 'TopComb.Quantization.KernelNull.neg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.neg

#check @TopComb.Quantization.KernelNull.congr
/--
info: 'TopComb.Quantization.KernelNull.congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.congr

#check @TopComb.Quantization.KernelNull.pull
/--
info: 'TopComb.Quantization.KernelNull.pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.pull

#check @TopComb.Quantization.KernelNull.family
/--
info: 'TopComb.Quantization.KernelNull.family'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.family

#check @TopComb.Quantization.KernelNull.kernel_smul
/--
info: 'TopComb.Quantization.KernelNull.kernel_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.kernel_smul

#check @TopComb.EquivariantThom.exists_orthonormal_eigenbasis
/--
info: 'TopComb.EquivariantThom.exists_orthonormal_eigenbasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_orthonormal_eigenbasis

#check @TopComb.EquivariantThom.character_scalarRep
/--
info: 'TopComb.EquivariantThom.character_scalarRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.character_scalarRep

#check @TopComb.EquivariantThom.powerSeries
/--
info: 'TopComb.EquivariantThom.powerSeries'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.powerSeries

#check @TopComb.EquivariantThom.one_sub_mul_powerSeries
/--
info: 'TopComb.EquivariantThom.one_sub_mul_powerSeries'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.one_sub_mul_powerSeries

#check @TopComb.EquivariantThom.coeff_prod_powerSeries
/--
info: 'TopComb.EquivariantThom.coeff_prod_powerSeries'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.coeff_prod_powerSeries

#check @TopComb.EquivariantThom.reverse_charpoly_of_eigenbasis
/--
info: 'TopComb.EquivariantThom.reverse_charpoly_of_eigenbasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.reverse_charpoly_of_eigenbasis

#check @TopComb.EquivariantThom.prod_mul_prod_powerSeries
/--
info: 'TopComb.EquivariantThom.prod_mul_prod_powerSeries'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.prod_mul_prod_powerSeries

#check @TopComb.EquivariantThom.repObj
/--
info: 'TopComb.EquivariantThom.repObj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repObj

#check @TopComb.EquivariantThom.sum_power_mul_scalarRep
/--
info: 'TopComb.EquivariantThom.sum_power_mul_scalarRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.sum_power_mul_scalarRep

#check @TopComb.EquivariantThom.basePt
/--
info: 'TopComb.EquivariantThom.basePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.basePt

#check @TopComb.EquivariantThom.smul_basePt
/--
info: 'TopComb.EquivariantThom.smul_basePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.smul_basePt

#check @TopComb.EquivariantThom.continuous_basePt
/--
info: 'TopComb.EquivariantThom.continuous_basePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_basePt

#check @TopComb.EquivariantThom.basePt_eq
/--
info: 'TopComb.EquivariantThom.basePt_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.basePt_eq

#check @TopComb.EquivariantThom.IndexMaps
/--
info: 'TopComb.EquivariantThom.IndexMaps'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps

#check @TopComb.EquivariantThom.IndexDatum
/--
info: 'TopComb.EquivariantThom.IndexDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexDatum

#check @TopComb.EquivariantThom.IndexMaps.kernelFun
/--
info: 'TopComb.EquivariantThom.IndexMaps.kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.kernelFun

#check @TopComb.EquivariantThom.IndexMaps.continuous_kernelFun
/--
info: 'TopComb.EquivariantThom.IndexMaps.continuous_kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.continuous_kernelFun

#check @TopComb.EquivariantThom.IndexMaps.modelFun
/--
info: 'TopComb.EquivariantThom.IndexMaps.modelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.modelFun

#check @TopComb.EquivariantThom.IndexMaps.continuous_modelFun
/--
info: 'TopComb.EquivariantThom.IndexMaps.continuous_modelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.continuous_modelFun

#check @TopComb.EquivariantThom.indexDefect
/--
info: 'TopComb.EquivariantThom.indexDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexDefect

#check @TopComb.EquivariantThom.continuous_indexDefect
/--
info: 'TopComb.EquivariantThom.continuous_indexDefect'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_indexDefect

#check @TopComb.EquivariantThom.IsIndex
/--
info: 'TopComb.EquivariantThom.IsIndex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex

#check @TopComb.EquivariantThom.norm_apply_le_of_opNorm
/--
info: 'TopComb.EquivariantThom.norm_apply_le_of_opNorm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.norm_apply_le_of_opNorm

#check @TopComb.EquivariantThom.polyAction
/--
info: 'TopComb.EquivariantThom.polyAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyAction

#check @TopComb.EquivariantThom.polyAction_apply
/--
info: 'TopComb.EquivariantThom.polyAction_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyAction_apply

#check @TopComb.EquivariantThom.polyAction_mul
/--
info: 'TopComb.EquivariantThom.polyAction_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyAction_mul

#check @TopComb.EquivariantThom.polyAction_one
/--
info: 'TopComb.EquivariantThom.polyAction_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyAction_one

#check @TopComb.EquivariantThom.polyRep
/--
info: 'TopComb.EquivariantThom.polyRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyRep

#check @TopComb.EquivariantThom.actionHom_polyRep
/--
info: 'TopComb.EquivariantThom.actionHom_polyRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_polyRep

#check @TopComb.EquivariantThom.translation
/--
info: 'TopComb.EquivariantThom.translation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.translation

#check @TopComb.EquivariantThom.functionAction
/--
info: 'TopComb.EquivariantThom.functionAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.functionAction

#check @TopComb.EquivariantThom.functionAction_apply
/--
info: 'TopComb.EquivariantThom.functionAction_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.functionAction_apply

#check @TopComb.EquivariantThom.functionAction_mul
/--
info: 'TopComb.EquivariantThom.functionAction_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.functionAction_mul

#check @TopComb.EquivariantThom.functionAction_one
/--
info: 'TopComb.EquivariantThom.functionAction_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.functionAction_one

#check @TopComb.EquivariantThom.functionAction_comp_evalPoly
/--
info: 'TopComb.EquivariantThom.functionAction_comp_evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.functionAction_comp_evalPoly

#check @TopComb.EquivariantThom.polyAction_comp_coeffPoly
/--
info: 'TopComb.EquivariantThom.polyAction_comp_coeffPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyAction_comp_coeffPoly

#check @TopComb.EquivariantThom.evalAt_naturality
/--
info: 'TopComb.EquivariantThom.evalAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.evalAt_naturality

#check @TopComb.EquivariantThom.coeffAt_naturality
/--
info: 'TopComb.EquivariantThom.coeffAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.coeffAt_naturality

#check @TopComb.EquivariantThom.ofOp_evalAt_naturality
/--
info: 'TopComb.EquivariantThom.ofOp_evalAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ofOp_evalAt_naturality

#check @TopComb.EquivariantThom.ofOp_coeffAt_naturality
/--
info: 'TopComb.EquivariantThom.ofOp_coeffAt_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ofOp_coeffAt_naturality

#check @TopComb.EquivariantThom.idemOp
/--
info: 'TopComb.EquivariantThom.idemOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemOp

#check @TopComb.EquivariantThom.idemOp_apply
/--
info: 'TopComb.EquivariantThom.idemOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemOp_apply

#check @TopComb.EquivariantThom.familyOp_idemOp_mul_self
/--
info: 'TopComb.EquivariantThom.familyOp_idemOp_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.familyOp_idemOp_mul_self

#check @TopComb.EquivariantThom.familyOp_idemOp_naturality
/--
info: 'TopComb.EquivariantThom.familyOp_idemOp_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.familyOp_idemOp_naturality

#check @TopComb.EquivariantThom.idemCommutator
/--
info: 'TopComb.EquivariantThom.idemCommutator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemCommutator

#check @TopComb.EquivariantThom.polyIdem
/--
info: 'TopComb.EquivariantThom.polyIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyIdem

#check @TopComb.EquivariantThom.polyInv
/--
info: 'TopComb.EquivariantThom.polyInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyInv

#check @TopComb.EquivariantThom.idemBound
/--
info: 'TopComb.EquivariantThom.idemBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemBound

#check @TopComb.EquivariantThom.one_le_idemBound
/--
info: 'TopComb.EquivariantThom.one_le_idemBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.one_le_idemBound

#check @TopComb.EquivariantThom.norm_evalPoly_comp_coeffPoly_le_idemBound
/--
info: 'TopComb.EquivariantThom.norm_evalPoly_comp_coeffPoly_le_idemBound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.norm_evalPoly_comp_coeffPoly_le_idemBound

#check @TopComb.EquivariantThom.norm_familyOp_idemOp_le
/--
info: 'TopComb.EquivariantThom.norm_familyOp_idemOp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.norm_familyOp_idemOp_le

#check @TopComb.EquivariantThom.polyIdem_comp_self
/--
info: 'TopComb.EquivariantThom.polyIdem_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyIdem_comp_self

#check @TopComb.EquivariantThom.polyIdem_comp_polyInv
/--
info: 'TopComb.EquivariantThom.polyIdem_comp_polyInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyIdem_comp_polyInv

#check @TopComb.EquivariantThom.polyInv_comp_compression
/--
info: 'TopComb.EquivariantThom.polyInv_comp_compression'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyInv_comp_compression

#check @TopComb.EquivariantThom.compression_defect_lt
/--
info: 'TopComb.EquivariantThom.compression_defect_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.compression_defect_lt

#check @TopComb.EquivariantThom.continuous_polyIdem
/--
info: 'TopComb.EquivariantThom.continuous_polyIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_polyIdem

#check @TopComb.EquivariantThom.continuous_polyInv
/--
info: 'TopComb.EquivariantThom.continuous_polyInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_polyInv

#check @TopComb.EquivariantThom.polyIdem_naturality
/--
info: 'TopComb.EquivariantThom.polyIdem_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyIdem_naturality

#check @TopComb.EquivariantThom.polyInv_naturality
/--
info: 'TopComb.EquivariantThom.polyInv_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyInv_naturality

#check @TopComb.EquivariantThom.coeffPoly_familyOp_evalPoly
/--
info: 'TopComb.EquivariantThom.coeffPoly_familyOp_evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.coeffPoly_familyOp_evalPoly

#check @TopComb.EquivariantThom.exists_image_polyIdem
/--
info: 'TopComb.EquivariantThom.exists_image_polyIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_image_polyIdem

#check @TopComb.EquivariantThom.ofOp_polyInv_naturality
/--
info: 'TopComb.EquivariantThom.ofOp_polyInv_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ofOp_polyInv_naturality

#check @TopComb.EquivariantThom.integral_evalAt_coeffAt
/--
info: 'TopComb.EquivariantThom.integral_evalAt_coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.integral_evalAt_coeffAt

#check @TopComb.EquivariantThom.homOp_kernel
/--
info: 'TopComb.EquivariantThom.homOp_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.homOp_kernel

#check @TopComb.EquivariantThom.exists_indexDatum_of_small
/--
info: 'TopComb.EquivariantThom.exists_indexDatum_of_small'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_indexDatum_of_small

#check @TopComb.EquivariantThom.norm_integral_defect_le
/--
info: 'TopComb.EquivariantThom.norm_integral_defect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.norm_integral_defect_le

#check @TopComb.EquivariantThom.zeroDatum
/--
info: 'TopComb.EquivariantThom.zeroDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.zeroDatum

#check @TopComb.EquivariantThom.exists_indexDatum
/--
info: 'TopComb.EquivariantThom.exists_indexDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_indexDatum

#check @TopComb.EquivariantThom.exists_isIndex
/--
info: 'TopComb.EquivariantThom.exists_isIndex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_isIndex

#check @TopComb.EquivariantThom.indexBundle
/--
info: 'TopComb.EquivariantThom.indexBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexBundle

#check @TopComb.EquivariantThom.isIndex_indexBundle
/--
info: 'TopComb.EquivariantThom.isIndex_indexBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isIndex_indexBundle

#check @TopComb.EquivariantThom.IsIndex.bundleGerm_eq
/--
info: 'TopComb.EquivariantThom.IsIndex.bundleGerm_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex.bundleGerm_eq

#check @TopComb.EquivariantThom.indexInvariant
/--
info: 'TopComb.EquivariantThom.indexInvariant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexInvariant

#check @TopComb.EquivariantThom.indexK
/--
info: 'TopComb.EquivariantThom.indexK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexK

#check @TopComb.EquivariantThom.indexK_of
/--
info: 'TopComb.EquivariantThom.indexK_of'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexK_of

#check @TopComb.EquivariantThom.indexK_mul
/--
info: 'TopComb.EquivariantThom.indexK_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexK_mul

#check @TopComb.EquivariantThom.indexK_pull
/--
info: 'TopComb.EquivariantThom.indexK_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexK_pull

#check @TopComb.EquivariantThom.IndexMaps.matrixContinuous_ambientFun_basePt
/--
info: 'TopComb.EquivariantThom.IndexMaps.matrixContinuous_ambientFun_basePt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.matrixContinuous_ambientFun_basePt

#check @TopComb.EquivariantThom.IndexMaps.map
/--
info: 'TopComb.EquivariantThom.IndexMaps.map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.map

#check @TopComb.EquivariantThom.IndexMaps.continuous_incl_comp_retr
/--
info: 'TopComb.EquivariantThom.IndexMaps.continuous_incl_comp_retr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.continuous_incl_comp_retr

#check @TopComb.EquivariantThom.IndexMaps.map_incl_comp_retr_eq_zero
/--
info: 'TopComb.EquivariantThom.IndexMaps.map_incl_comp_retr_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.map_incl_comp_retr_eq_zero

#check @TopComb.EquivariantThom.IndexMaps.map_retr_comp_incl_eq_zero
/--
info: 'TopComb.EquivariantThom.IndexMaps.map_retr_comp_incl_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.map_retr_comp_incl_eq_zero

#check @TopComb.EquivariantThom.IndexMaps.map_incl_comp_retr
/--
info: 'TopComb.EquivariantThom.IndexMaps.map_incl_comp_retr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.map_incl_comp_retr

#check @TopComb.EquivariantThom.IndexMaps.map_kernelFun
/--
info: 'TopComb.EquivariantThom.IndexMaps.map_kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.map_kernelFun

#check @TopComb.EquivariantThom.IndexMaps.integral_map_incl_comp_retr
/--
info: 'TopComb.EquivariantThom.IndexMaps.integral_map_incl_comp_retr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.integral_map_incl_comp_retr

#check @TopComb.EquivariantThom.IndexMaps.sum
/--
info: 'TopComb.EquivariantThom.IndexMaps.sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexMaps.sum

#check @TopComb.EquivariantThom.kernelNull_map
/--
info: 'TopComb.EquivariantThom.kernelNull_map'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.kernelNull_map

#check @TopComb.EquivariantThom.kernelNull_model
/--
info: 'TopComb.EquivariantThom.kernelNull_model'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.kernelNull_model

#check @TopComb.EquivariantThom.matrixContinuous_ambient_mul
/--
info: 'TopComb.EquivariantThom.matrixContinuous_ambient_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.matrixContinuous_ambient_mul

#check @TopComb.EquivariantThom.IndexDatum.ofIso
/--
info: 'TopComb.EquivariantThom.IndexDatum.ofIso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexDatum.ofIso

#check @TopComb.EquivariantThom.IsIndex.of_iso
/--
info: 'TopComb.EquivariantThom.IsIndex.of_iso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex.of_iso

#check @TopComb.EquivariantThom.IndexDatum.biprod
/--
info: 'TopComb.EquivariantThom.IndexDatum.biprod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexDatum.biprod

#check @TopComb.EquivariantThom.IsIndex.biprod
/--
info: 'TopComb.EquivariantThom.IsIndex.biprod'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex.biprod

#check @TopComb.EquivariantThom.baseFst
/--
info: 'TopComb.EquivariantThom.baseFst' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.baseFst

#check @TopComb.EquivariantThom.continuous_baseFst
/--
info: 'TopComb.EquivariantThom.continuous_baseFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_baseFst

#check @TopComb.EquivariantThom.idemFun_pull_baseFst
/--
info: 'TopComb.EquivariantThom.idemFun_pull_baseFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemFun_pull_baseFst

#check @TopComb.EquivariantThom.IndexDatum.tensor
/--
info: 'TopComb.EquivariantThom.IndexDatum.tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexDatum.tensor

#check @TopComb.EquivariantThom.IsIndex.tensor
/--
info: 'TopComb.EquivariantThom.IsIndex.tensor'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex.tensor

#check @TopComb.EquivariantThom.prodMap
/--
info: 'TopComb.EquivariantThom.prodMap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.prodMap

#check @TopComb.EquivariantThom.continuous_prodMap
/--
info: 'TopComb.EquivariantThom.continuous_prodMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_prodMap

#check @TopComb.EquivariantThom.IndexDatum.pull
/--
info: 'TopComb.EquivariantThom.IndexDatum.pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IndexDatum.pull

#check @TopComb.EquivariantThom.IsIndex.pull
/--
info: 'TopComb.EquivariantThom.IsIndex.pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex.pull

#check @TopComb.Quantization.norm_integral_clm_apply_le
/--
info: 'TopComb.Quantization.norm_integral_clm_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.norm_integral_clm_apply_le

#check @TopComb.Quantization.eq_zero_of_integral_pairs
/--
info: 'TopComb.Quantization.eq_zero_of_integral_pairs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.eq_zero_of_integral_pairs

#check @TopComb.Quantization.fibreIntegral_smul
/--
info: 'TopComb.Quantization.fibreIntegral_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.fibreIntegral_smul

#check @TopComb.Quantization.linear_fibreIntegral
/--
info: 'TopComb.Quantization.linear_fibreIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.linear_fibreIntegral

#check @TopComb.Quantization.KernelNull.norm
/--
info: 'TopComb.Quantization.KernelNull.norm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.KernelNull.norm

#check @TopComb.EquivariantThom.compareFun
/--
info: 'TopComb.EquivariantThom.compareFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.compareFun

#check @TopComb.EquivariantThom.continuous_compare
/--
info: 'TopComb.EquivariantThom.continuous_compare'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_compare

#check @TopComb.EquivariantThom.continuous_compare_fibre
/--
info: 'TopComb.EquivariantThom.continuous_compare_fibre'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_compare_fibre

#check @TopComb.EquivariantThom.compareFun_naturality
/--
info: 'TopComb.EquivariantThom.compareFun_naturality'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.compareFun_naturality

#check @TopComb.EquivariantThom.compareHom
/--
info: 'TopComb.EquivariantThom.compareHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.compareHom

#check @TopComb.EquivariantThom.ambientFun_compareHom
/--
info: 'TopComb.EquivariantThom.ambientFun_compareHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ambientFun_compareHom

#check @TopComb.EquivariantThom.homOp_compareFun_apply
/--
info: 'TopComb.EquivariantThom.homOp_compareFun_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.homOp_compareFun_apply

#check @TopComb.EquivariantThom.endDet_compareHom_ne_zero
/--
info: 'TopComb.EquivariantThom.endDet_compareHom_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.endDet_compareHom_ne_zero

#check @TopComb.EquivariantThom.exists_bound_kernelFun
/--
info: 'TopComb.EquivariantThom.exists_bound_kernelFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_bound_kernelFun

#check @TopComb.EquivariantThom.IsIndex.eventually_nonempty_iso
/--
info: 'TopComb.EquivariantThom.IsIndex.eventually_nonempty_iso'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.IsIndex.eventually_nonempty_iso

#check @TopComb.EquivariantThom.polyDim_add_le
/--
info: 'TopComb.EquivariantThom.polyDim_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.polyDim_add_le

#check @TopComb.EquivariantThom.eventually_polyDim_sub_le
/--
info: 'TopComb.EquivariantThom.eventually_polyDim_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.eventually_polyDim_sub_le

#check @TopComb.EquivariantThom.kernelNull_line
/--
info: 'TopComb.EquivariantThom.kernelNull_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.kernelNull_line

#check @TopComb.EquivariantThom.square_of_squares
/--
info: 'TopComb.EquivariantThom.square_of_squares' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.square_of_squares

#check @TopComb.EquivariantThom.lineShift
/--
info: 'TopComb.EquivariantThom.lineShift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineShift

#check @TopComb.EquivariantThom.lineShift_comp
/--
info: 'TopComb.EquivariantThom.lineShift_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineShift_comp

#check @TopComb.EquivariantThom.lineShift_self
/--
info: 'TopComb.EquivariantThom.lineShift_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineShift_self

#check @TopComb.EquivariantThom.lineShift_of_eq_smul
/--
info: 'TopComb.EquivariantThom.lineShift_of_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineShift_of_eq_smul

#check @TopComb.EquivariantThom.actionHom_lineShift
/--
info: 'TopComb.EquivariantThom.actionHom_lineShift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_lineShift

#check @TopComb.EquivariantThom.continuous_lineShift
/--
info: 'TopComb.EquivariantThom.continuous_lineShift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineShift

#check @TopComb.EquivariantThom.tensorFun_smul_smul
/--
info: 'TopComb.EquivariantThom.tensorFun_smul_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.tensorFun_smul_smul

#check @TopComb.EquivariantThom.tensorFun_add_left
/--
info: 'TopComb.EquivariantThom.tensorFun_add_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.tensorFun_add_left

#check @TopComb.EquivariantThom.tensorFun_zero_left
/--
info: 'TopComb.EquivariantThom.tensorFun_zero_left'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.tensorFun_zero_left

#check @TopComb.EquivariantThom.wedgeMap
/--
info: 'TopComb.EquivariantThom.wedgeMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeMap

#check @TopComb.EquivariantThom.contractMap
/--
info: 'TopComb.EquivariantThom.contractMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.contractMap

#check @TopComb.EquivariantThom.wedgeMap_smul
/--
info: 'TopComb.EquivariantThom.wedgeMap_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeMap_smul

#check @TopComb.EquivariantThom.contractMap_smul
/--
info: 'TopComb.EquivariantThom.contractMap_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.contractMap_smul

#check @TopComb.EquivariantThom.continuous_wedgeMap
/--
info: 'TopComb.EquivariantThom.continuous_wedgeMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_wedgeMap

#check @TopComb.EquivariantThom.continuous_contractMap
/--
info: 'TopComb.EquivariantThom.continuous_contractMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_contractMap

#check @TopComb.EquivariantThom.wedgeMap_comp
/--
info: 'TopComb.EquivariantThom.wedgeMap_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeMap_comp

#check @TopComb.EquivariantThom.wedgeMap_comp_contractMap_zero
/--
info: 'TopComb.EquivariantThom.wedgeMap_comp_contractMap_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeMap_comp_contractMap_zero

#check @TopComb.EquivariantThom.contractMap_comp_wedgeMap_add
/--
info: 'TopComb.EquivariantThom.contractMap_comp_wedgeMap_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.contractMap_comp_wedgeMap_add

#check @TopComb.EquivariantThom.wedgeMap_finrank
/--
info: 'TopComb.EquivariantThom.wedgeMap_finrank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeMap_finrank

#check @TopComb.EquivariantThom.actionMap
/--
info: 'TopComb.EquivariantThom.actionMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionMap

#check @TopComb.EquivariantThom.actionHom_power
/--
info: 'TopComb.EquivariantThom.actionHom_power'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_power

#check @TopComb.EquivariantThom.actionMap_wedgeMap
/--
info: 'TopComb.EquivariantThom.actionMap_wedgeMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionMap_wedgeMap

#check @TopComb.EquivariantThom.actionMap_contractMap
/--
info: 'TopComb.EquivariantThom.actionMap_contractMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionMap_contractMap

#check @TopComb.EquivariantThom.wedgeHom
/--
info: 'TopComb.EquivariantThom.wedgeHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeHom

#check @TopComb.EquivariantThom.contractHom
/--
info: 'TopComb.EquivariantThom.contractHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.contractHom

#check @TopComb.EquivariantThom.actionHom_wedgeHom
/--
info: 'TopComb.EquivariantThom.actionHom_wedgeHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_wedgeHom

#check @TopComb.EquivariantThom.actionHom_contractHom
/--
info: 'TopComb.EquivariantThom.actionHom_contractHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_contractHom

#check @TopComb.EquivariantThom.wedgeHom_smul
/--
info: 'TopComb.EquivariantThom.wedgeHom_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeHom_smul

#check @TopComb.EquivariantThom.contractHom_smul
/--
info: 'TopComb.EquivariantThom.contractHom_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.contractHom_smul

#check @TopComb.EquivariantThom.continuous_wedgeHom
/--
info: 'TopComb.EquivariantThom.continuous_wedgeHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_wedgeHom

#check @TopComb.EquivariantThom.continuous_contractHom
/--
info: 'TopComb.EquivariantThom.continuous_contractHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_contractHom

#check @TopComb.EquivariantThom.wedgeHom_comp
/--
info: 'TopComb.EquivariantThom.wedgeHom_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeHom_comp

#check @TopComb.EquivariantThom.wedgeHom_comp_contractHom_zero
/--
info: 'TopComb.EquivariantThom.wedgeHom_comp_contractHom_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeHom_comp_contractHom_zero

#check @TopComb.EquivariantThom.contractHom_comp_wedgeHom_add
/--
info: 'TopComb.EquivariantThom.contractHom_comp_wedgeHom_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.contractHom_comp_wedgeHom_add

#check @TopComb.EquivariantThom.wedgeHom_finrank
/--
info: 'TopComb.EquivariantThom.wedgeHom_finrank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.wedgeHom_finrank

#check @TopComb.EquivariantThom.koszulFun
/--
info: 'TopComb.EquivariantThom.koszulFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulFun

#check @TopComb.EquivariantThom.koszulInv
/--
info: 'TopComb.EquivariantThom.koszulInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulInv

#check @TopComb.EquivariantThom.koszulFun_congr
/--
info: 'TopComb.EquivariantThom.koszulFun_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulFun_congr

#check @TopComb.EquivariantThom.koszulInv_congr
/--
info: 'TopComb.EquivariantThom.koszulInv_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulInv_congr

#check @TopComb.EquivariantThom.koszulFun_comp
/--
info: 'TopComb.EquivariantThom.koszulFun_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulFun_comp

#check @TopComb.EquivariantThom.koszulFun_finrank
/--
info: 'TopComb.EquivariantThom.koszulFun_finrank'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulFun_finrank

#check @TopComb.EquivariantThom.koszulFun_comp_koszulInv
/--
info: 'TopComb.EquivariantThom.koszulFun_comp_koszulInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulFun_comp_koszulInv

#check @TopComb.EquivariantThom.koszulInv_comp_koszulFun_add
/--
info: 'TopComb.EquivariantThom.koszulInv_comp_koszulFun_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulInv_comp_koszulFun_add

#check @TopComb.EquivariantThom.idem_comp_koszulFun
/--
info: 'TopComb.EquivariantThom.idem_comp_koszulFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idem_comp_koszulFun

#check @TopComb.EquivariantThom.koszulFun_comp_idem
/--
info: 'TopComb.EquivariantThom.koszulFun_comp_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulFun_comp_idem

#check @TopComb.EquivariantThom.idem_comp_koszulInv
/--
info: 'TopComb.EquivariantThom.idem_comp_koszulInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idem_comp_koszulInv

#check @TopComb.EquivariantThom.koszulInv_comp_idem
/--
info: 'TopComb.EquivariantThom.koszulInv_comp_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulInv_comp_idem

#check @TopComb.EquivariantThom.koszulBundle
/--
info: 'TopComb.EquivariantThom.koszulBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.koszulBundle

#check @TopComb.EquivariantThom.idemFun_koszulBundle
/--
info: 'TopComb.EquivariantThom.idemFun_koszulBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idemFun_koszulBundle

#check @TopComb.EquivariantThom.exists_hom_of_sphere
/--
info: 'TopComb.EquivariantThom.exists_hom_of_sphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_hom_of_sphere

#check @TopComb.EquivariantThom.exists_koszulHom
/--
info: 'TopComb.EquivariantThom.exists_koszulHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_koszulHom

#check @TopComb.EquivariantThom.exists_koszulInv
/--
info: 'TopComb.EquivariantThom.exists_koszulInv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_koszulInv

#check @TopComb.EquivariantThom.sum_koszulBundle
/--
info: 'TopComb.EquivariantThom.sum_koszulBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.sum_koszulBundle

#check @TopComb.EquivariantThom.square_of_invariant
/--
info: 'TopComb.EquivariantThom.square_of_invariant' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.square_of_invariant

#check @TopComb.EquivariantThom.square_of_coinvariant
/--
info: 'TopComb.EquivariantThom.square_of_coinvariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.square_of_coinvariant

#check @TopComb.EquivariantThom.repMat_mul_matrix
/--
info: 'TopComb.EquivariantThom.repMat_mul_matrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repMat_mul_matrix

#check @TopComb.EquivariantThom.repMat_one_matrix
/--
info: 'TopComb.EquivariantThom.repMat_one_matrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repMat_one_matrix

#check @TopComb.EquivariantThom.scalarRep
/--
info: 'TopComb.EquivariantThom.scalarRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.scalarRep

#check @TopComb.EquivariantThom.dualRep
/--
info: 'TopComb.EquivariantThom.dualRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.dualRep

#check @TopComb.EquivariantThom.actionHom_scalarRep_evalAt
/--
info: 'TopComb.EquivariantThom.actionHom_scalarRep_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_scalarRep_evalAt

#check @TopComb.EquivariantThom.coeffAt_actionHom_scalarRep
/--
info: 'TopComb.EquivariantThom.coeffAt_actionHom_scalarRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.coeffAt_actionHom_scalarRep

#check @TopComb.EquivariantThom.lineVec
/--
info: 'TopComb.EquivariantThom.lineVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineVec

#check @TopComb.EquivariantThom.lineForm
/--
info: 'TopComb.EquivariantThom.lineForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineForm

#check @TopComb.EquivariantThom.lineMap
/--
info: 'TopComb.EquivariantThom.lineMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineMap

#check @TopComb.EquivariantThom.lineMap_apply
/--
info: 'TopComb.EquivariantThom.lineMap_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineMap_apply

#check @TopComb.EquivariantThom.lineForm_apply
/--
info: 'TopComb.EquivariantThom.lineForm_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineForm_apply

#check @TopComb.EquivariantThom.continuous_lineVec
/--
info: 'TopComb.EquivariantThom.continuous_lineVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineVec

#check @TopComb.EquivariantThom.continuous_lineMap
/--
info: 'TopComb.EquivariantThom.continuous_lineMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineMap

#check @TopComb.EquivariantThom.continuous_lineForm
/--
info: 'TopComb.EquivariantThom.continuous_lineForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineForm

#check @TopComb.EquivariantThom.lineForm_lineVec
/--
info: 'TopComb.EquivariantThom.lineForm_lineVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineForm_lineVec

#check @TopComb.EquivariantThom.lineForm_comp_lineMap
/--
info: 'TopComb.EquivariantThom.lineForm_comp_lineMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineForm_comp_lineMap

#check @TopComb.EquivariantThom.lineOp
/--
info: 'TopComb.EquivariantThom.lineOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineOp

#check @TopComb.EquivariantThom.lineOp_comp
/--
info: 'TopComb.EquivariantThom.lineOp_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineOp_comp

#check @TopComb.EquivariantThom.lineOp_comp_self
/--
info: 'TopComb.EquivariantThom.lineOp_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineOp_comp_self

#check @TopComb.EquivariantThom.continuous_lineOp
/--
info: 'TopComb.EquivariantThom.continuous_lineOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineOp

#check @TopComb.EquivariantThom.coordMonomial_of_eq_smul
/--
info: 'TopComb.EquivariantThom.coordMonomial_of_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.coordMonomial_of_eq_smul

#check @TopComb.EquivariantThom.lineVec_of_eq_smul
/--
info: 'TopComb.EquivariantThom.lineVec_of_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineVec_of_eq_smul

#check @TopComb.EquivariantThom.lineForm_of_eq_smul
/--
info: 'TopComb.EquivariantThom.lineForm_of_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineForm_of_eq_smul

#check @TopComb.EquivariantThom.lineOp_of_eq_smul
/--
info: 'TopComb.EquivariantThom.lineOp_of_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineOp_of_eq_smul

#check @TopComb.EquivariantThom.lineIdem
/--
info: 'TopComb.EquivariantThom.lineIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineIdem

#check @TopComb.EquivariantThom.lineIdem_mk
/--
info: 'TopComb.EquivariantThom.lineIdem_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineIdem_mk

#check @TopComb.EquivariantThom.continuous_lineIdem
/--
info: 'TopComb.EquivariantThom.continuous_lineIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineIdem

#check @TopComb.EquivariantThom.lineIdem_comp_self
/--
info: 'TopComb.EquivariantThom.lineIdem_comp_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineIdem_comp_self

#check @TopComb.EquivariantThom.lineMap_actionHom
/--
info: 'TopComb.EquivariantThom.lineMap_actionHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineMap_actionHom

#check @TopComb.EquivariantThom.actionHom_lineForm
/--
info: 'TopComb.EquivariantThom.actionHom_lineForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_lineForm

#check @TopComb.EquivariantThom.actionHom_lineOp
/--
info: 'TopComb.EquivariantThom.actionHom_lineOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_lineOp

#check @TopComb.EquivariantThom.actionHom_lineIdem
/--
info: 'TopComb.EquivariantThom.actionHom_lineIdem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_lineIdem

#check @TopComb.EquivariantThom.LinePresentation
/--
info: 'TopComb.EquivariantThom.LinePresentation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.LinePresentation

#check @TopComb.EquivariantThom.linePresentation
/--
info: 'TopComb.EquivariantThom.linePresentation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.linePresentation

#check @TopComb.EquivariantThom.lineBundle
/--
info: 'TopComb.EquivariantThom.lineBundle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineBundle

#check @TopComb.EquivariantThom.lineIncl
/--
info: 'TopComb.EquivariantThom.lineIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineIncl

#check @TopComb.EquivariantThom.lineProj
/--
info: 'TopComb.EquivariantThom.lineProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineProj

#check @TopComb.EquivariantThom.continuous_lineIncl
/--
info: 'TopComb.EquivariantThom.continuous_lineIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineIncl

#check @TopComb.EquivariantThom.continuous_lineProj
/--
info: 'TopComb.EquivariantThom.continuous_lineProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_lineProj

#check @TopComb.EquivariantThom.lineIncl_comp_lineProj
/--
info: 'TopComb.EquivariantThom.lineIncl_comp_lineProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineIncl_comp_lineProj

#check @TopComb.EquivariantThom.lineProj_comp_lineIncl
/--
info: 'TopComb.EquivariantThom.lineProj_comp_lineIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineProj_comp_lineIncl

#check @TopComb.EquivariantThom.idem_comp_lineIncl
/--
info: 'TopComb.EquivariantThom.idem_comp_lineIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idem_comp_lineIncl

#check @TopComb.EquivariantThom.lineProj_comp_idem
/--
info: 'TopComb.EquivariantThom.lineProj_comp_idem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineProj_comp_idem

#check @TopComb.EquivariantThom.lineIncl_comp_lineOp
/--
info: 'TopComb.EquivariantThom.lineIncl_comp_lineOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineIncl_comp_lineOp

#check @TopComb.EquivariantThom.lineOp_comp_lineProj
/--
info: 'TopComb.EquivariantThom.lineOp_comp_lineProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineOp_comp_lineProj

#check @TopComb.EquivariantThom.actionHom_lineIncl
/--
info: 'TopComb.EquivariantThom.actionHom_lineIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_lineIncl

#check @TopComb.EquivariantThom.actionHom_lineProj
/--
info: 'TopComb.EquivariantThom.actionHom_lineProj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.actionHom_lineProj

#check @TopComb.EquivariantThom.baseSnd
/--
info: 'TopComb.EquivariantThom.baseSnd' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.baseSnd

#check @TopComb.EquivariantThom.continuous_baseSnd
/--
info: 'TopComb.EquivariantThom.continuous_baseSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_baseSnd

#check @TopComb.EquivariantThom.line_integrand
/--
info: 'TopComb.EquivariantThom.line_integrand'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.line_integrand

#check @TopComb.EquivariantThom.line_integral
/--
info: 'TopComb.EquivariantThom.line_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.line_integral

#check @TopComb.EquivariantThom.lineDatum
/--
info: 'TopComb.EquivariantThom.lineDatum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lineDatum

#check @TopComb.EquivariantThom.line_kernel
/--
info: 'TopComb.EquivariantThom.line_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.line_kernel

#check @TopComb.EquivariantThom.line_diagonal
/--
info: 'TopComb.EquivariantThom.line_diagonal'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.line_diagonal

#check @TopComb.EquivariantThom.isIndex_line
/--
info: 'TopComb.EquivariantThom.isIndex_line'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isIndex_line

#check @TopComb.Quantization.integral_norm_le_of_functional
/--
info: 'TopComb.Quantization.integral_norm_le_of_functional'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_norm_le_of_functional

#check @TopComb.Quantization.integral_norm_entry_le
/--
info: 'TopComb.Quantization.integral_norm_entry_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_norm_entry_le

#check @TopComb.Quantization.evalAt
/--
info: 'TopComb.Quantization.evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.evalAt

#check @TopComb.Quantization.coeffAt
/--
info: 'TopComb.Quantization.coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.coeffAt

#check @TopComb.Quantization.evalAt_apply
/--
info: 'TopComb.Quantization.evalAt_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.evalAt_apply

#check @TopComb.Quantization.coeffAt_apply
/--
info: 'TopComb.Quantization.coeffAt_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.coeffAt_apply

#check @TopComb.Quantization.continuous_evalAt
/--
info: 'TopComb.Quantization.continuous_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_evalAt

#check @TopComb.Quantization.continuous_coeffAt
/--
info: 'TopComb.Quantization.continuous_coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_coeffAt

#check @TopComb.Quantization.coeffPoly_eq_integral
/--
info: 'TopComb.Quantization.coeffPoly_eq_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.coeffPoly_eq_integral

#check @TopComb.Quantization.evalAt_comp_coeffAt
/--
info: 'TopComb.Quantization.evalAt_comp_coeffAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.evalAt_comp_coeffAt

#check @TopComb.Quantization.continuous_coeffAt_comp_evalAt
/--
info: 'TopComb.Quantization.continuous_coeffAt_comp_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_coeffAt_comp_evalAt

#check @TopComb.Quantization.integral_coeffAt_comp_evalAt
/--
info: 'TopComb.Quantization.integral_coeffAt_comp_evalAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_coeffAt_comp_evalAt

#check @TopComb.Quantization.integral_kernel_sub_apply
/--
info: 'TopComb.Quantization.integral_kernel_sub_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_kernel_sub_apply

#check @TopComb.Quantization.fibreIntegral_linear
/--
info: 'TopComb.Quantization.fibreIntegral_linear'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.fibreIntegral_linear

#check @TopComb.EquivariantThom.integral_norm_linearForm_le
/--
info: 'TopComb.EquivariantThom.integral_norm_linearForm_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.integral_norm_linearForm_le

#check @TopComb.EquivariantThom.lambda_mem_eulerSubmonoid
/--
info: 'TopComb.EquivariantThom.lambda_mem_eulerSubmonoid'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.lambda_mem_eulerSubmonoid

#check @TopComb.EquivariantThom.repDegreeK
/--
info: 'TopComb.EquivariantThom.repDegreeK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repDegreeK

#check @TopComb.EquivariantThom.repDegreeKMap
/--
info: 'TopComb.EquivariantThom.repDegreeKMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repDegreeKMap

#check @TopComb.EquivariantThom.repIntegralK
/--
info: 'TopComb.EquivariantThom.repIntegralK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repIntegralK

#check @TopComb.EquivariantThom.repIntegralKMap
/--
info: 'TopComb.EquivariantThom.repIntegralKMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repIntegralKMap

#check @TopComb.EquivariantThom.repDegreeKBott
/--
info: 'TopComb.EquivariantThom.repDegreeKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repDegreeKBott

#check @TopComb.EquivariantThom.repIntegralKBott
/--
info: 'TopComb.EquivariantThom.repIntegralKBott'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repIntegralKBott

#check @TopComb.EquivariantThom.isCompactT2_quotSpace_sub
/--
info: 'TopComb.EquivariantThom.isCompactT2_quotSpace_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCompactT2_quotSpace_sub

#check @TopComb.EquivariantThom.repDegreeKBoundary
/--
info: 'TopComb.EquivariantThom.repDegreeKBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repDegreeKBoundary

#check @TopComb.EquivariantThom.repIntegralKBoundary
/--
info: 'TopComb.EquivariantThom.repIntegralKBoundary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repIntegralKBoundary

#check @TopComb.EquivariantThom.degreeKThom
/--
info: 'TopComb.EquivariantThom.degreeKThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.degreeKThom

#check @TopComb.EquivariantThom.subThom
/--
info: 'TopComb.EquivariantThom.subThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.subThom

#check @TopComb.EquivariantThom.repDegreeKBott_degreeKThom
/--
info: 'TopComb.EquivariantThom.repDegreeKBott_degreeKThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repDegreeKBott_degreeKThom

#check @TopComb.EquivariantThom.repDegreeKBoundary_degreeKThom
/--
info: 'TopComb.EquivariantThom.repDegreeKBoundary_degreeKThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repDegreeKBoundary_degreeKThom

#check @TopComb.EquivariantThom.integralKThom
/--
info: 'TopComb.EquivariantThom.integralKThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.integralKThom

#check @TopComb.EquivariantThom.integralSubThom
/--
info: 'TopComb.EquivariantThom.integralSubThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.integralSubThom

#check @TopComb.EquivariantThom.repIntegralKBott_integralKThom
/--
info: 'TopComb.EquivariantThom.repIntegralKBott_integralKThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repIntegralKBott_integralKThom

#check @TopComb.EquivariantThom.repIntegralKBoundary_integralKThom
/--
info: 'TopComb.EquivariantThom.repIntegralKBoundary_integralKThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repIntegralKBoundary_integralKThom

#check @TopComb.EquivariantThom.integralKThom_natural
/--
info: 'TopComb.EquivariantThom.integralKThom_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.integralKThom_natural

#check @TopComb.EquivariantThom.spaceThom
/--
info: 'TopComb.EquivariantThom.spaceThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.spaceThom

#check @TopComb.EquivariantThom.pull_spaceThom
/--
info: 'TopComb.EquivariantThom.pull_spaceThom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_spaceThom

#check @TopComb.Quantization.constSmul
/--
info: 'TopComb.Quantization.constSmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.constSmul

#check @TopComb.Quantization.constSmul_apply
/--
info: 'TopComb.Quantization.constSmul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.constSmul_apply

#check @TopComb.Quantization.integralSmul
/--
info: 'TopComb.Quantization.integralSmul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integralSmul

#check @TopComb.Quantization.integralSmul_apply
/--
info: 'TopComb.Quantization.integralSmul_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integralSmul_apply

#check @TopComb.Quantization.evalPoly
/--
info: 'TopComb.Quantization.evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.evalPoly

#check @TopComb.Quantization.coeffPoly
/--
info: 'TopComb.Quantization.coeffPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.coeffPoly

#check @TopComb.Quantization.evalPoly_apply
/--
info: 'TopComb.Quantization.evalPoly_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.evalPoly_apply

#check @TopComb.Quantization.coeffPoly_apply
/--
info: 'TopComb.Quantization.coeffPoly_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.coeffPoly_apply

#check @TopComb.Quantization.coeffPoly_comp_evalPoly
/--
info: 'TopComb.Quantization.coeffPoly_comp_evalPoly'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.coeffPoly_comp_evalPoly

#check @TopComb.Quantization.evalPoly_coeffPoly_apply
/--
info: 'TopComb.Quantization.evalPoly_coeffPoly_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.evalPoly_coeffPoly_apply

#check @TopComb.Quantization.norm_integral_kernel_smul_le
/--
info: 'TopComb.Quantization.norm_integral_kernel_smul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.norm_integral_kernel_smul_le

#check @TopComb.Quantization.norm_evalPoly_comp_coeffPoly_le
/--
info: 'TopComb.Quantization.norm_evalPoly_comp_coeffPoly_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.norm_evalPoly_comp_coeffPoly_le

#check @TopComb.Quantization.mulOp
/--
info: 'TopComb.Quantization.mulOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.mulOp

#check @TopComb.Quantization.mulOp_apply
/--
info: 'TopComb.Quantization.mulOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.mulOp_apply

#check @TopComb.Quantization.norm_mulOp_le
/--
info: 'TopComb.Quantization.norm_mulOp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.norm_mulOp_le

#check @TopComb.Quantization.mulOp_mul
/--
info: 'TopComb.Quantization.mulOp_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.mulOp_mul

#check @TopComb.Quantization.continuous_mulOp
/--
info: 'TopComb.Quantization.continuous_mulOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_mulOp

#check @TopComb.Quantization.familyOp
/--
info: 'TopComb.Quantization.familyOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.familyOp

#check @TopComb.Quantization.familyOp_apply
/--
info: 'TopComb.Quantization.familyOp_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.familyOp_apply

#check @TopComb.Quantization.continuous_familyOp
/--
info: 'TopComb.Quantization.continuous_familyOp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_familyOp

#check @TopComb.Quantization.norm_familyOp_le
/--
info: 'TopComb.Quantization.norm_familyOp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.norm_familyOp_le

#check @TopComb.Quantization.eventually_norm_commutator_le
/--
info: 'TopComb.Quantization.eventually_norm_commutator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.eventually_norm_commutator_le

#check @TopComb.EquivariantThom.ExtRep
/--
info: 'TopComb.EquivariantThom.ExtRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep

#check @TopComb.EquivariantThom.ExtRep.fst
/--
info: 'TopComb.EquivariantThom.ExtRep.fst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.fst

#check @TopComb.EquivariantThom.ExtRep.snd
/--
info: 'TopComb.EquivariantThom.ExtRep.snd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.snd

#check @TopComb.EquivariantThom.ExtRep.mk
/--
info: 'TopComb.EquivariantThom.ExtRep.mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.mk

#check @TopComb.EquivariantThom.ExtRep.fst_mk
/--
info: 'TopComb.EquivariantThom.ExtRep.fst_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.fst_mk

#check @TopComb.EquivariantThom.ExtRep.snd_mk
/--
info: 'TopComb.EquivariantThom.ExtRep.snd_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.snd_mk

#check @TopComb.EquivariantThom.ExtRep.ext
/--
info: 'TopComb.EquivariantThom.ExtRep.ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.ext

#check @TopComb.EquivariantThom.ExtRep.inner_eq
/--
info: 'TopComb.EquivariantThom.ExtRep.inner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.inner_eq

#check @TopComb.EquivariantThom.ExtRep.norm_sq_eq
/--
info: 'TopComb.EquivariantThom.ExtRep.norm_sq_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.norm_sq_eq

#check @TopComb.EquivariantThom.ExtRep.fst_smul
/--
info: 'TopComb.EquivariantThom.ExtRep.fst_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.fst_smul

#check @TopComb.EquivariantThom.ExtRep.snd_smul
/--
info: 'TopComb.EquivariantThom.ExtRep.snd_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.ExtRep.snd_smul

#check @TopComb.EquivariantThom.chartFun
/--
info: 'TopComb.EquivariantThom.chartFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chartFun

#check @TopComb.EquivariantThom.chartFun_of_eq
/--
info: 'TopComb.EquivariantThom.chartFun_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chartFun_of_eq

#check @TopComb.EquivariantThom.chartFun_of_ne
/--
info: 'TopComb.EquivariantThom.chartFun_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chartFun_of_ne

#check @TopComb.EquivariantThom.chartFun_eq_infty_iff
/--
info: 'TopComb.EquivariantThom.chartFun_eq_infty_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chartFun_eq_infty_iff

#check @TopComb.EquivariantThom.norm_fst_of_snd_eq
/--
info: 'TopComb.EquivariantThom.norm_fst_of_snd_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.norm_fst_of_snd_eq

#check @TopComb.EquivariantThom.continuous_chartFun
/--
info: 'TopComb.EquivariantThom.continuous_chartFun'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_chartFun

#check @TopComb.EquivariantThom.chartFun_eq_of_mk_eq
/--
info: 'TopComb.EquivariantThom.chartFun_eq_of_mk_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chartFun_eq_of_mk_eq

#check @TopComb.EquivariantThom.chart
/--
info: 'TopComb.EquivariantThom.chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chart

#check @TopComb.EquivariantThom.chart_mk
/--
info: 'TopComb.EquivariantThom.chart_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chart_mk

#check @TopComb.EquivariantThom.continuous_chart
/--
info: 'TopComb.EquivariantThom.continuous_chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_chart

#check @TopComb.EquivariantThom.horizon
/--
info: 'TopComb.EquivariantThom.horizon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.horizon

#check @TopComb.EquivariantThom.mk_mem_horizon
/--
info: 'TopComb.EquivariantThom.mk_mem_horizon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.mk_mem_horizon

#check @TopComb.EquivariantThom.affinePoint
/--
info: 'TopComb.EquivariantThom.affinePoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.affinePoint

#check @TopComb.EquivariantThom.chart_affinePoint
/--
info: 'TopComb.EquivariantThom.chart_affinePoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chart_affinePoint

#check @TopComb.EquivariantThom.eq_of_chart_eq
/--
info: 'TopComb.EquivariantThom.eq_of_chart_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.eq_of_chart_eq

#check @TopComb.EquivariantThom.chart_smul
/--
info: 'TopComb.EquivariantThom.chart_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chart_smul

#check @TopComb.EquivariantThom.smul_affinePoint_zero
/--
info: 'TopComb.EquivariantThom.smul_affinePoint_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.smul_affinePoint_zero

#check @TopComb.CompactProbabilitySpace
/--
info: 'TopComb.CompactProbabilitySpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CompactProbabilitySpace

#check @TopComb.Quantization
/--
info: 'TopComb.Quantization'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization

#check @TopComb.Quantization.kernel
/--
info: 'TopComb.Quantization.kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.kernel

#check @TopComb.Quantization.continuous_kernel
/--
info: 'TopComb.Quantization.continuous_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_kernel

#check @TopComb.Quantization.continuous_kernel_right
/--
info: 'TopComb.Quantization.continuous_kernel_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.continuous_kernel_right

#check @TopComb.Quantization.integral_norm_kernel_le
/--
info: 'TopComb.Quantization.integral_norm_kernel_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_norm_kernel_le

#check @TopComb.Quantization.integrable_of_continuous
/--
info: 'TopComb.Quantization.integrable_of_continuous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integrable_of_continuous

#check @TopComb.Quantization.integral_kernel_mul_mon
/--
info: 'TopComb.Quantization.integral_kernel_mul_mon'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_kernel_mul_mon

#check @TopComb.Quantization.integral_dual_mul_kernel
/--
info: 'TopComb.Quantization.integral_dual_mul_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_dual_mul_kernel

#check @TopComb.Quantization.eventually_integral_kernel_mul_le
/--
info: 'TopComb.Quantization.eventually_integral_kernel_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.eventually_integral_kernel_mul_le

#check @TopComb.Quantization.Invariant
/--
info: 'TopComb.Quantization.Invariant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.Invariant

#check @TopComb.Quantization.integral_smul_action
/--
info: 'TopComb.Quantization.integral_smul_action'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.integral_smul_action

#check @TopComb.Quantization.kernel_inv_smul
/--
info: 'TopComb.Quantization.kernel_inv_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.kernel_inv_smul

#check @TopComb.Quantization.repMat
/--
info: 'TopComb.Quantization.repMat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.repMat

#check @TopComb.Quantization.mon_inv_smul
/--
info: 'TopComb.Quantization.mon_inv_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.mon_inv_smul

#check @TopComb.Quantization.dual_smul
/--
info: 'TopComb.Quantization.dual_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.dual_smul

#check @TopComb.Quantization.repMat_mul
/--
info: 'TopComb.Quantization.repMat_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.repMat_mul

#check @TopComb.Quantization.repMat_one
/--
info: 'TopComb.Quantization.repMat_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.repMat_one

#check @TopComb.Quantization.sum_mon_smul_repMat
/--
info: 'TopComb.Quantization.sum_mon_smul_repMat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.sum_mon_smul_repMat

#check @TopComb.Quantization.sum_repMat_self
/--
info: 'TopComb.Quantization.sum_repMat_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Quantization.sum_repMat_self

#check @TopComb.EquivariantThom.repQuot
/--
info: 'TopComb.EquivariantThom.repQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repQuot

#check @TopComb.EquivariantThom.continuous_repQuot
/--
info: 'TopComb.EquivariantThom.continuous_repQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_repQuot

#check @TopComb.EquivariantThom.inftyIncl
/--
info: 'TopComb.EquivariantThom.inftyIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.inftyIncl

#check @TopComb.EquivariantThom.continuous_inftyIncl
/--
info: 'TopComb.EquivariantThom.continuous_inftyIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_inftyIncl

#check @TopComb.EquivariantThom.repProd
/--
info: 'TopComb.EquivariantThom.repProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repProd

#check @TopComb.EquivariantThom.liftSphere
/--
info: 'TopComb.EquivariantThom.liftSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.liftSphere

#check @TopComb.EquivariantThom.repWedgeSet
/--
info: 'TopComb.EquivariantThom.repWedgeSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repWedgeSet

#check @TopComb.EquivariantThom.repWedge
/--
info: 'TopComb.EquivariantThom.repWedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repWedge

#check @TopComb.EquivariantThom.repSphereIn
/--
info: 'TopComb.EquivariantThom.repSphereIn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repSphereIn

#check @TopComb.EquivariantThom.repWedgeFst
/--
info: 'TopComb.EquivariantThom.repWedgeFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repWedgeFst

#check @TopComb.EquivariantThom.repSpaceIn
/--
info: 'TopComb.EquivariantThom.repSpaceIn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repSpaceIn

#check @TopComb.EquivariantThom.repWedgeIncl
/--
info: 'TopComb.EquivariantThom.repWedgeIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repWedgeIncl

#check @TopComb.EquivariantThom.repQuotHom
/--
info: 'TopComb.EquivariantThom.repQuotHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repQuotHom

#check @TopComb.EquivariantThom.repProdSnd
/--
info: 'TopComb.EquivariantThom.repProdSnd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repProdSnd

#check @TopComb.EquivariantThom.repProdFst
/--
info: 'TopComb.EquivariantThom.repProdFst'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repProdFst

#check @TopComb.EquivariantThom.isCompactT2_repSuspension
/--
info: 'TopComb.EquivariantThom.isCompactT2_repSuspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCompactT2_repSuspension

#check @TopComb.EquivariantThom.isCompactT2_repProd
/--
info: 'TopComb.EquivariantThom.isCompactT2_repProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCompactT2_repProd

#check @TopComb.EquivariantThom.isClosed_repWedgeSet
/--
info: 'TopComb.EquivariantThom.isClosed_repWedgeSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isClosed_repWedgeSet

#check @TopComb.EquivariantThom.isCompactT2_repWedge
/--
info: 'TopComb.EquivariantThom.isCompactT2_repWedge'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCompactT2_repWedge

#check @TopComb.EquivariantThom.isCompactT2_liftSphere
/--
info: 'TopComb.EquivariantThom.isCompactT2_liftSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCompactT2_liftSphere

#check @TopComb.EquivariantThom.retractWedge_rep
/--
info: 'TopComb.EquivariantThom.retractWedge_rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.retractWedge_rep

#check @TopComb.EquivariantThom.pull_repQuot_injective
/--
info: 'TopComb.EquivariantThom.pull_repQuot_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_repQuot_injective

#check @TopComb.EquivariantThom.exists_pull_repQuot_eq
/--
info: 'TopComb.EquivariantThom.exists_pull_repQuot_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_pull_repQuot_eq

#check @TopComb.EquivariantThom.repExchange
/--
info: 'TopComb.EquivariantThom.repExchange'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repExchange

#check @TopComb.EquivariantThom.repExchange_one
/--
info: 'TopComb.EquivariantThom.repExchange_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repExchange_one

#check @TopComb.EquivariantThom.repExchange_neg_one
/--
info: 'TopComb.EquivariantThom.repExchange_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repExchange_neg_one

#check @TopComb.EquivariantThom.continuous_repExchange
/--
info: 'TopComb.EquivariantThom.continuous_repExchange'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_repExchange

#check @TopComb.EquivariantThom.exchangeRep
/--
info: 'TopComb.EquivariantThom.exchangeRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exchangeRep

#check @TopComb.EquivariantThom.exchangeRep_mk
/--
info: 'TopComb.EquivariantThom.exchangeRep_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exchangeRep_mk

#check @TopComb.EquivariantThom.homotopic_exchangeRep
/--
info: 'TopComb.EquivariantThom.homotopic_exchangeRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.homotopic_exchangeRep

#check @TopComb.SphereIntegrals.gauss
/--
info: 'TopComb.SphereIntegrals.gauss'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.gauss

#check @TopComb.SphereIntegrals.gauss_of_ne
/--
info: 'TopComb.SphereIntegrals.gauss_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.gauss_of_ne

#check @TopComb.SphereIntegrals.gauss_self
/--
info: 'TopComb.SphereIntegrals.gauss_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.gauss_self

#check @TopComb.SphereIntegrals.prod_gauss
/--
info: 'TopComb.SphereIntegrals.prod_gauss'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.prod_gauss

#check @TopComb.SphereIntegrals.radial
/--
info: 'TopComb.SphereIntegrals.radial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.radial

#check @TopComb.SphereIntegrals.integral_homogeneous
/--
info: 'TopComb.SphereIntegrals.integral_homogeneous'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.integral_homogeneous

#check @TopComb.SphereIntegrals.radial_eq
/--
info: 'TopComb.SphereIntegrals.radial_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.radial_eq

#check @TopComb.SphereIntegrals.radial_pos
/--
info: 'TopComb.SphereIntegrals.radial_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.radial_pos

#check @TopComb.SphereIntegrals.bimonomial
/--
info: 'TopComb.SphereIntegrals.bimonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.bimonomial

#check @TopComb.SphereIntegrals.continuous_bimonomial
/--
info: 'TopComb.SphereIntegrals.continuous_bimonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.continuous_bimonomial

#check @TopComb.SphereIntegrals.bimonomial_smul
/--
info: 'TopComb.SphereIntegrals.bimonomial_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.bimonomial_smul

#check @TopComb.SphereIntegrals.coordinates
/--
info: 'TopComb.SphereIntegrals.coordinates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.coordinates

#check @TopComb.SphereIntegrals.coordinates_apply
/--
info: 'TopComb.SphereIntegrals.coordinates_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.coordinates_apply

#check @TopComb.SphereIntegrals.exists_integral_gauss
/--
info: 'TopComb.SphereIntegrals.exists_integral_gauss'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.exists_integral_gauss

#check @TopComb.SphereIntegrals.integral_sphere_monomials
/--
info: 'TopComb.SphereIntegrals.integral_sphere_monomials'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereIntegrals.integral_sphere_monomials

#check @TopComb.UnitSphere.lineProjection
/--
info: 'TopComb.UnitSphere.lineProjection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.lineProjection

#check @TopComb.UnitSphere.lineProjection_apply
/--
info: 'TopComb.UnitSphere.lineProjection_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.lineProjection_apply

#check @TopComb.UnitSphere.inner_coe_self
/--
info: 'TopComb.UnitSphere.inner_coe_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.inner_coe_self

#check @TopComb.UnitSphere.lineProjection_eq_iff_smul
/--
info: 'TopComb.UnitSphere.lineProjection_eq_iff_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.lineProjection_eq_iff_smul

#check @TopComb.UnitSphere.norm_inner_le
/--
info: 'TopComb.UnitSphere.norm_inner_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.norm_inner_le

#check @TopComb.UnitSphere.lineProjection_eq_iff_inner
/--
info: 'TopComb.UnitSphere.lineProjection_eq_iff_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.lineProjection_eq_iff_inner

#check @TopComb.UnitSphere.continuous_lineProjection
/--
info: 'TopComb.UnitSphere.continuous_lineProjection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.continuous_lineProjection

#check @TopComb.UnitSphere.ProjSpace
/--
info: 'TopComb.UnitSphere.ProjSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace

#check @TopComb.UnitSphere.ProjSpace.mk
/--
info: 'TopComb.UnitSphere.ProjSpace.mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.mk

#check @TopComb.UnitSphere.ProjSpace.mk_eq_iff
/--
info: 'TopComb.UnitSphere.ProjSpace.mk_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.mk_eq_iff

#check @TopComb.UnitSphere.ProjSpace.isQuotientMap_mk
/--
info: 'TopComb.UnitSphere.ProjSpace.isQuotientMap_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.isQuotientMap_mk

#check @TopComb.UnitSphere.ProjSpace.continuous_mk
/--
info: 'TopComb.UnitSphere.ProjSpace.continuous_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.continuous_mk

#check @TopComb.UnitSphere.ProjSpace.mk_surjective
/--
info: 'TopComb.UnitSphere.ProjSpace.mk_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.mk_surjective

#check @TopComb.UnitSphere.ProjSpace.toOperator
/--
info: 'TopComb.UnitSphere.ProjSpace.toOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.toOperator

#check @TopComb.UnitSphere.ProjSpace.continuous_toOperator
/--
info: 'TopComb.UnitSphere.ProjSpace.continuous_toOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.continuous_toOperator

#check @TopComb.UnitSphere.ProjSpace.toOperator_injective
/--
info: 'TopComb.UnitSphere.ProjSpace.toOperator_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.toOperator_injective

#check @TopComb.UnitSphere.polyDim_le
/--
info: 'TopComb.UnitSphere.polyDim_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.polyDim_le

#check @TopComb.UnitSphere.tendsto_polyDim_mul_pow
/--
info: 'TopComb.UnitSphere.tendsto_polyDim_mul_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.tendsto_polyDim_mul_pow

#check @TopComb.UnitSphere.integral_inner_mul_inner
/--
info: 'TopComb.UnitSphere.integral_inner_mul_inner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.integral_inner_mul_inner

#check @TopComb.UnitSphere.continuous_inner_right
/--
info: 'TopComb.UnitSphere.continuous_inner_right'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.continuous_inner_right

#check @TopComb.UnitSphere.integral_norm_inner_pow
/--
info: 'TopComb.UnitSphere.integral_norm_inner_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.integral_norm_inner_pow

#check @TopComb.UnitSphere.integral_norm_kernel_le
/--
info: 'TopComb.UnitSphere.integral_norm_kernel_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.integral_norm_kernel_le

#check @TopComb.UnitSphere.Exponents
/--
info: 'TopComb.UnitSphere.Exponents'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.Exponents

#check @TopComb.UnitSphere.antiMonomial
/--
info: 'TopComb.UnitSphere.antiMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.antiMonomial

#check @TopComb.UnitSphere.dualMonomial
/--
info: 'TopComb.UnitSphere.dualMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.dualMonomial

#check @TopComb.UnitSphere.sum_antiMonomial
/--
info: 'TopComb.UnitSphere.sum_antiMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.sum_antiMonomial

#check @TopComb.UnitSphere.kernel_eq
/--
info: 'TopComb.UnitSphere.kernel_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.kernel_eq

#check @TopComb.UnitSphere.norm_smul_eq
/--
info: 'TopComb.UnitSphere.norm_smul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.norm_smul_eq

#check @TopComb.UnitSphere.unitary
/--
info: 'TopComb.UnitSphere.unitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.unitary

#check @TopComb.UnitSphere.inner_smul_smul
/--
info: 'TopComb.UnitSphere.inner_smul_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.inner_smul_smul

#check @TopComb.UnitSphere.coe_smul
/--
info: 'TopComb.UnitSphere.coe_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.coe_smul

#check @TopComb.UnitSphere.ProjSpace.mk_smul_congr
/--
info: 'TopComb.UnitSphere.ProjSpace.mk_smul_congr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.mk_smul_congr

#check @TopComb.UnitSphere.ProjSpace.smul_mk
/--
info: 'TopComb.UnitSphere.ProjSpace.smul_mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ProjSpace.smul_mk

#check @TopComb.EquivariantThom.constLine
/--
info: 'TopComb.EquivariantThom.constLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.constLine

#check @TopComb.EquivariantThom.continuous_constLine
/--
info: 'TopComb.EquivariantThom.continuous_constLine'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_constLine

#check @TopComb.EquivariantThom.triangle_incl
/--
info: 'TopComb.EquivariantThom.triangle_incl' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.triangle_incl

#check @TopComb.EquivariantThom.triangle_proj
/--
info: 'TopComb.EquivariantThom.triangle_proj' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.triangle_proj

#check @TopComb.EquivariantThom.nonempty_iso_line_const
/--
info: 'TopComb.EquivariantThom.nonempty_iso_line_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.nonempty_iso_line_const

#check @TopComb.EquivariantThom.projThomK
/--
info: 'TopComb.EquivariantThom.projThomK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.projThomK

#check @TopComb.EquivariantThom.pull_projThomK
/--
info: 'TopComb.EquivariantThom.pull_projThomK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_projThomK

#check @TopComb.EquivariantThom.pull_projThomK_eq_zero
/--
info: 'TopComb.EquivariantThom.pull_projThomK_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_projThomK_eq_zero

#check @TopComb.EquivariantThom.pull_projThomK_const
/--
info: 'TopComb.EquivariantThom.pull_projThomK_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_projThomK_const

#check @TopComb.EquivariantThom.indexK_projThomK
/--
info: 'TopComb.EquivariantThom.indexK_projThomK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.indexK_projThomK

#check @TopComb.EquivariantThom.chartHom
/--
info: 'TopComb.EquivariantThom.chartHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.chartHom

#check @TopComb.EquivariantThom.continuous_chartHom
/--
info: 'TopComb.EquivariantThom.continuous_chartHom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_chartHom

#check @TopComb.EquivariantThom.constInfty
/--
info: 'TopComb.EquivariantThom.constInfty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.constInfty

#check @TopComb.EquivariantThom.constZero
/--
info: 'TopComb.EquivariantThom.constZero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.constZero

#check @TopComb.EquivariantThom.exists_pull_chartHom_eq
/--
info: 'TopComb.EquivariantThom.exists_pull_chartHom_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_pull_chartHom_eq

#check @TopComb.EquivariantThom.exists_repBottK
/--
info: 'TopComb.EquivariantThom.exists_repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_repBottK

#check @TopComb.EquivariantThom.repBottK
/--
info: 'TopComb.EquivariantThom.repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repBottK

#check @TopComb.EquivariantThom.pull_chartHom_repBottK
/--
info: 'TopComb.EquivariantThom.pull_chartHom_repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_chartHom_repBottK

#check @TopComb.EquivariantThom.pull_infty_repBottK
/--
info: 'TopComb.EquivariantThom.pull_infty_repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_infty_repBottK

#check @TopComb.EquivariantThom.pull_origin_repBottK
/--
info: 'TopComb.EquivariantThom.pull_origin_repBottK'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_origin_repBottK

#check @TopComb.EquivariantThom.repThomClass
/--
info: 'TopComb.EquivariantThom.repThomClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.repThomClass

#check @TopComb.EquivariantThom.thomProd
/--
info: 'TopComb.EquivariantThom.thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomProd

#check @TopComb.EquivariantThom.thomProd_apply
/--
info: 'TopComb.EquivariantThom.thomProd_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomProd_apply

#check @TopComb.EquivariantThom.thomProd_mul
/--
info: 'TopComb.EquivariantThom.thomProd_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomProd_mul

#check @TopComb.EquivariantThom.pull_prodMap_repThomClass
/--
info: 'TopComb.EquivariantThom.pull_prodMap_repThomClass'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_prodMap_repThomClass

#check @TopComb.EquivariantThom.pull_prodMap_thomProd
/--
info: 'TopComb.EquivariantThom.pull_prodMap_thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_prodMap_thomProd

#check @TopComb.EquivariantThom.pull_inftyIncl_thomProd
/--
info: 'TopComb.EquivariantThom.pull_inftyIncl_thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_inftyIncl_thomProd

#check @TopComb.EquivariantThom.zeroIncl
/--
info: 'TopComb.EquivariantThom.zeroIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.zeroIncl

#check @TopComb.EquivariantThom.continuous_zeroIncl
/--
info: 'TopComb.EquivariantThom.continuous_zeroIncl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_zeroIncl

#check @TopComb.EquivariantThom.pull_zeroIncl_thomProd
/--
info: 'TopComb.EquivariantThom.pull_zeroIncl_thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_zeroIncl_thomProd

#check @TopComb.EquivariantThom.idChart
/--
info: 'TopComb.EquivariantThom.idChart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.idChart

#check @TopComb.EquivariantThom.continuous_idChart
/--
info: 'TopComb.EquivariantThom.continuous_idChart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_idChart

#check @TopComb.EquivariantThom.thomIndex
/--
info: 'TopComb.EquivariantThom.thomIndex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomIndex

#check @TopComb.EquivariantThom.thomIndex_mul
/--
info: 'TopComb.EquivariantThom.thomIndex_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomIndex_mul

#check @TopComb.EquivariantThom.thomIndex_pull
/--
info: 'TopComb.EquivariantThom.thomIndex_pull'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomIndex_pull

#check @TopComb.EquivariantThom.thomIndex_thomProd
/--
info: 'TopComb.EquivariantThom.thomIndex_thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomIndex_thomProd

#check @TopComb.EquivariantThom.thomProd_injective
/--
info: 'TopComb.EquivariantThom.thomProd_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomProd_injective

#check @TopComb.EquivariantThom.exchangeRepProd
/--
info: 'TopComb.EquivariantThom.exchangeRepProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exchangeRepProd

#check @TopComb.EquivariantThom.continuous_exchangeRepProd
/--
info: 'TopComb.EquivariantThom.continuous_exchangeRepProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_exchangeRepProd

#check @TopComb.EquivariantThom.pull_exchangeRepProd_thomProd
/--
info: 'TopComb.EquivariantThom.pull_exchangeRepProd_thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_exchangeRepProd_thomProd

#check @TopComb.EquivariantThom.continuousConstSMul_rep
/--
info: 'TopComb.EquivariantThom.continuousConstSMul_rep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuousConstSMul_rep

#check @TopComb.EquivariantThom.isCompactT2_suspension
/--
info: 'TopComb.EquivariantThom.isCompactT2_suspension'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.isCompactT2_suspension

#check @TopComb.EquivariantThom.eq_of_pull_repQuot
/--
info: 'TopComb.EquivariantThom.eq_of_pull_repQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.eq_of_pull_repQuot

#check @TopComb.EquivariantThom.pull_baseMap_thomProd
/--
info: 'TopComb.EquivariantThom.pull_baseMap_thomProd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_baseMap_thomProd

#check @TopComb.EquivariantThom.exists_thom
/--
info: 'TopComb.EquivariantThom.exists_thom'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_thom

#check @TopComb.EquivariantThom.thomMap
/--
info: 'TopComb.EquivariantThom.thomMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomMap

#check @TopComb.EquivariantThom.pull_thomMap
/--
info: 'TopComb.EquivariantThom.pull_thomMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_thomMap

#check @TopComb.EquivariantThom.thomMap_injective
/--
info: 'TopComb.EquivariantThom.thomMap_injective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomMap_injective

#check @TopComb.EquivariantThom.exchange_thomProd_repQuot
/--
info: 'TopComb.EquivariantThom.exchange_thomProd_repQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exchange_thomProd_repQuot

#check @TopComb.EquivariantThom.pull_baseMap_repQuot
/--
info: 'TopComb.EquivariantThom.pull_baseMap_repQuot'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_baseMap_repQuot

#check @TopComb.EquivariantThom.thomMap_surjective
/--
info: 'TopComb.EquivariantThom.thomMap_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomMap_surjective

#check @TopComb.EquivariantThom.thomEquiv
/--
info: 'TopComb.EquivariantThom.thomEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomEquiv

#check @TopComb.EquivariantThom.pull_thomEquiv
/--
info: 'TopComb.EquivariantThom.pull_thomEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_thomEquiv

#check @TopComb.EquivariantThom.thomEquiv_eq_iff
/--
info: 'TopComb.EquivariantThom.thomEquiv_eq_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomEquiv_eq_iff

#check @TopComb.EquivariantThom.pull_thomEquiv_mul
/--
info: 'TopComb.EquivariantThom.pull_thomEquiv_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_thomEquiv_mul

#check @TopComb.EquivariantThom.thomEquiv_natural
/--
info: 'TopComb.EquivariantThom.thomEquiv_natural'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.thomEquiv_natural

#check @TopComb.EquivariantThom.reducedKMap_zeroSection_thomEquiv
/--
info: 'TopComb.EquivariantThom.reducedKMap_zeroSection_thomEquiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.reducedKMap_zeroSection_thomEquiv

#check @TopComb.UnitSphere
/--
info: 'TopComb.UnitSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere

#check @TopComb.UnitSphere.toVec
/--
info: 'TopComb.UnitSphere.toVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.toVec

#check @TopComb.UnitSphere.continuous_coe
/--
info: 'TopComb.UnitSphere.continuous_coe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.continuous_coe

#check @TopComb.UnitSphere.ext
/--
info: 'TopComb.UnitSphere.ext'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.ext

#check @TopComb.UnitSphere.norm_coe
/--
info: 'TopComb.UnitSphere.norm_coe'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.norm_coe

#check @TopComb.UnitSphere.mk
/--
info: 'TopComb.UnitSphere.mk'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.mk

#check @TopComb.UnitSphere.borelSpace
/--
info: 'TopComb.UnitSphere.borelSpace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.borelSpace

#check @TopComb.UnitSphere.sphereMeasure
/--
info: 'TopComb.UnitSphere.sphereMeasure'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.sphereMeasure

#check @TopComb.UnitSphere.sphereMeasure_apply
/--
info: 'TopComb.UnitSphere.sphereMeasure_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.sphereMeasure_apply

#check @TopComb.UnitSphere.measurePreserving_addHaar
/--
info: 'TopComb.UnitSphere.measurePreserving_addHaar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.measurePreserving_addHaar

#check @TopComb.UnitSphere.mapSphere
/--
info: 'TopComb.UnitSphere.mapSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.mapSphere

#check @TopComb.UnitSphere.continuous_mapSphere
/--
info: 'TopComb.UnitSphere.continuous_mapSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.continuous_mapSphere

#check @TopComb.UnitSphere.measurePreserving_mapSphere
/--
info: 'TopComb.UnitSphere.measurePreserving_mapSphere'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.measurePreserving_mapSphere

#check @TopComb.UnitSphere.projDim
/--
info: 'TopComb.UnitSphere.projDim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.projDim

#check @TopComb.UnitSphere.polyDim
/--
info: 'TopComb.UnitSphere.polyDim'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.polyDim

#check @TopComb.UnitSphere.polyDim_pos
/--
info: 'TopComb.UnitSphere.polyDim_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.polyDim_pos

#check @TopComb.UnitSphere.coordMonomial
/--
info: 'TopComb.UnitSphere.coordMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.coordMonomial

#check @TopComb.UnitSphere.continuous_coordMonomial
/--
info: 'TopComb.UnitSphere.continuous_coordMonomial'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.continuous_coordMonomial

#check @TopComb.UnitSphere.integral_conj_monomial_mul
/--
info: 'TopComb.UnitSphere.integral_conj_monomial_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.integral_conj_monomial_mul

#check @TopComb.UnitSphere.sum_monomials
/--
info: 'TopComb.UnitSphere.sum_monomials'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitSphere.sum_monomials
