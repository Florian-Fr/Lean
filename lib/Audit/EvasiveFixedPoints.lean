module

import TopComb.Evasive.CyclicExtension
import TopComb.Evasive.OrbitSimplices
import TopComb.Evasive.FixedPoints
import TopComb.Evasive.EdgeAction
import TopComb.Evasive.PrimePower

/-! Fixed points of simplicial actions on acyclic complexes, and evasive graph properties on a prime
power number of vertices. -/

#check TopComb.Cech.finrank_cohomology_int_le
/--
info: 'TopComb.Cech.finrank_cohomology_int_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_cohomology_int_le

#check TopComb.Cech.eulerChar_eq_one_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.eulerChar_eq_one_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_eq_one_of_isModCohomologyDisk

#check TopComb.Cech.finrank_cohomology_rat_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.finrank_cohomology_rat_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.finrank_cohomology_rat_of_isModCohomologyDisk

#check TopComb.Cech.lefschetzNumber_eq_one_of_isModCohomologyDisk
/--
info: 'TopComb.Cech.lefschetzNumber_eq_one_of_isModCohomologyDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.lefschetzNumber_eq_one_of_isModCohomologyDisk

#check TopComb.Cech.isModCohomologyDisk_of_contractibleSpace
/--
info: 'TopComb.Cech.isModCohomologyDisk_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isModCohomologyDisk_of_contractibleSpace

#check TopComb.IsENR.isModCohomologyDisk_iff_isSingularModAcyclic
/--
info: 'TopComb.IsENR.isModCohomologyDisk_iff_isSingularModAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.isModCohomologyDisk_iff_isSingularModAcyclic

#check TopComb.IsGENR.eulerChar_fixedPoints_eq_one
/--
info: 'TopComb.IsGENR.eulerChar_fixedPoints_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.eulerChar_fixedPoints_eq_one

#check TopComb.IsGENR.nonempty_fixedPoints_of_isCyclic_quotient
/--
info: 'TopComb.IsGENR.nonempty_fixedPoints_of_isCyclic_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.nonempty_fixedPoints_of_isCyclic_quotient

#check TopComb.FiniteGComplex.eulerChar_fixedPoints_eq_one
/--
info: 'TopComb.FiniteGComplex.eulerChar_fixedPoints_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.eulerChar_fixedPoints_eq_one

#check TopComb.invariantFaces
/--
info: 'TopComb.invariantFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariantFaces

#check TopComb.orbitSimplices
/--
info: 'TopComb.orbitSimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSimplices

#check TopComb.mem_orbitSimplices
/--
info: 'TopComb.mem_orbitSimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orbitSimplices

#check TopComb.orbitSimplices_le_quotient
/--
info: 'TopComb.orbitSimplices_le_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSimplices_le_quotient

#check TopComb.mem_fixedPoints_realization_iff
/--
info: 'TopComb.mem_fixedPoints_realization_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedPoints_realization_iff

#check TopComb.support_mem_invariantFaces
/--
info: 'TopComb.support_mem_invariantFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.support_mem_invariantFaces

#check TopComb.realizationOrbitMap_apply_of_mem_fixedPoints
/--
info: 'TopComb.realizationOrbitMap_apply_of_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realizationOrbitMap_apply_of_mem_fixedPoints

#check TopComb.fixedPointsHomeomorphPolyhedron
/--
info: 'TopComb.fixedPointsHomeomorphPolyhedron' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsHomeomorphPolyhedron

#check TopComb.fixedPointsHomeomorphOrbitSimplices
/--
info: 'TopComb.fixedPointsHomeomorphOrbitSimplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsHomeomorphOrbitSimplices

#check TopComb.finiteCWType_fixedPoints_realization
/--
info: 'TopComb.finiteCWType_fixedPoints_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finiteCWType_fixedPoints_realization

#check TopComb.eulerChar_fixedPoints_realization
/--
info: 'TopComb.eulerChar_fixedPoints_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedPoints_realization

#check TopComb.IsENR.cechEulerChar_eq_eulerChar
/--
info: 'TopComb.IsENR.cechEulerChar_eq_eulerChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.cechEulerChar_eq_eulerChar

#check TopComb.fixedPointsHomeomorphTop
/--
info: 'TopComb.fixedPointsHomeomorphTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsHomeomorphTop

#check TopComb.IsGENR.isENR_fixedPoints
/--
info: 'TopComb.IsGENR.isENR_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.isENR_fixedPoints

#check TopComb.isGENR_realization
/--
info: 'TopComb.isGENR_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_realization

#check TopComb.eulerChar_fixedPoints_realization_eq_one
/--
info: 'TopComb.eulerChar_fixedPoints_realization_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eulerChar_fixedPoints_realization_eq_one

#check TopComb.finsum_invariantFaces_eq_one
/--
info: 'TopComb.finsum_invariantFaces_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finsum_invariantFaces_eq_one

#check TopComb.nonempty_fixedPoints_realization
/--
info: 'TopComb.nonempty_fixedPoints_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_realization

#check TopComb.apply_eq_inv_card_of_mem_fixedPoints
/--
info: 'TopComb.apply_eq_inv_card_of_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_eq_inv_card_of_mem_fixedPoints

#check TopComb.nonempty_invariantFaces
/--
info: 'TopComb.nonempty_invariantFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_invariantFaces

#check TopComb.isSingularModAcyclic_realization_of_contractibleSpace
/--
info: 'TopComb.isSingularModAcyclic_realization_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularModAcyclic_realization_of_contractibleSpace

#check TopComb.FiniteGComplex.finiteCWType_and_eulerChar_eq_one
/--
info: 'TopComb.FiniteGComplex.finiteCWType_and_eulerChar_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FiniteGComplex.finiteCWType_and_eulerChar_eq_one

#check TopComb.exists_invariant_mem_of_isSingularModAcyclic
/--
info: 'TopComb.exists_invariant_mem_of_isSingularModAcyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_mem_of_isSingularModAcyclic

#check TopComb.isSingularModAcyclic_of_collapsible
/--
info: 'TopComb.isSingularModAcyclic_of_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSingularModAcyclic_of_collapsible

#check TopComb.exists_invariant_mem_of_collapsible
/--
info: 'TopComb.exists_invariant_mem_of_collapsible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_mem_of_collapsible

#check TopComb.univ_mem_of_collapsible_of_isPretransitive
/--
info: 'TopComb.univ_mem_of_collapsible_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.univ_mem_of_collapsible_of_isPretransitive

#check TopComb.IsNonevasive.univ_mem_of_isPretransitive
/--
info: 'TopComb.IsNonevasive.univ_mem_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNonevasive.univ_mem_of_isPretransitive

#check TopComb.DecisionTree.mapQuestions
/--
info: 'TopComb.DecisionTree.mapQuestions' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.mapQuestions

#check TopComb.DecisionTree.run_mapQuestions
/--
info: 'TopComb.DecisionTree.run_mapQuestions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.run_mapQuestions

#check TopComb.DecisionTree.queries_mapQuestions
/--
info: 'TopComb.DecisionTree.queries_mapQuestions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DecisionTree.queries_mapQuestions

#check TopComb.decidedWithin_preimage_equiv_iff
/--
info: 'TopComb.decidedWithin_preimage_equiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.decidedWithin_preimage_equiv_iff

#check TopComb.isEvasiveProblem_preimage_equiv_iff
/--
info: 'TopComb.isEvasiveProblem_preimage_equiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveProblem_preimage_equiv_iff

#check TopComb.potentialEdgeEquiv
/--
info: 'TopComb.potentialEdgeEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.potentialEdgeEquiv

#check TopComb.coe_potentialEdgeEquiv
/--
info: 'TopComb.coe_potentialEdgeEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_potentialEdgeEquiv

#check TopComb.potentialEdgeEquiv_potentialEdge
/--
info: 'TopComb.potentialEdgeEquiv_potentialEdge' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.potentialEdgeEquiv_potentialEdge

#check TopComb.edgeOracle_comap
/--
info: 'TopComb.edgeOracle_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeOracle_comap

#check TopComb.edgeOracle_map
/--
info: 'TopComb.edgeOracle_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.edgeOracle_map

#check TopComb.graphOfEdges_image
/--
info: 'TopComb.graphOfEdges_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphOfEdges_image

#check TopComb.transferProperty
/--
info: 'TopComb.transferProperty' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transferProperty

#check TopComb.mem_transferProperty
/--
info: 'TopComb.mem_transferProperty' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_transferProperty

#check TopComb.map_mem_transferProperty_iff
/--
info: 'TopComb.map_mem_transferProperty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_mem_transferProperty_iff

#check TopComb.comap_equiv_surjective
/--
info: 'TopComb.comap_equiv_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comap_equiv_surjective

#check TopComb.IsGraphProperty.transferProperty
/--
info: 'TopComb.IsGraphProperty.transferProperty' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGraphProperty.transferProperty

#check TopComb.IsGraphProperty.mem_transferProperty_iff
/--
info: 'TopComb.IsGraphProperty.mem_transferProperty_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGraphProperty.mem_transferProperty_iff

#check TopComb.isLowerSet_transferProperty
/--
info: 'TopComb.isLowerSet_transferProperty' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLowerSet_transferProperty

#check TopComb.transferProperty_nonempty_iff
/--
info: 'TopComb.transferProperty_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transferProperty_nonempty_iff

#check TopComb.transferProperty_eq_univ_iff
/--
info: 'TopComb.transferProperty_eq_univ_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.transferProperty_eq_univ_iff

#check TopComb.isEvasiveGraphProperty_transferProperty_iff
/--
info: 'TopComb.isEvasiveGraphProperty_transferProperty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_transferProperty_iff

#check TopComb.graphPropertyComplex_transferProperty
/--
info: 'TopComb.graphPropertyComplex_transferProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.graphPropertyComplex_transferProperty

#check TopComb.potentialEdgeMulAction
/--
info: 'TopComb.potentialEdgeMulAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.potentialEdgeMulAction

#check TopComb.smul_eq_potentialEdgeEquiv
/--
info: 'TopComb.smul_eq_potentialEdgeEquiv' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_potentialEdgeEquiv

#check TopComb.smul_potentialEdge
/--
info: 'TopComb.smul_potentialEdge' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_potentialEdge

#check TopComb.isPretransitive_potentialEdge
/--
info: 'TopComb.isPretransitive_potentialEdge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPretransitive_potentialEdge

#check TopComb.isInvariant_graphPropertyComplex
/--
info: 'TopComb.isInvariant_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isInvariant_graphPropertyComplex

#check TopComb.IsGraphProperty.isInvariant_graphPropertyComplex
/--
info: 'TopComb.IsGraphProperty.isInvariant_graphPropertyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGraphProperty.isInvariant_graphPropertyComplex

#check TopComb.affinePerms
/--
info: 'TopComb.affinePerms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePerms

#check TopComb.mem_affinePerms
/--
info: 'TopComb.mem_affinePerms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_affinePerms

#check TopComb.affinePerm
/--
info: 'TopComb.affinePerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePerm

#check TopComb.affinePerm_smul
/--
info: 'TopComb.affinePerm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePerm_smul

#check TopComb.affinePermsSlope
/--
info: 'TopComb.affinePermsSlope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePermsSlope

#check TopComb.coe_affinePermsSlope
/--
info: 'TopComb.coe_affinePermsSlope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_affinePermsSlope

#check TopComb.affinePermsSlope_affinePerm
/--
info: 'TopComb.affinePermsSlope_affinePerm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePermsSlope_affinePerm

#check TopComb.affinePermsSlope_surjective
/--
info: 'TopComb.affinePermsSlope_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePermsSlope_surjective

#check TopComb.affinePermsQuotientEquiv
/--
info: 'TopComb.affinePermsQuotientEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.affinePermsQuotientEquiv

#check TopComb.mem_ker_affinePermsSlope
/--
info: 'TopComb.mem_ker_affinePermsSlope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_ker_affinePermsSlope

#check TopComb.natCard_ker_affinePermsSlope
/--
info: 'TopComb.natCard_ker_affinePermsSlope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_ker_affinePermsSlope

#check TopComb.isMultiplyPretransitive_affinePerms
/--
info: 'TopComb.isMultiplyPretransitive_affinePerms' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isMultiplyPretransitive_affinePerms

#check TopComb.isPGroup_ker_affinePermsSlope
/--
info: 'TopComb.isPGroup_ker_affinePermsSlope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPGroup_ker_affinePermsSlope

#check TopComb.isCyclic_affinePerms_quotient
/--
info: 'TopComb.isCyclic_affinePerms_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCyclic_affinePerms_quotient

#check TopComb.isEvasiveGraphProperty_of_isPretransitive
/--
info: 'TopComb.isEvasiveGraphProperty_of_isPretransitive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_of_isPretransitive

#check TopComb.isEvasiveGraphProperty_of_card_eq_prime_pow
/--
info: 'TopComb.isEvasiveGraphProperty_of_card_eq_prime_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_of_card_eq_prime_pow

#check TopComb.isEvasiveGraphProperty_iff_of_card_eq_prime_pow
/--
info: 'TopComb.isEvasiveGraphProperty_iff_of_card_eq_prime_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEvasiveGraphProperty_iff_of_card_eq_prime_pow
