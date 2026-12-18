module

import TopComb.TransformationGroups.ToralFinitistic
import TopComb.TransformationGroups.ToralAcyclic

/-!
# Axiom audit for toral actions on acyclic manifolds

Finitely many isotropy groups, finitistic orbit spaces of closed subgroups, the transport along
an isomorphism of groups, and Corollary IV.1.5 with integral coefficients, of Bredon's
*Introduction to Compact Transformation Groups* (`TransformationGroups/ToralFinitistic.lean`,
`TransformationGroups/ToralAcyclic.lean`).
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.orbitType_mk_injective_of_comm
#check @TopComb.finite_range_stabilizer_subgroup
#check @TopComb.finite_range_orbitTypeOf_of_finite_range_stabilizer
#check @TopComb.finite_range_stabilizer_of_isModCohomologyDisk
#check @TopComb.Cech.IsAcyclic.forall_isModCohomologyDisk
#check @TopComb.secondCountableTopology_of_chartedSpace_euclidean
#check @TopComb.metrizableSpace_of_chartedSpace_euclidean
#check @TopComb.hasCoveringDimLE_of_chartedSpace_euclidean
#check @TopComb.hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk
#check @TopComb.finitistic_orbitRel_quotient_of_isModCohomologyDisk
#check @TopComb.mulActionOfMulEquiv
#check @TopComb.mulActionOfMulEquiv_smul_apply
#check @TopComb.continuousSMul_mulActionOfMulEquiv
#check @TopComb.smul_eq_symm_smul_of_mulEquiv
#check @TopComb.fixedPoints_eq_of_mulEquiv
#check @TopComb.stabilizer_eq_map_of_mulEquiv
#check @TopComb.finite_range_stabilizer_of_mulEquiv
#check @TopComb.orbitRel_apply_iff_of_mulEquiv
#check @TopComb.orbitRelQuotientHomeomorphOfMulEquiv
#check @TopComb.metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv
#check @TopComb.finitistic_orbitRel_quotient_of_mulEquiv

/--
info: 'TopComb.orbitType_mk_injective_of_comm' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_injective_of_comm

/--
info: 'TopComb.finite_range_stabilizer_subgroup' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_subgroup

/--
info: 'TopComb.finite_range_orbitTypeOf_of_finite_range_stabilizer' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_orbitTypeOf_of_finite_range_stabilizer

/--
info: 'TopComb.finite_range_stabilizer_of_isModCohomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_of_isModCohomologyDisk

/--
info: 'TopComb.Cech.IsAcyclic.forall_isModCohomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.forall_isModCohomologyDisk

/--
info: 'TopComb.secondCountableTopology_of_chartedSpace_euclidean' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.secondCountableTopology_of_chartedSpace_euclidean

/--
info: 'TopComb.metrizableSpace_of_chartedSpace_euclidean' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_of_chartedSpace_euclidean

/--
info: 'TopComb.hasCoveringDimLE_of_chartedSpace_euclidean' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_of_chartedSpace_euclidean

/--
info: 'TopComb.hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbitRel_quotient_of_isModCohomologyDisk

/--
info: 'TopComb.finitistic_orbitRel_quotient_of_isModCohomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitistic_orbitRel_quotient_of_isModCohomologyDisk

/--
info: 'TopComb.mulActionOfMulEquiv' depends on axioms:
  [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulActionOfMulEquiv

/--
info: 'TopComb.mulActionOfMulEquiv_smul_apply' depends on axioms:
  [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mulActionOfMulEquiv_smul_apply

/--
info: 'TopComb.continuousSMul_mulActionOfMulEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_mulActionOfMulEquiv

/--
info: 'TopComb.smul_eq_symm_smul_of_mulEquiv' depends on axioms:
  [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_symm_smul_of_mulEquiv

/--
info: 'TopComb.fixedPoints_eq_of_mulEquiv' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_eq_of_mulEquiv

/--
info: 'TopComb.stabilizer_eq_map_of_mulEquiv' depends on axioms:
  [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_map_of_mulEquiv

/--
info: 'TopComb.finite_range_stabilizer_of_mulEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_range_stabilizer_of_mulEquiv

/--
info: 'TopComb.orbitRel_apply_iff_of_mulEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRel_apply_iff_of_mulEquiv

/--
info: 'TopComb.orbitRelQuotientHomeomorphOfMulEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitRelQuotientHomeomorphOfMulEquiv

/--
info: 'TopComb.metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_hasCoveringDimLE_orbitRel_quotient_of_mulEquiv

/--
info: 'TopComb.finitistic_orbitRel_quotient_of_mulEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finitistic_orbitRel_quotient_of_mulEquiv

#check @TopComb.Cech.IsAcyclic.isIntCohomologyDisk
#check @TopComb.Cech.IsIntCohomologyDisk.isAcyclic
#check @TopComb.Cech.isAcyclic_iff_isIntCohomologyDisk
#check @TopComb.isAcyclic_fixedPoints_of_connectedSpace

/--
info: 'TopComb.Cech.IsAcyclic.isIntCohomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsAcyclic.isIntCohomologyDisk

/--
info: 'TopComb.Cech.IsIntCohomologyDisk.isAcyclic' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsIntCohomologyDisk.isAcyclic

/--
info: 'TopComb.Cech.isAcyclic_iff_isIntCohomologyDisk' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isAcyclic_iff_isIntCohomologyDisk

/--
info: 'TopComb.isAcyclic_fixedPoints_of_connectedSpace' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclic_fixedPoints_of_connectedSpace
