module

import TopComb.TransformationGroups.BundleGrothendieckGroup.Basic
import TopComb.TransformationGroups.BundleGrothendieckGroup.FreeAction
import TopComb.TransformationGroups.EquivariantTubularNeighborhood.InvariantRadius
import TopComb.TransformationGroups.HomotopicHomomorphisms.Conjugate
import TopComb.TransformationGroups.NormalTypeClosure.MaximalType
import TopComb.TransformationGroups.NormalTypeClosure.StratumClosure
import TopComb.TransformationGroups.SmoothExercises.ClosedSubsets
import TopComb.TransformationGroups.SmoothExercises.ConjugationAction
import TopComb.TransformationGroups.SmoothExercises.CosetFunctions
import TopComb.TransformationGroups.SmoothExercises.LinearTubes

/-! Axiom audit of the exercises on smooth actions and on the groups `K_G(X)`, tom Dieck I.5 and I.9. -/

#check @TopComb.exists_normalPair_isConjugatePair
/--
info: 'TopComb.exists_normalPair_isConjugatePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalPair_isConjugatePair

#check @TopComb.mk_mem_normalStratum_smul_iff
/--
info: 'TopComb.mk_mem_normalStratum_smul_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_normalStratum_smul_iff

#check @TopComb.mem_closure_normalStratum_iff
/--
info: 'TopComb.mem_closure_normalStratum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closure_normalStratum_iff

#check @TopComb.normalStratum_eq_of_isConjugatePair
/--
info: 'TopComb.normalStratum_eq_of_isConjugatePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalStratum_eq_of_isConjugatePair

#check @TopComb.normalTypeStratum
/--
info: 'TopComb.normalTypeStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalTypeStratum

#check @TopComb.normalTypeStratum_mk
/--
info: 'TopComb.normalTypeStratum_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalTypeStratum_mk

#check @TopComb.mem_normalTypeStratum_unique
/--
info: 'TopComb.mem_normalTypeStratum_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalTypeStratum_unique

#check @TopComb.exists_mem_normalTypeStratum
/--
info: 'TopComb.exists_mem_normalTypeStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_normalTypeStratum

#check @TopComb.mem_closure_normalTypeStratum_iff
/--
info: 'TopComb.mem_closure_normalTypeStratum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_closure_normalTypeStratum_iff

#check @TopComb.closure_normalTypeStratum
/--
info: 'TopComb.closure_normalTypeStratum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closure_normalTypeStratum

#check @TopComb.isConjugatePair_of_subsingleton
/--
info: 'TopComb.isConjugatePair_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConjugatePair_of_subsingleton

#check @TopComb.subsingleton_normalRepresentation
/--
info: 'TopComb.subsingleton_normalRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_normalRepresentation

#check @TopComb.exists_isGreatest_normalOrbitType
/--
info: 'TopComb.exists_isGreatest_normalOrbitType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isGreatest_normalOrbitType

#check @TopComb.isClosed_graph_monoidHom
/--
info: 'TopComb.isClosed_graph_monoidHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_graph_monoidHom

#check @TopComb.eventually_exists_forall_eq_conj
/--
info: 'TopComb.eventually_exists_forall_eq_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_exists_forall_eq_conj

#check @TopComb.exists_forall_eq_conj_of_preconnectedSpace
/--
info: 'TopComb.exists_forall_eq_conj_of_preconnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_eq_conj_of_preconnectedSpace

#check @TopComb.not_exists_conj_smul_real
/--
info: 'TopComb.not_exists_conj_smul_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_exists_conj_smul_real

#check @TopComb.nonemptyCompactsMulAction
/--
info: 'TopComb.nonemptyCompactsMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonemptyCompactsMulAction

#check @TopComb.coe_smul_nonemptyCompacts
/--
info: 'TopComb.coe_smul_nonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_smul_nonemptyCompacts

#check @TopComb.continuousSMul_nonemptyCompacts
/--
info: 'TopComb.continuousSMul_nonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_nonemptyCompacts

#check @TopComb.stabilizer_singleton_nonemptyCompacts
/--
info: 'TopComb.stabilizer_singleton_nonemptyCompacts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_singleton_nonemptyCompacts

#check @TopComb.hausdorffDist_le_sSup_add_sSup
/--
info: 'TopComb.hausdorffDist_le_sSup_add_sSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hausdorffDist_le_sSup_add_sSup

#check @TopComb.sSup_add_sSup_le_two_mul_hausdorffDist
/--
info: 'TopComb.sSup_add_sSup_le_two_mul_hausdorffDist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sSup_add_sSup_le_two_mul_hausdorffDist

#check @TopComb.ConjugationSpace
/--
info: 'TopComb.ConjugationSpace' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjugationSpace

#check @TopComb.ConjugationSpace.mk
/--
info: 'TopComb.ConjugationSpace.mk' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjugationSpace.mk

#check @TopComb.ConjugationSpace.val
/--
info: 'TopComb.ConjugationSpace.val' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjugationSpace.val

#check @TopComb.ConjugationSpace.val_smul
/--
info: 'TopComb.ConjugationSpace.val_smul' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConjugationSpace.val_smul

#check @TopComb.stabilizer_conjugationSpace
/--
info: 'TopComb.stabilizer_conjugationSpace' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_conjugationSpace

#check @TopComb.contMDiffSMul_conjugationSpace
/--
info: 'TopComb.contMDiffSMul_conjugationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiffSMul_conjugationSpace

#check @TopComb.isPrincipalIsotropy_conjugationSpace_iff
/--
info: 'TopComb.isPrincipalIsotropy_conjugationSpace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalIsotropy_conjugationSpace_iff

#check @TopComb.isOpen_dense_pointsOfType_conjugationSpace
/--
info: 'TopComb.isOpen_dense_pointsOfType_conjugationSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_dense_pointsOfType_conjugationSpace

#check @TopComb.ofMulAction_single_one_eq_iff
/--
info: 'TopComb.ofMulAction_single_one_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofMulAction_single_one_eq_iff

#check @TopComb.cosetFunctionRep
/--
info: 'TopComb.cosetFunctionRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFunctionRep

#check @TopComb.cosetFunctionRep_apply
/--
info: 'TopComb.cosetFunctionRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetFunctionRep_apply

#check @TopComb.continuous_cosetFunctionRep
/--
info: 'TopComb.continuous_cosetFunctionRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_cosetFunctionRep

#check @TopComb.exists_cosetFunctionRep_eq_iff
/--
info: 'TopComb.exists_cosetFunctionRep_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cosetFunctionRep_eq_iff

#check @TopComb.not_finiteDimensional_continuousMap
/--
info: 'TopComb.not_finiteDimensional_continuousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_finiteDimensional_continuousMap

#check @TopComb.metrizableSpace_quotient_of_isFiniteDimRealLieGroup
/--
info: 'TopComb.metrizableSpace_quotient_of_isFiniteDimRealLieGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_quotient_of_isFiniteDimRealLieGroup

#check @TopComb.IsLinearTubeAt
/--
info: 'TopComb.IsLinearTubeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearTubeAt

#check @TopComb.IsLinearTubeAt.isTube
/--
info: 'TopComb.IsLinearTubeAt.isTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearTubeAt.isTube

#check @TopComb.isLinearSlice_of_isLinearTubeAt
/--
info: 'TopComb.isLinearSlice_of_isLinearTubeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLinearSlice_of_isLinearTubeAt

#check @TopComb.isLocallySmooth_iff_forall_isLinearTubeAt
/--
info: 'TopComb.isLocallySmooth_iff_forall_isLinearTubeAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallySmooth_iff_forall_isLinearTubeAt

#check @TopComb.TopVectorBundle.sumCommIso
/--
info: 'TopComb.TopVectorBundle.sumCommIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.sumCommIso

#check @TopComb.TopVectorBundle.sumAssocIso
/--
info: 'TopComb.TopVectorBundle.sumAssocIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.sumAssocIso

#check @TopComb.TopVectorBundle.linearEquivAt_iso
/--
info: 'TopComb.TopVectorBundle.linearEquivAt_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.linearEquivAt_iso

#check @TopComb.TopVectorBundle.sumCongrIso
/--
info: 'TopComb.TopVectorBundle.sumCongrIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.sumCongrIso

#check @TopComb.TopVectorBundle.sumZeroIso
/--
info: 'TopComb.TopVectorBundle.sumZeroIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.sumZeroIso

#check @TopComb.TopVectorBundle.IsoClasses
/--
info: 'TopComb.TopVectorBundle.IsoClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.IsoClasses

#check @TopComb.TopVectorBundle.cls
/--
info: 'TopComb.TopVectorBundle.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls

#check @TopComb.TopVectorBundle.cls_eq_cls_iff
/--
info: 'TopComb.TopVectorBundle.cls_eq_cls_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_eq_cls_iff

#check @TopComb.TopVectorBundle.cls_surjective
/--
info: 'TopComb.TopVectorBundle.cls_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_surjective

#check @TopComb.TopVectorBundle.cls_whitneySum
/--
info: 'TopComb.TopVectorBundle.cls_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_whitneySum

#check @TopComb.TopVectorBundle.cls_eq_zero
/--
info: 'TopComb.TopVectorBundle.cls_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.cls_eq_zero

#check @TopComb.TopVectorBundle.KGroup
/--
info: 'TopComb.TopVectorBundle.KGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.KGroup

#check @TopComb.TopVectorBundle.pullbackSumIso
/--
info: 'TopComb.TopVectorBundle.pullbackSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.pullbackSumIso

#check @TopComb.TopVectorBundle.pullbackClasses
/--
info: 'TopComb.TopVectorBundle.pullbackClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.pullbackClasses

#check @TopComb.TopVectorBundle.pullbackClasses_cls
/--
info: 'TopComb.TopVectorBundle.pullbackClasses_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopVectorBundle.pullbackClasses_cls

#check @TopComb.EquivariantVectorBundle.sumAssocIso
/--
info: 'TopComb.EquivariantVectorBundle.sumAssocIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.sumAssocIso

#check @TopComb.EquivariantVectorBundle.sumZeroIso
/--
info: 'TopComb.EquivariantVectorBundle.sumZeroIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.sumZeroIso

#check @TopComb.EquivariantVectorBundle.IsoClasses
/--
info: 'TopComb.EquivariantVectorBundle.IsoClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.IsoClasses

#check @TopComb.EquivariantVectorBundle.cls
/--
info: 'TopComb.EquivariantVectorBundle.cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls

#check @TopComb.EquivariantVectorBundle.cls_eq_cls_iff
/--
info: 'TopComb.EquivariantVectorBundle.cls_eq_cls_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_eq_cls_iff

#check @TopComb.EquivariantVectorBundle.cls_surjective
/--
info: 'TopComb.EquivariantVectorBundle.cls_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_surjective

#check @TopComb.EquivariantVectorBundle.zeroBundle
/--
info: 'TopComb.EquivariantVectorBundle.zeroBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.zeroBundle

#check @TopComb.EquivariantVectorBundle.cls_whitneySum
/--
info: 'TopComb.EquivariantVectorBundle.cls_whitneySum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_whitneySum

#check @TopComb.EquivariantVectorBundle.cls_eq_zero
/--
info: 'TopComb.EquivariantVectorBundle.cls_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_eq_zero

#check @TopComb.EquivariantVectorBundle.KGroup
/--
info: 'TopComb.EquivariantVectorBundle.KGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.KGroup

#check @TopComb.EquivariantVectorBundle.pullbackSumIso
/--
info: 'TopComb.EquivariantVectorBundle.pullbackSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pullbackSumIso

#check @TopComb.EquivariantVectorBundle.pullbackClasses
/--
info: 'TopComb.EquivariantVectorBundle.pullbackClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pullbackClasses

#check @TopComb.EquivariantVectorBundle.pullbackClasses_cls
/--
info: 'TopComb.EquivariantVectorBundle.pullbackClasses_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.pullbackClasses_cls

#check @TopComb.EquivariantVectorBundle.invariantPullbackSumIso
/--
info: 'TopComb.EquivariantVectorBundle.invariantPullbackSumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantPullbackSumIso

#check @TopComb.EquivariantVectorBundle.invariantPullbackClasses
/--
info: 'TopComb.EquivariantVectorBundle.invariantPullbackClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantPullbackClasses

#check @TopComb.EquivariantVectorBundle.invariantPullbackClasses_cls
/--
info: 'TopComb.EquivariantVectorBundle.invariantPullbackClasses_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.invariantPullbackClasses_cls

#check @TopComb.mapGroup
/--
info: 'TopComb.mapGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapGroup

#check @TopComb.mapGroup_of
/--
info: 'TopComb.mapGroup_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapGroup_of

#check @TopComb.groupHom_ext
/--
info: 'TopComb.groupHom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupHom_ext

#check @TopComb.mapGroupEquiv
/--
info: 'TopComb.mapGroupEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapGroupEquiv

#check @TopComb.mapGroupEquiv_of
/--
info: 'TopComb.mapGroupEquiv_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapGroupEquiv_of

#check @TopComb.EquivariantVectorBundle.isoClassesEquivOfFree
/--
info: 'TopComb.EquivariantVectorBundle.isoClassesEquivOfFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isoClassesEquivOfFree

#check @TopComb.EquivariantVectorBundle.isoClassesEquivOfFree_cls
/--
info: 'TopComb.EquivariantVectorBundle.isoClassesEquivOfFree_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isoClassesEquivOfFree_cls

#check @TopComb.EquivariantVectorBundle.isoClassesEquivOfFree_symm_cls
/--
info: 'TopComb.EquivariantVectorBundle.isoClassesEquivOfFree_symm_cls' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.isoClassesEquivOfFree_symm_cls

#check @TopComb.EquivariantVectorBundle.kGroupEquivOfFree
/--
info: 'TopComb.EquivariantVectorBundle.kGroupEquivOfFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.kGroupEquivOfFree

#check @TopComb.EquivariantVectorBundle.cls_pullback_invariantPullback
/--
info: 'TopComb.EquivariantVectorBundle.cls_pullback_invariantPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.cls_pullback_invariantPullback

#check @TopComb.EquivariantVectorBundle.kGroupEquivOfFree_natural
/--
info: 'TopComb.EquivariantVectorBundle.kGroupEquivOfFree_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantVectorBundle.kGroupEquivOfFree_natural

#check @TopComb.contMDiff_invariantAverage
/--
info: 'TopComb.contMDiff_invariantAverage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_invariantAverage

#check @TopComb.exists_invariant_contMDiff_pos_le
/--
info: 'TopComb.exists_invariant_contMDiff_pos_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_contMDiff_pos_le
