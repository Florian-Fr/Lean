module

import TopComb.TransformationGroups.FamilyJoin.Absorption
import TopComb.TransformationGroups.FamilyJoin.Coordinates

/-! The join of a family of spaces with the Milnor topology, `𝔉`-numerable `G`-spaces, and the
classifying space `E(𝔉)` of a family of subgroups (tom Dieck, *Transformation Groups*, Section
I.6). -/

#check TopComb.IndexedMilnorJoin
/--
info: 'TopComb.IndexedMilnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin

#check TopComb.IndexedMilnorJoin.ext
/--
info: 'TopComb.IndexedMilnorJoin.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ext

#check TopComb.IndexedMilnorJoin.label_congr
/--
info: 'TopComb.IndexedMilnorJoin.label_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.label_congr

#check TopComb.IndexedMilnorJoin.weight_le_one
/--
info: 'TopComb.IndexedMilnorJoin.weight_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.weight_le_one

#check TopComb.IndexedMilnorJoin.exists_pos
/--
info: 'TopComb.IndexedMilnorJoin.exists_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.exists_pos

#check TopComb.IndexedMilnorJoin.ofTuple
/--
info: 'TopComb.IndexedMilnorJoin.ofTuple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ofTuple

#check TopComb.IndexedMilnorJoin.ofTuple_eq_ofTuple_iff
/--
info: 'TopComb.IndexedMilnorJoin.ofTuple_eq_ofTuple_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ofTuple_eq_ofTuple_iff

#check TopComb.IndexedMilnorJoin.ofTuple_surjective
/--
info: 'TopComb.IndexedMilnorJoin.ofTuple_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ofTuple_surjective

#check TopComb.IndexedMilnorJoin.milnorTopology
/--
info: 'TopComb.IndexedMilnorJoin.milnorTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.milnorTopology

#check TopComb.IndexedMilnorJoin.continuous_weight
/--
info: 'TopComb.IndexedMilnorJoin.continuous_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_weight

#check TopComb.IndexedMilnorJoin.isOpen_pos
/--
info: 'TopComb.IndexedMilnorJoin.isOpen_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.isOpen_pos

#check TopComb.IndexedMilnorJoin.isOpen_label
/--
info: 'TopComb.IndexedMilnorJoin.isOpen_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.isOpen_label

#check TopComb.IndexedMilnorJoin.continuous_label
/--
info: 'TopComb.IndexedMilnorJoin.continuous_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_label

#check TopComb.IndexedMilnorJoin.isGreatest_topology
/--
info: 'TopComb.IndexedMilnorJoin.isGreatest_topology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.isGreatest_topology

#check TopComb.IndexedMilnorJoin.continuous
/--
info: 'TopComb.IndexedMilnorJoin.continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous

#check TopComb.IndexedMilnorJoin.continuous_label_comp
/--
info: 'TopComb.IndexedMilnorJoin.continuous_label_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_label_comp

#check TopComb.IndexedMilnorJoin.continuous_iff
/--
info: 'TopComb.IndexedMilnorJoin.continuous_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuous_iff

#check TopComb.IndexedMilnorJoin.t2Space
/--
info: 'TopComb.IndexedMilnorJoin.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.t2Space

#check TopComb.IndexedMilnorJoin.mulAction
/--
info: 'TopComb.IndexedMilnorJoin.mulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.mulAction

#check TopComb.IndexedMilnorJoin.weight_smul
/--
info: 'TopComb.IndexedMilnorJoin.weight_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.weight_smul

#check TopComb.IndexedMilnorJoin.label_smul
/--
info: 'TopComb.IndexedMilnorJoin.label_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.label_smul

#check TopComb.IndexedMilnorJoin.ofTuple_smul
/--
info: 'TopComb.IndexedMilnorJoin.ofTuple_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.ofTuple_smul

#check TopComb.IndexedMilnorJoin.smul_eq_self_iff
/--
info: 'TopComb.IndexedMilnorJoin.smul_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.smul_eq_self_iff

#check TopComb.IndexedMilnorJoin.stabilizer_eq
/--
info: 'TopComb.IndexedMilnorJoin.stabilizer_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.stabilizer_eq

#check TopComb.IndexedMilnorJoin.continuousSMul
/--
info: 'TopComb.IndexedMilnorJoin.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.continuousSMul

#check TopComb.IndexedMilnorJoin.map
/--
info: 'TopComb.IndexedMilnorJoin.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.map

#check TopComb.IndexedMilnorJoin.single
/--
info: 'TopComb.IndexedMilnorJoin.single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.single

#check TopComb.IndexedMilnorJoin.natHomeomorph
/--
info: 'TopComb.IndexedMilnorJoin.natHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.natHomeomorph

#check TopComb.IndexedMilnorJoin.natEquivariantHomeomorph
/--
info: 'TopComb.IndexedMilnorJoin.natEquivariantHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexedMilnorJoin.natEquivariantHomeomorph

#check TopComb.MilnorJoin.t2Space
/--
info: 'TopComb.MilnorJoin.t2Space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.t2Space

#check TopComb.hasSum_partitionOfUnity
/--
info: 'TopComb.hasSum_partitionOfUnity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSum_partitionOfUnity

#check TopComb.extendMul
/--
info: 'TopComb.extendMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendMul

#check TopComb.extendMul_of_pos
/--
info: 'TopComb.extendMul_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendMul_of_pos

#check TopComb.extendMul_of_not_pos
/--
info: 'TopComb.extendMul_of_not_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendMul_of_not_pos

#check TopComb.extendMul_nonneg
/--
info: 'TopComb.extendMul_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendMul_nonneg

#check TopComb.composedFun
/--
info: 'TopComb.composedFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.composedFun

#check TopComb.hasSum_composedFun
/--
info: 'TopComb.hasSum_composedFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSum_composedFun

#check TopComb.composedPartition
/--
info: 'TopComb.composedPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.composedPartition

#check TopComb.composedPartition_ne_zero
/--
info: 'TopComb.composedPartition_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.composedPartition_ne_zero

#check TopComb.posSet
/--
info: 'TopComb.posSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posSet

#check TopComb.isOpen_posSet
/--
info: 'TopComb.isOpen_posSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_posSet

#check TopComb.isFamilyNumerable_of_hasSum
/--
info: 'TopComb.isFamilyNumerable_of_hasSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_of_hasSum

#check TopComb.IsFamilyNumerable.of_posSet
/--
info: 'TopComb.IsFamilyNumerable.of_posSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.of_posSet

#check TopComb.IsFamilyNumerable.comap
/--
info: 'TopComb.IsFamilyNumerable.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.comap

#check TopComb.IsFamilyNumerable.mono
/--
info: 'TopComb.IsFamilyNumerable.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.mono

#check TopComb.isFamilyNumerable_quotient
/--
info: 'TopComb.isFamilyNumerable_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_quotient

#check TopComb.IsFamilyNumerable.exists_stabilizer_le
/--
info: 'TopComb.IsFamilyNumerable.exists_stabilizer_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.exists_stabilizer_le

#check TopComb.sigmaIndicator
/--
info: 'TopComb.sigmaIndicator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaIndicator

#check TopComb.sigmaIndicator_apply
/--
info: 'TopComb.sigmaIndicator_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaIndicator_apply

#check TopComb.sigmaIndicator_nonneg
/--
info: 'TopComb.sigmaIndicator_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaIndicator_nonneg

#check TopComb.sigmaIndicator_pos_iff
/--
info: 'TopComb.sigmaIndicator_pos_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaIndicator_pos_iff

#check TopComb.hasSum_sigmaIndicator
/--
info: 'TopComb.hasSum_sigmaIndicator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSum_sigmaIndicator

#check TopComb.sigmaFiber
/--
info: 'TopComb.sigmaFiber' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaFiber

#check TopComb.mk_sigmaFiber
/--
info: 'TopComb.mk_sigmaFiber' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_sigmaFiber

#check TopComb.continuous_sigmaFiber
/--
info: 'TopComb.continuous_sigmaFiber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_sigmaFiber

#check TopComb.sigmaFiber_smul
/--
info: 'TopComb.sigmaFiber_smul' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaFiber_smul

#check TopComb.isFamilyNumerable_sigma
/--
info: 'TopComb.isFamilyNumerable_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_sigma

#check TopComb.continuousSMul_sigma
/--
info: 'TopComb.continuousSMul_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_sigma

#check TopComb.isFamilyNumerable_join
/--
info: 'TopComb.isFamilyNumerable_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_join

#check TopComb.exists_equivariantMap_milnorJoin
/--
info: 'TopComb.exists_equivariantMap_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantMap_milnorJoin

#check TopComb.equivariantHomotopic_of_milnorJoin
/--
info: 'TopComb.equivariantHomotopic_of_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_of_milnorJoin

#check TopComb.FamilyClassifyingSpace
/--
info: 'TopComb.FamilyClassifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilyClassifyingSpace

#check TopComb.t2Space_orbitJoin
/--
info: 'TopComb.t2Space_orbitJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_orbitJoin

#check TopComb.t2Space_familyClassifyingSpace
/--
info: 'TopComb.t2Space_familyClassifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_familyClassifyingSpace

#check TopComb.isFamilyNumerable_orbitJoin
/--
info: 'TopComb.isFamilyNumerable_orbitJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_orbitJoin

#check TopComb.isFamilyNumerable_familyClassifyingSpace
/--
info: 'TopComb.isFamilyNumerable_familyClassifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_familyClassifyingSpace

#check TopComb.IsFamilyNumerable.nonempty_map_milnorJoin
/--
info: 'TopComb.IsFamilyNumerable.nonempty_map_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.nonempty_map_milnorJoin

#check TopComb.sigmaInclusion
/--
info: 'TopComb.sigmaInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sigmaInclusion

#check TopComb.IsFamilyNumerable.nonempty_map_orbitJoin
/--
info: 'TopComb.IsFamilyNumerable.nonempty_map_orbitJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.nonempty_map_orbitJoin

#check TopComb.IsFamilyNumerable.classifyingMap
/--
info: 'TopComb.IsFamilyNumerable.classifyingMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.classifyingMap

#check TopComb.isFamilyNumerable_iff_nonempty_map
/--
info: 'TopComb.isFamilyNumerable_iff_nonempty_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_iff_nonempty_map

#check TopComb.IsFamilyNumerable.uniqueHomotopyClass
/--
info: 'TopComb.IsFamilyNumerable.uniqueHomotopyClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.uniqueHomotopyClass

#check TopComb.familyClassifyingEquiv
/--
info: 'TopComb.familyClassifyingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyClassifyingEquiv

#check TopComb.orbitJoinEquiv
/--
info: 'TopComb.orbitJoinEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitJoinEquiv

#check TopComb.familyClassifyingMono
/--
info: 'TopComb.familyClassifyingMono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyClassifyingMono

#check TopComb.toQuotientBot
/--
info: 'TopComb.toQuotientBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toQuotientBot

#check TopComb.ofQuotientBot
/--
info: 'TopComb.ofQuotientBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofQuotientBot

#check TopComb.freeFamilyEquiv
/--
info: 'TopComb.freeFamilyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.freeFamilyEquiv

#check TopComb.stabilizer_mem
/--
info: 'TopComb.stabilizer_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mem

#check TopComb.contractibleSpace_fixedPoints_milnorJoin
/--
info: 'TopComb.contractibleSpace_fixedPoints_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fixedPoints_milnorJoin

#check TopComb.fixedPoints_nonempty_iff
/--
info: 'TopComb.fixedPoints_nonempty_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_nonempty_iff

#check TopComb.contractibleSpace_fixedPoints_of_subconj
/--
info: 'TopComb.contractibleSpace_fixedPoints_of_subconj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fixedPoints_of_subconj

#check TopComb.contractibleSpace_fixedPoints
/--
info: 'TopComb.contractibleSpace_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_fixedPoints

#check TopComb.contractibleSpace_familyClassifyingSpace
/--
info: 'TopComb.contractibleSpace_familyClassifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractibleSpace_familyClassifyingSpace

#check TopComb.exists_equivariantHomotopic_const
/--
info: 'TopComb.exists_equivariantHomotopic_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomotopic_const

#check TopComb.pos_invFun_of_extend
/--
info: 'TopComb.pos_invFun_of_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_invFun_of_extend

#check TopComb.MilnorJoin.reindex
/--
info: 'TopComb.MilnorJoin.reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.reindex

#check TopComb.MilnorJoin.reindex_weight
/--
info: 'TopComb.MilnorJoin.reindex_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.reindex_weight

#check TopComb.MilnorJoin.reindex_weight_of_notMem
/--
info: 'TopComb.MilnorJoin.reindex_weight_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.reindex_weight_of_notMem

#check TopComb.MilnorJoin.reindex_label
/--
info: 'TopComb.MilnorJoin.reindex_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoin.reindex_label

#check TopComb.equivariantHomotopic_reindex
/--
info: 'TopComb.equivariantHomotopic_reindex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_reindex

#check TopComb.labelSet
/--
info: 'TopComb.labelSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.labelSet

#check TopComb.isOpen_labelSet
/--
info: 'TopComb.isOpen_labelSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_labelSet

#check TopComb.exists_numeration_orbitJoin
/--
info: 'TopComb.exists_numeration_orbitJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_numeration_orbitJoin

#check TopComb.pairFamily
/--
info: 'TopComb.pairFamily' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pairFamily

#check TopComb.MilnorJoinPair
/--
info: 'TopComb.MilnorJoinPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair

#check TopComb.MilnorJoinPair.pair
/--
info: 'TopComb.MilnorJoinPair.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.pair

#check TopComb.MilnorJoinPair.weight_false
/--
info: 'TopComb.MilnorJoinPair.weight_false' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.weight_false

#check TopComb.MilnorJoinPair.fst
/--
info: 'TopComb.MilnorJoinPair.fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fst

#check TopComb.MilnorJoinPair.snd
/--
info: 'TopComb.MilnorJoinPair.snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.snd

#check TopComb.MilnorJoinPair.ext'
/--
info: 'TopComb.MilnorJoinPair.ext'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.ext'

#check TopComb.MilnorJoinPair.continuous_pair
/--
info: 'TopComb.MilnorJoinPair.continuous_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_pair

#check TopComb.MilnorJoinPair.continuous_fst
/--
info: 'TopComb.MilnorJoinPair.continuous_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_fst

#check TopComb.MilnorJoinPair.continuous_snd
/--
info: 'TopComb.MilnorJoinPair.continuous_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.continuous_snd

#check TopComb.MilnorJoinPair.fst_smul
/--
info: 'TopComb.MilnorJoinPair.fst_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.fst_smul

#check TopComb.MilnorJoinPair.snd_smul
/--
info: 'TopComb.MilnorJoinPair.snd_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorJoinPair.snd_smul

#check TopComb.joinInr
/--
info: 'TopComb.joinInr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinInr

#check TopComb.sndSet
/--
info: 'TopComb.sndSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sndSet

#check TopComb.joinInr_comp_homotopic_id
/--
info: 'TopComb.joinInr_comp_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinInr_comp_homotopic_id

#check TopComb.joinMilnorJoinEquiv
/--
info: 'TopComb.joinMilnorJoinEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinMilnorJoinEquiv

#check TopComb.IsFamilyNumerable.joinPair
/--
info: 'TopComb.IsFamilyNumerable.joinPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.joinPair

#check TopComb.joinClassifyingEquiv
/--
info: 'TopComb.joinClassifyingEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinClassifyingEquiv
