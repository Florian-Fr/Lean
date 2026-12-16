module

import TopComb.TransformationGroups.OrbitStructure
import TopComb.TransformationGroups.Pullback

/-! # Axiom audit of the library: orbit types, orbit structures and pull-backs

Prints the results on orbit types, orbit structures and pull-backs of `G`-spaces (Bredon,
*Introduction to Compact Transformation Groups*, Chapter I, Section 6(B) and Exercises 4, 5, 10,
11, and Lemma II.7.2) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/OrbitStructure.lean`. -/

#check TopComb.orbitType_mk_surjective
/-- info: 'TopComb.orbitType_mk_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_surjective

#check TopComb.toConjAct_smul_subgroup
/-- info: 'TopComb.toConjAct_smul_subgroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toConjAct_smul_subgroup

#check TopComb.orbitType_mk_eq_mk_iff
/-- info: 'TopComb.orbitType_mk_eq_mk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_eq_mk_iff

#check TopComb.eq_of_le_of_map_conj_eq
/-- info: 'TopComb.eq_of_le_of_map_conj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_le_of_map_conj_eq

#check TopComb.orbitTypeOf
/-- info: 'TopComb.orbitTypeOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf

#check TopComb.orbitTypeOf_smul
/-- info: 'TopComb.orbitTypeOf_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_smul

#check TopComb.orbitStructure
/-- info: 'TopComb.orbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitStructure

#check TopComb.orbitStructure_mk
/-- info: 'TopComb.orbitStructure_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitStructure_mk

#check TopComb.PreservesOrbitStructure
/-- info: 'TopComb.PreservesOrbitStructure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PreservesOrbitStructure

#check TopComb.quotient_mk_orbitRel_smul
/-- info: 'TopComb.quotient_mk_orbitRel_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotient_mk_orbitRel_smul

#check TopComb.orbitSpaceMap
/-- info: 'TopComb.orbitSpaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpaceMap

#check TopComb.orbitSpaceMap_mk
/-- info: 'TopComb.orbitSpaceMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitSpaceMap_mk

#check TopComb.continuous_orbitSpaceMap
/-- info: 'TopComb.continuous_orbitSpaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orbitSpaceMap

#check TopComb.preservesOrbitStructure_orbitSpaceMap_iff
/-- info: 'TopComb.preservesOrbitStructure_orbitSpaceMap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesOrbitStructure_orbitSpaceMap_iff

#check TopComb.stabilizer_le_stabilizer_apply
/-- info: 'TopComb.stabilizer_le_stabilizer_apply' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_le_stabilizer_apply

#check TopComb.injOn_orbit_iff_stabilizer_le
/-- info: 'TopComb.injOn_orbit_iff_stabilizer_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injOn_orbit_iff_stabilizer_le

#check TopComb.isOpenMap_orbitSpaceMap
/-- info: 'TopComb.isOpenMap_orbitSpaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_orbitSpaceMap

#check TopComb.stabilizer_eq_of_orbitTypeOf_eq
/-- info: 'TopComb.stabilizer_eq_of_orbitTypeOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_orbitTypeOf_eq

#check TopComb.preservesOrbitStructure_iff_stabilizer_eq
/-- info: 'TopComb.preservesOrbitStructure_iff_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesOrbitStructure_iff_stabilizer_eq

#check TopComb.preservesOrbitStructure_iff_forall_isEmbedding
/-- info: 'TopComb.preservesOrbitStructure_iff_forall_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preservesOrbitStructure_iff_forall_isEmbedding

#check TopComb.isOpenMap_of_isOpenMap_orbitSpaceMap
/-- info: 'TopComb.isOpenMap_of_isOpenMap_orbitSpaceMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenMap_of_isOpenMap_orbitSpaceMap

#check TopComb.exists_equivariantHomeomorph_of_stabilizer_le
/-- info: 'TopComb.exists_equivariantHomeomorph_of_stabilizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_of_stabilizer_le

#check TopComb.exists_equivariantHomeomorph_of_orbitRel_mk_eq
/-- info: 'TopComb.exists_equivariantHomeomorph_of_orbitRel_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_equivariantHomeomorph_of_orbitRel_mk_eq

#check TopComb.continuous_of_fixedPoints
/-- info: 'TopComb.continuous_of_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_fixedPoints

#check TopComb.Pullback
/-- info: 'TopComb.Pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback

#check TopComb.Pullback.instTopologicalSpace
/-- info: 'TopComb.Pullback.instTopologicalSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.instTopologicalSpace

#check TopComb.Pullback.instT2Space
/-- info: 'TopComb.Pullback.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.instT2Space

#check TopComb.Pullback.mk
/-- info: 'TopComb.Pullback.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.mk

#check TopComb.Pullback.fst
/-- info: 'TopComb.Pullback.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.fst

#check TopComb.Pullback.snd
/-- info: 'TopComb.Pullback.snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.snd

#check TopComb.Pullback.apply_fst
/-- info: 'TopComb.Pullback.apply_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.apply_fst

#check TopComb.Pullback.fst_mk
/-- info: 'TopComb.Pullback.fst_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.fst_mk

#check TopComb.Pullback.snd_mk
/-- info: 'TopComb.Pullback.snd_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.snd_mk

#check TopComb.Pullback.ext
/-- info: 'TopComb.Pullback.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.ext

#check TopComb.Pullback.instMulAction
/-- info: 'TopComb.Pullback.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.instMulAction

#check TopComb.Pullback.fst_smul
/-- info: 'TopComb.Pullback.fst_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.fst_smul

#check TopComb.Pullback.snd_smul
/-- info: 'TopComb.Pullback.snd_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.snd_smul

#check TopComb.Pullback.instContinuousSMul
/-- info: 'TopComb.Pullback.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.instContinuousSMul

#check TopComb.Pullback.sndEquivariantMap
/-- info: 'TopComb.Pullback.sndEquivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.sndEquivariantMap

#check TopComb.Pullback.coe_sndEquivariantMap
/-- info: 'TopComb.Pullback.coe_sndEquivariantMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.coe_sndEquivariantMap

#check TopComb.Pullback.stabilizer_eq
/-- info: 'TopComb.Pullback.stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.stabilizer_eq

#check TopComb.Pullback.orbitRel_iff
/-- info: 'TopComb.Pullback.orbitRel_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitRel_iff

#check TopComb.Pullback.fst_surjective
/-- info: 'TopComb.Pullback.fst_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.fst_surjective

#check TopComb.Pullback.isOpenMap_fst
/-- info: 'TopComb.Pullback.isOpenMap_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.isOpenMap_fst

#check TopComb.Pullback.orbitLift
/-- info: 'TopComb.Pullback.orbitLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitLift

#check TopComb.Pullback.orbitLift_bijective
/-- info: 'TopComb.Pullback.orbitLift_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitLift_bijective

#check TopComb.Pullback.orbitHomeomorph
/-- info: 'TopComb.Pullback.orbitHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitHomeomorph

#check TopComb.Pullback.orbitHomeomorph_mk
/-- info: 'TopComb.Pullback.orbitHomeomorph_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitHomeomorph_mk

#check TopComb.Pullback.orbitStructure_eq
/-- info: 'TopComb.Pullback.orbitStructure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitStructure_eq

#check TopComb.Pullback.orbitSpaceMap_snd
/-- info: 'TopComb.Pullback.orbitSpaceMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.orbitSpaceMap_snd

#check TopComb.Pullback.compactSpace
/-- info: 'TopComb.Pullback.compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.compactSpace

#check TopComb.Pullback.lift
/-- info: 'TopComb.Pullback.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.lift

#check TopComb.Pullback.fst_lift
/-- info: 'TopComb.Pullback.fst_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.fst_lift

#check TopComb.Pullback.snd_lift
/-- info: 'TopComb.Pullback.snd_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.snd_lift

#check TopComb.Pullback.existsUnique_lift
/-- info: 'TopComb.Pullback.existsUnique_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.existsUnique_lift

#check TopComb.Pullback.exists_equivariantHomeomorph_lift
/-- info: 'TopComb.Pullback.exists_equivariantHomeomorph_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pullback.exists_equivariantHomeomorph_lift
