module

import TopComb.EquivariantHomotopy.FamilyHomology.Additivity
import TopComb.EquivariantHomotopy.FamilyHomology.Adjacent
import TopComb.EquivariantHomotopy.FamilyHomology.Contraction
import TopComb.EquivariantHomotopy.FamilyHomology.Detection
import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointBijection
import TopComb.EquivariantHomotopy.FamilyHomology.FixedPointExtension
import TopComb.EquivariantHomotopy.FamilyHomology.Halo
import TopComb.EquivariantHomotopy.FamilyHomology.JoinModels
import TopComb.EquivariantHomotopy.FamilyHomology.JoinRetraction
import TopComb.EquivariantHomotopy.FamilyHomology.LongExact
import TopComb.EquivariantHomotopy.FamilyHomology.Models
import TopComb.EquivariantHomotopy.FamilyHomology.Orbits
import TopComb.EquivariantHomotopy.FamilyHomology.Pairs
import TopComb.EquivariantHomotopy.FamilyHomology.ParacompactNumerable
import TopComb.EquivariantHomotopy.FamilyHomology.QuotientJoin
import TopComb.EquivariantHomotopy.FamilyHomology.Relative
import TopComb.EquivariantHomotopy.FamilyHomology.SequenceModels
import TopComb.EquivariantHomotopy.FamilyHomology.SmashContraction
import TopComb.EquivariantHomotopy.FamilyHomology.SmashFixedPoints
import TopComb.EquivariantHomotopy.FamilyHomology.Theory
import TopComb.EquivariantHomotopy.FamilyHomology.Triple
import TopComb.EquivariantHomotopy.FamilyHomology.UnionModels

/-! # Axiom audit of `EquivariantHomotopy/FamilyHomology/`

Checks for the definitions and results on equivariant homology theories, classifying spaces of
families and fixed points that they depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with
`lake env lean -DautoImplicit=false -DwarningAsError=true Audit/FamilyHomology.lean`.
-/

/-! ## `Additivity.lean` -/

#check @TopComb.exact_directSum_map
/--
info: 'TopComb.exact_directSum_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_directSum_map

#check @TopComb.toAddMonoid_map_apply
/--
info: 'TopComb.toAddMonoid_map_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toAddMonoid_map_apply

#check @TopComb.LongExactSeq.directSum
/--
info: 'TopComb.LongExactSeq.directSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongExactSeq.directSum

#check @TopComb.GHomologyTheory.sigmaSub
/--
info: 'TopComb.GHomologyTheory.sigmaSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.sigmaSub

#check @TopComb.GHomologyTheory.sigmaPair
/--
info: 'TopComb.GHomologyTheory.sigmaPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.sigmaPair

#check @TopComb.GHomologyTheory.sigmaPairIncl
/--
info: 'TopComb.GHomologyTheory.sigmaPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.sigmaPairIncl

#check @TopComb.GHomologyTheory.IsAdditive.pair
/--
info: 'TopComb.GHomologyTheory.IsAdditive.pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.IsAdditive.pair

#check @TopComb.GHomologyTheory.IsAdditive.relative
/--
info: 'TopComb.GHomologyTheory.IsAdditive.relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.IsAdditive.relative

/-! ## `Adjacent.lean` -/

#check @TopComb.subconjugateFamily
/--
info: 'TopComb.subconjugateFamily' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subconjugateFamily

#check @TopComb.properSubconjugateFamily
/--
info: 'TopComb.properSubconjugateFamily' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSubconjugateFamily

#check @TopComb.properSubconjugateFamily_subset
/--
info: 'TopComb.properSubconjugateFamily_subset' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.properSubconjugateFamily_subset

#check @TopComb.self_mem_subconjugateFamily
/--
info: 'TopComb.self_mem_subconjugateFamily' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.self_mem_subconjugateFamily

#check @TopComb.orbitMapOfConj
/--
info: 'TopComb.orbitMapOfConj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitMapOfConj

#check @TopComb.GHomologyTheory.Hom.isIsoOver_carrier
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_carrier

#check @TopComb.GHomologyTheory.Hom.isIsoOn_of_adjacent
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_of_adjacent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_of_adjacent

/-! ## `Contraction.lean` -/

#check @TopComb.milnorWeight
/--
info: 'TopComb.milnorWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.milnorWeight

#check @TopComb.milnorWeight_nonneg
/--
info: 'TopComb.milnorWeight_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.milnorWeight_nonneg

#check @TopComb.hasSum_milnorWeight
/--
info: 'TopComb.hasSum_milnorWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSum_milnorWeight

#check @TopComb.joinCut
/--
info: 'TopComb.joinCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCut

#check @TopComb.continuous_joinCut
/--
info: 'TopComb.continuous_joinCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_joinCut

#check @TopComb.joinCut_smul
/--
info: 'TopComb.joinCut_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCut_smul

#check @TopComb.joinCut_eq_zero
/--
info: 'TopComb.joinCut_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinCut_eq_zero

#check @TopComb.exists_joinCut_eq_one
/--
info: 'TopComb.exists_joinCut_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_joinCut_eq_one

#check @TopComb.eventually_joinCut_eq_zero
/--
info: 'TopComb.eventually_joinCut_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_joinCut_eq_zero

#check @TopComb.exists_joinCut_locally_zero
/--
info: 'TopComb.exists_joinCut_locally_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_joinCut_locally_zero

#check @TopComb.contractionStage
/--
info: 'TopComb.contractionStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractionStage

#check @TopComb.contractionStage_succ_of_pos
/--
info: 'TopComb.contractionStage_succ_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractionStage_succ_of_pos

#check @TopComb.contractionStage_succ_of_zero
/--
info: 'TopComb.contractionStage_succ_of_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractionStage_succ_of_zero

#check @TopComb.continuous_contractionStage
/--
info: 'TopComb.continuous_contractionStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_contractionStage

#check @TopComb.contractionStage_eq_of_le
/--
info: 'TopComb.contractionStage_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractionStage_eq_of_le

#check @TopComb.exists_iterated_contraction
/--
info: 'TopComb.exists_iterated_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iterated_contraction

#check @TopComb.exists_orbit_contraction
/--
info: 'TopComb.exists_orbit_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbit_contraction

#check @TopComb.exists_classifying_contraction
/--
info: 'TopComb.exists_classifying_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_classifying_contraction

#check @TopComb.isClassifying_of_contraction
/--
info: 'TopComb.isClassifying_of_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClassifying_of_contraction

/-! ## `Detection.lean` -/

#check @TopComb.conjPreimage
/--
info: 'TopComb.conjPreimage' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjPreimage

#check @TopComb.mem_conjPreimage
/--
info: 'TopComb.mem_conjPreimage' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conjPreimage

#check @TopComb.isClosed_conjPreimage
/--
info: 'TopComb.isClosed_conjPreimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_conjPreimage

#check @TopComb.not_conj_lt_self
/--
info: 'TopComb.not_conj_lt_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_conj_lt_self

#check @TopComb.subconjugateFamily_diff
/--
info: 'TopComb.subconjugateFamily_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subconjugateFamily_diff

#check @TopComb.mem_subconjugateFamily_of_subconj
/--
info: 'TopComb.mem_subconjugateFamily_of_subconj' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_subconjugateFamily_of_subconj

#check @TopComb.mem_properSubconjugateFamily_of_subconj
/--
info: 'TopComb.mem_properSubconjugateFamily_of_subconj' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_properSubconjugateFamily_of_subconj

#check @TopComb.GHomologyTheory.Hom.isIsoOn_of_isFamilyPair
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_of_isFamilyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_of_isFamilyPair

/-! ## `FamilyPair.lean` -/

#check @TopComb.isGCofibration_of_deformation
/--
info: 'TopComb.isGCofibration_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCofibration_of_deformation

#check @TopComb.joinLeft
/--
info: 'TopComb.joinLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinLeft

#check @TopComb.joinShrink
/--
info: 'TopComb.joinShrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinShrink

#check @TopComb.joinShrink_le_one
/--
info: 'TopComb.joinShrink_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinShrink_le_one

#check @TopComb.pos_of_joinShrink_pos
/--
info: 'TopComb.pos_of_joinShrink_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_of_joinShrink_pos

#check @TopComb.lt_one_of_joinShrink_lt_one
/--
info: 'TopComb.lt_one_of_joinShrink_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lt_one_of_joinShrink_lt_one

#check @TopComb.weight_true_le_one
/--
info: 'TopComb.weight_true_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weight_true_le_one

#check @TopComb.joinDeformation
/--
info: 'TopComb.joinDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinDeformation

#check @TopComb.weight_joinDeformation
/--
info: 'TopComb.weight_joinDeformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weight_joinDeformation

#check @TopComb.isGCofibration_joinLeft
/--
info: 'TopComb.isGCofibration_joinLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCofibration_joinLeft

#check @TopComb.pos_of_mem_joinLeft
/--
info: 'TopComb.pos_of_mem_joinLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_of_mem_joinLeft

#check @TopComb.joinLeftFst
/--
info: 'TopComb.joinLeftFst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinLeftFst

#check @TopComb.joinLeftIncl
/--
info: 'TopComb.joinLeftIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinLeftIncl

#check @TopComb.joinLeftEquiv
/--
info: 'TopComb.joinLeftEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinLeftEquiv

#check @TopComb.familyPair
/--
info: 'TopComb.familyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyPair

#check @TopComb.isGCofibration_familyPair
/--
info: 'TopComb.isGCofibration_familyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGCofibration_familyPair

#check @TopComb.isFamilyPair_familyPair
/--
info: 'TopComb.isFamilyPair_familyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyPair_familyPair

#check @TopComb.IsFamilyClassifying.isFamilyPair_ofSpace
/--
info: 'TopComb.IsFamilyClassifying.isFamilyPair_ofSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.isFamilyPair_ofSpace

#check @TopComb.GHomologyTheory.isIsoOn_relativeMap_of_gHomotopic
/--
info: 'TopComb.GHomologyTheory.isIsoOn_relativeMap_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.isIsoOn_relativeMap_of_gHomotopic

#check @TopComb.GHomologyTheory.exists_iso_of_isFamilyPair
/--
info: 'TopComb.GHomologyTheory.exists_iso_of_isFamilyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exists_iso_of_isFamilyPair

#check @TopComb.GHomologyTheory.familyTheory
/--
info: 'TopComb.GHomologyTheory.familyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.familyTheory

#check @TopComb.GHomologyTheory.Hom.familyTheory
/--
info: 'TopComb.GHomologyTheory.Hom.familyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.familyTheory

#check @TopComb.GHomologyTheory.IsAdditive.familyTheory
/--
info: 'TopComb.GHomologyTheory.IsAdditive.familyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.IsAdditive.familyTheory

#check @TopComb.GHomologyTheory.projPair
/--
info: 'TopComb.GHomologyTheory.projPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.projPair

#check @TopComb.GHomologyTheory.d_map_projPair
/--
info: 'TopComb.GHomologyTheory.d_map_projPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.d_map_projPair

#check @TopComb.GHomologyTheory.projection
/--
info: 'TopComb.GHomologyTheory.projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.projection

#check @TopComb.GHomologyTheory.isIsoOn_projection
/--
info: 'TopComb.GHomologyTheory.isIsoOn_projection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.isIsoOn_projection

/-! ## `FixedPointBijection.lean` -/

#check @TopComb.exists_continuousMap_glue_closed
/--
info: 'TopComb.exists_continuousMap_glue_closed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMap_glue_closed

#check @TopComb.weylFixedPointsMap
/--
info: 'TopComb.weylFixedPointsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedPointsMap

#check @TopComb.weylFixedPointsMap_coe
/--
info: 'TopComb.weylFixedPointsMap_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedPointsMap_coe

#check @TopComb.fixedPointsClass
/--
info: 'TopComb.fixedPointsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsClass

#check @TopComb.fixedPointsClass_mk
/--
info: 'TopComb.fixedPointsClass_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsClass_mk

#check @TopComb.trivialIntervalAction
/--
info: 'TopComb.trivialIntervalAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialIntervalAction

#check @TopComb.cylinderSaturation
/--
info: 'TopComb.cylinderSaturation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cylinderSaturation

#check @TopComb.continuousSMul_trivialInterval
/--
info: 'TopComb.continuousSMul_trivialInterval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_trivialInterval

#check @TopComb.conjPreimage_eq_of_le
/--
info: 'TopComb.conjPreimage_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjPreimage_eq_of_le

#check @TopComb.stabilizer_eq_of_mem_fixedPoints_family
/--
info: 'TopComb.stabilizer_eq_of_mem_fixedPoints_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_eq_of_mem_fixedPoints_family

#check @TopComb.mem_normalizer_of_mem_fixedPoints
/--
info: 'TopComb.mem_normalizer_of_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_normalizer_of_mem_fixedPoints

#check @TopComb.stabilizer_mem_of_notMem_fixedSaturation
/--
info: 'TopComb.stabilizer_mem_of_notMem_fixedSaturation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_mem_of_notMem_fixedSaturation

#check @TopComb.fixedPointsClass_bijective
/--
info: 'TopComb.fixedPointsClass_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPointsClass_bijective

/-! ## `FixedPointExtension.lean` -/

#check @TopComb.fixedSaturation
/--
info: 'TopComb.fixedSaturation' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSaturation

#check @TopComb.mem_fixedSaturation
/--
info: 'TopComb.mem_fixedSaturation' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedSaturation

#check @TopComb.fixedPoints_subset_fixedSaturation
/--
info: 'TopComb.fixedPoints_subset_fixedSaturation' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedPoints_subset_fixedSaturation

#check @TopComb.isProperMap_smul_fixedPoints
/--
info: 'TopComb.isProperMap_smul_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isProperMap_smul_fixedPoints

#check @TopComb.isClosed_fixedSaturation
/--
info: 'TopComb.isClosed_fixedSaturation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_fixedSaturation

#check @TopComb.exists_saturation_extension
/--
info: 'TopComb.exists_saturation_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_saturation_extension

#check @TopComb.IsGNeighborhoodRetract
/--
info: 'TopComb.IsGNeighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGNeighborhoodRetract

#check @TopComb.complSub
/--
info: 'TopComb.complSub' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.complSub

#check @TopComb.exists_extension_of_neighborhoodRetract
/--
info: 'TopComb.exists_extension_of_neighborhoodRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_of_neighborhoodRetract

/-! ## `Halo.lean` -/

#check @TopComb.IsGHaloRetract
/--
info: 'TopComb.IsGHaloRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGHaloRetract

#check @TopComb.isGHaloRetract_bot
/--
info: 'TopComb.isGHaloRetract_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGHaloRetract_bot

#check @TopComb.GHomologyTheory.haloSub
/--
info: 'TopComb.GHomologyTheory.haloSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.haloSub

#check @TopComb.GHomologyTheory.bijective_map_within_of_halo
/--
info: 'TopComb.GHomologyTheory.bijective_map_within_of_halo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_within_of_halo

#check @TopComb.GHomologyTheory.bijective_map_within_of_halo'
/--
info: 'TopComb.GHomologyTheory.bijective_map_within_of_halo'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_within_of_halo'

/-! ## `JoinModels.lean` -/

#check @TopComb.SubgroupContractible
/--
info: 'TopComb.SubgroupContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible

#check @TopComb.SubgroupContractible.smul_eq
/--
info: 'TopComb.SubgroupContractible.smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.smul_eq

#check @TopComb.SubgroupContractible.trans
/--
info: 'TopComb.SubgroupContractible.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.trans

#check @TopComb.SubgroupContractible.join_right
/--
info: 'TopComb.SubgroupContractible.join_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.join_right

#check @TopComb.SubgroupContractible.join_left
/--
info: 'TopComb.SubgroupContractible.join_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.join_left

#check @TopComb.subgroupContractible_of_homotopic
/--
info: 'TopComb.subgroupContractible_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupContractible_of_homotopic

#check @TopComb.subgroupContractible_milnorJoin
/--
info: 'TopComb.subgroupContractible_milnorJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupContractible_milnorJoin

#check @TopComb.IsFamilyClassifying.subgroupContractible
/--
info: 'TopComb.IsFamilyClassifying.subgroupContractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.subgroupContractible

#check @TopComb.isFamilyClassifying_iff_contractible
/--
info: 'TopComb.isFamilyClassifying_iff_contractible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_iff_contractible

#check @TopComb.exists_parametricContraction
/--
info: 'TopComb.exists_parametricContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_parametricContraction

/-! ## `JoinRetraction.lean` -/

#check @TopComb.exists_continuousMap_glue
/--
info: 'TopComb.exists_continuousMap_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMap_glue

#check @TopComb.exists_continuousMap_glue₃
/--
info: 'TopComb.exists_continuousMap_glue₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousMap_glue₃

#check @TopComb.unitRamp
/--
info: 'TopComb.unitRamp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitRamp

#check @TopComb.continuous_unitRamp
/--
info: 'TopComb.continuous_unitRamp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_unitRamp

#check @TopComb.unitRamp_eq_zero
/--
info: 'TopComb.unitRamp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitRamp_eq_zero

#check @TopComb.unitRamp_eq_one
/--
info: 'TopComb.unitRamp_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitRamp_eq_one

#check @EquivariantHomotopic.of_continuousMap
/--
info: 'EquivariantHomotopic.of_continuousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms EquivariantHomotopic.of_continuousMap

#check @TopComb.ParametricContraction
/--
info: 'TopComb.ParametricContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction

#check @TopComb.ParametricContraction.homotopic
/--
info: 'TopComb.ParametricContraction.homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.homotopic

#check @TopComb.ParametricContraction.endMap
/--
info: 'TopComb.ParametricContraction.endMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.endMap

#check @TopComb.ParametricContraction.one_eq
/--
info: 'TopComb.ParametricContraction.one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.one_eq

#check @TopComb.ParametricContraction.exists_extension
/--
info: 'TopComb.ParametricContraction.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.exists_extension

#check @TopComb.ParametricContraction.exists_joinRetraction
/--
info: 'TopComb.ParametricContraction.exists_joinRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.exists_joinRetraction

#check @TopComb.ParametricContraction.shrink
/--
info: 'TopComb.ParametricContraction.shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.shrink

#check @TopComb.ParametricContraction.continuous_shrink
/--
info: 'TopComb.ParametricContraction.continuous_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.continuous_shrink

#check @TopComb.ParametricContraction.shrink_one
/--
info: 'TopComb.ParametricContraction.shrink_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.shrink_one

#check @TopComb.ParametricContraction.shrink_smul
/--
info: 'TopComb.ParametricContraction.shrink_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.shrink_smul

#check @TopComb.ParametricContraction.weight_shrink_zero
/--
info: 'TopComb.ParametricContraction.weight_shrink_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.weight_shrink_zero

#check @TopComb.ParametricContraction.exists_homotopic_formula
/--
info: 'TopComb.ParametricContraction.exists_homotopic_formula' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.exists_homotopic_formula

#check @TopComb.ParametricContraction.homotopic_of_homotopic_on_left
/--
info: 'TopComb.ParametricContraction.homotopic_of_homotopic_on_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ParametricContraction.homotopic_of_homotopic_on_left

/-! ## `LongExact.lean` -/

#check @TopComb.LongExactSeq
/--
info: 'TopComb.LongExactSeq' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongExactSeq

#check @TopComb.LongExactSeq.Hom
/--
info: 'TopComb.LongExactSeq.Hom' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongExactSeq.Hom

#check @TopComb.LongExactSeq.Hom.bijective_P
/--
info: 'TopComb.LongExactSeq.Hom.bijective_P' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongExactSeq.Hom.bijective_P

#check @TopComb.LongExactSeq.Hom.bijective_X
/--
info: 'TopComb.LongExactSeq.Hom.bijective_X' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongExactSeq.Hom.bijective_X

#check @TopComb.LongExactSeq.Hom.bijective_A
/--
info: 'TopComb.LongExactSeq.Hom.bijective_A' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LongExactSeq.Hom.bijective_A

#check @TopComb.bijective_of_retract
/--
info: 'TopComb.bijective_of_retract' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_of_retract

/-! ## `Models.lean` -/

#check @TopComb.IsFamilyClassifying
/--
info: 'TopComb.IsFamilyClassifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying

#check @TopComb.isFamilyClassifying_familyClassifyingSpace
/--
info: 'TopComb.isFamilyClassifying_familyClassifyingSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_familyClassifyingSpace

#check @TopComb.IsFamilyClassifying.isFamilyNumerable
/--
info: 'TopComb.IsFamilyClassifying.isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.isFamilyNumerable

#check @TopComb.IsFamilyClassifying.of_equiv
/--
info: 'TopComb.IsFamilyClassifying.of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.of_equiv

#check @TopComb.IsFamilyClassifying.nonempty_map
/--
info: 'TopComb.IsFamilyClassifying.nonempty_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.nonempty_map

#check @TopComb.IsFamilyClassifying.equivariantHomotopic
/--
info: 'TopComb.IsFamilyClassifying.equivariantHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.equivariantHomotopic

#check @TopComb.haloCut
/--
info: 'TopComb.haloCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.haloCut

#check @TopComb.continuous_haloCut
/--
info: 'TopComb.continuous_haloCut' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_haloCut

#check @TopComb.haloCut_eq_one
/--
info: 'TopComb.haloCut_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.haloCut_eq_one

#check @TopComb.haloCut_eq_zero
/--
info: 'TopComb.haloCut_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.haloCut_eq_zero

#check @TopComb.IsFamilyClassifying.exists_extension_of_halo
/--
info: 'TopComb.IsFamilyClassifying.exists_extension_of_halo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyClassifying.exists_extension_of_halo

#check @TopComb.IsGCofibration.isGHaloRetract
/--
info: 'TopComb.IsGCofibration.isGHaloRetract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGCofibration.isGHaloRetract

#check @TopComb.GTopPair.GHomotopic.trans
/--
info: 'TopComb.GTopPair.GHomotopic.trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic.trans

#check @TopComb.IsFamilyPair
/--
info: 'TopComb.IsFamilyPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair

#check @TopComb.IsFamilyPair.of_isGCofibration
/--
info: 'TopComb.IsFamilyPair.of_isGCofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.of_isGCofibration

#check @TopComb.IsFamilyPair.nonempty_hom
/--
info: 'TopComb.IsFamilyPair.nonempty_hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.nonempty_hom

#check @TopComb.IsFamilyPair.gHomotopic
/--
info: 'TopComb.IsFamilyPair.gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.gHomotopic

#check @TopComb.IsFamilyPair.exists_equivalence
/--
info: 'TopComb.IsFamilyPair.exists_equivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.exists_equivalence

/-! ## `Orbits.lean` -/

#check @TopComb.GHomologyTheory.Hom.IsIsoOver
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOver

#check @TopComb.GHomologyTheory.Hom.IsIsoOver.of_map
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOver.of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOver.of_map

#check @TopComb.GHomologyTheory.Hom.IsIsoOver.isIsoOn
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOver.isIsoOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOver.isIsoOn

#check @TopComb.GHomologyTheory.Hom.subInclusion
/--
info: 'TopComb.GHomologyTheory.Hom.subInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.subInclusion

#check @TopComb.GHomologyTheory.Hom.IsIsoOver.mono
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOver.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOver.mono

#check @TopComb.GHomologyTheory.Hom.preimageMap
/--
info: 'TopComb.GHomologyTheory.Hom.preimageMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.preimageMap

#check @TopComb.GHomologyTheory.Hom.isIsoOver_of_open_cover_two
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_of_open_cover_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_of_open_cover_two

#check @TopComb.GHomologyTheory.Hom.isIsoOver_of_disjoint_union
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_of_disjoint_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_of_disjoint_union

#check @TopComb.GHomologyTheory.Hom.coe_iSup_subMulAction
/--
info: 'TopComb.GHomologyTheory.Hom.coe_iSup_subMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.coe_iSup_subMulAction

#check @TopComb.GHomologyTheory.Hom.isIsoOver_iSup_of_disjoint
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_iSup_of_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_iSup_of_disjoint

#check @TopComb.GHomologyTheory.Hom.isIsoOver_sup
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_sup

#check @TopComb.GHomologyTheory.Hom.isIsoOver_bot
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_bot

#check @TopComb.GHomologyTheory.Hom.isIsoOver_iSup_lt
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_iSup_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_iSup_lt

#check @TopComb.GHomologyTheory.Hom.valueSub
/--
info: 'TopComb.GHomologyTheory.Hom.valueSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.valueSub

#check @TopComb.GHomologyTheory.Hom.isIsoOver_of_exhaustion
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_of_exhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_of_exhaustion

#check @TopComb.GHomologyTheory.Hom.isIsoOver_of_nat_partition
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_of_nat_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_of_nat_partition

#check @TopComb.GHomologyTheory.Hom.isIsoOver_of_isFamilyNumerable
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOver_of_isFamilyNumerable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOver_of_isFamilyNumerable

/-! ## `Pairs.lean` -/

#check @TopComb.GTopPair
/--
info: 'TopComb.GTopPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair

#check @TopComb.GTopPair.continuousSMul_subMulAction
/--
info: 'TopComb.GTopPair.continuousSMul_subMulAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.continuousSMul_subMulAction

#check @TopComb.GTopPair.Hom
/--
info: 'TopComb.GTopPair.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.Hom

#check @TopComb.GTopPair.hom_ext
/--
info: 'TopComb.GTopPair.hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.hom_ext

#check @TopComb.GTopPair.id_toMap_apply
/--
info: 'TopComb.GTopPair.id_toMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.id_toMap_apply

#check @TopComb.GTopPair.comp_toMap_apply
/--
info: 'TopComb.GTopPair.comp_toMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.comp_toMap_apply

#check @TopComb.GTopPair.ofSpace
/--
info: 'TopComb.GTopPair.ofSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.ofSpace

#check @TopComb.GTopPair.ofMap
/--
info: 'TopComb.GTopPair.ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.ofMap

#check @TopComb.GTopPair.subMap
/--
info: 'TopComb.GTopPair.subMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subMap

#check @TopComb.GTopPair.absSub
/--
info: 'TopComb.GTopPair.absSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.absSub

#check @TopComb.GTopPair.absSpace
/--
info: 'TopComb.GTopPair.absSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.absSpace

#check @TopComb.GTopPair.inclMap
/--
info: 'TopComb.GTopPair.inclMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.inclMap

#check @TopComb.GTopPair.preimageSub
/--
info: 'TopComb.GTopPair.preimageSub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.preimageSub

#check @TopComb.GTopPair.mem_preimageSub
/--
info: 'TopComb.GTopPair.mem_preimageSub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.mem_preimageSub

#check @TopComb.GTopPair.fromSub
/--
info: 'TopComb.GTopPair.fromSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.fromSub

#check @TopComb.GTopPair.toPair
/--
info: 'TopComb.GTopPair.toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.toPair

#check @TopComb.GTopPair.subToSpace
/--
info: 'TopComb.GTopPair.subToSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subToSpace

#check @TopComb.GTopPair.spaceToPair
/--
info: 'TopComb.GTopPair.spaceToPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.spaceToPair

#check @TopComb.GTopPair.GHomotopic
/--
info: 'TopComb.GTopPair.GHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic

#check @TopComb.GTopPair.GHomotopic.refl
/--
info: 'TopComb.GTopPair.GHomotopic.refl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic.refl

#check @TopComb.GTopPair.GHomotopic.symm
/--
info: 'TopComb.GTopPair.GHomotopic.symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic.symm

#check @TopComb.GTopPair.GHomotopic.ofMap
/--
info: 'TopComb.GTopPair.GHomotopic.ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic.ofMap

#check @TopComb.GTopPair.within
/--
info: 'TopComb.GTopPair.within' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.within

#check @TopComb.GTopPair.withinMap
/--
info: 'TopComb.GTopPair.withinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.withinMap

#check @TopComb.GTopPair.withinToPair
/--
info: 'TopComb.GTopPair.withinToPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.withinToPair

#check @TopComb.GTopPair.withinIncl
/--
info: 'TopComb.GTopPair.withinIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.withinIncl

#check @TopComb.GTopPair.gHomotopic_withinMap
/--
info: 'TopComb.GTopPair.gHomotopic_withinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.gHomotopic_withinMap

/-! ## `ParacompactNumerable.lean` -/

#check @TopComb.exists_orbit_toQuotient
/--
info: 'TopComb.exists_orbit_toQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbit_toQuotient

#check @TopComb.isFamilyNumerable_of_paracompactSpace
/--
info: 'TopComb.isFamilyNumerable_of_paracompactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_of_paracompactSpace

#check @TopComb.exists_invariant_urysohn
/--
info: 'TopComb.exists_invariant_urysohn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_urysohn

/-! ## `MilnorQuotientJoin.lean` -/

#check @TopComb.joinRamp
/--
info: 'TopComb.joinRamp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinRamp

#check @TopComb.continuous_joinRamp
/--
info: 'TopComb.continuous_joinRamp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_joinRamp

#check @TopComb.joinRamp_nonneg
/--
info: 'TopComb.joinRamp_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinRamp_nonneg

#check @TopComb.joinRamp_le_one
/--
info: 'TopComb.joinRamp_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinRamp_le_one

#check @TopComb.joinRamp_eq_zero
/--
info: 'TopComb.joinRamp_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinRamp_eq_zero

#check @TopComb.joinRamp_eq_one
/--
info: 'TopComb.joinRamp_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinRamp_eq_one

#check @TopComb.rampWeight
/--
info: 'TopComb.rampWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampWeight

#check @TopComb.rampWeight_mem
/--
info: 'TopComb.rampWeight_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampWeight_mem

#check @TopComb.pos_of_rampWeight
/--
info: 'TopComb.pos_of_rampWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pos_of_rampWeight

#check @TopComb.lt_one_of_rampWeight
/--
info: 'TopComb.lt_one_of_rampWeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lt_one_of_rampWeight

#check @TopComb.rampJoin
/--
info: 'TopComb.rampJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampJoin

#check @TopComb.rampJoin_zero
/--
info: 'TopComb.rampJoin_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampJoin_zero

#check @TopComb.rampJoin_eq_self
/--
info: 'TopComb.rampJoin_eq_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampJoin_eq_self

#check @TopComb.rampJoin_smul
/--
info: 'TopComb.rampJoin_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampJoin_smul

#check @TopComb.joinPoint
/--
info: 'TopComb.joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPoint

#check @TopComb.rampJoin_joinPoint
/--
info: 'TopComb.rampJoin_joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rampJoin_joinPoint

#check @TopComb.joinPoint_eq
/--
info: 'TopComb.joinPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPoint_eq

#check @TopComb.joinPoint_surjective
/--
info: 'TopComb.joinPoint_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joinPoint_surjective

#check @TopComb.MilnorQuotientJoin
/--
info: 'TopComb.MilnorQuotientJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MilnorQuotientJoin

#check @TopComb.toQuotientJoin
/--
info: 'TopComb.toQuotientJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toQuotientJoin

#check @TopComb.ofQuotientJoin
/--
info: 'TopComb.ofQuotientJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofQuotientJoin

#check @TopComb.continuous_joinPoint
/--
info: 'TopComb.continuous_joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_joinPoint

#check @TopComb.quotientJoinPoint
/--
info: 'TopComb.quotientJoinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientJoinPoint

#check @TopComb.isQuotientMap_quotientJoinPoint
/--
info: 'TopComb.isQuotientMap_quotientJoinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isQuotientMap_quotientJoinPoint

#check @TopComb.continuous_rampJoin
/--
info: 'TopComb.continuous_rampJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rampJoin

#check @TopComb.continuous_rampJoin_quotientJoin
/--
info: 'TopComb.continuous_rampJoin_quotientJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rampJoin_quotientJoin

#check @TopComb.continuous_rampJoin_toQuotientJoin
/--
info: 'TopComb.continuous_rampJoin_toQuotientJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_rampJoin_toQuotientJoin

#check @TopComb.quotientJoinEquiv
/--
info: 'TopComb.quotientJoinEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientJoinEquiv

/-! ## `Relative.lean` -/

#check @TopComb.GTopPair.prodSub
/--
info: 'TopComb.GTopPair.prodSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodSub

#check @TopComb.GTopPair.mem_prodSub
/--
info: 'TopComb.GTopPair.mem_prodSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.mem_prodSub

#check @TopComb.GTopPair.prodPair
/--
info: 'TopComb.GTopPair.prodPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodPair

#check @TopComb.GTopPair.prodMap
/--
info: 'TopComb.GTopPair.prodMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodMap

#check @TopComb.GTopPair.prodRight
/--
info: 'TopComb.GTopPair.prodRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.prodRight

#check @TopComb.GTopPair.GHomotopic.prodMap_right
/--
info: 'TopComb.GTopPair.GHomotopic.prodMap_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic.prodMap_right

#check @TopComb.GTopPair.GHomotopic.prodMap_left
/--
info: 'TopComb.GTopPair.GHomotopic.prodMap_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.GHomotopic.prodMap_left

#check @TopComb.GTopPair.leftSub
/--
info: 'TopComb.GTopPair.leftSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.leftSub

#check @TopComb.GTopPair.rightSub
/--
info: 'TopComb.GTopPair.rightSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.rightSub

#check @TopComb.GTopPair.leftSub_le
/--
info: 'TopComb.GTopPair.leftSub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.leftSub_le

#check @TopComb.GTopPair.rightSub_le
/--
info: 'TopComb.GTopPair.rightSub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.rightSub_le

#check @TopComb.GTopPair.leftExcision
/--
info: 'TopComb.GTopPair.leftExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.leftExcision

#check @TopComb.GTopPair.rightExcision
/--
info: 'TopComb.GTopPair.rightExcision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.rightExcision

#check @TopComb.GHomologyTheory.bijective_map_excision
/--
info: 'TopComb.GHomologyTheory.bijective_map_excision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_excision

#check @TopComb.GHomologyTheory.leftExcisionEquiv
/--
info: 'TopComb.GHomologyTheory.leftExcisionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.leftExcisionEquiv

#check @TopComb.GHomologyTheory.rightExcisionEquiv
/--
info: 'TopComb.GHomologyTheory.rightExcisionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.rightExcisionEquiv

#check @TopComb.GHomologyTheory.relativeD
/--
info: 'TopComb.GHomologyTheory.relativeD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.relativeD

#check @TopComb.GHomologyTheory.boundary
/--
info: 'TopComb.GHomologyTheory.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.boundary

#check @TopComb.GHomologyTheory.map_leftExcision_relativeD
/--
info: 'TopComb.GHomologyTheory.map_leftExcision_relativeD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_leftExcision_relativeD

#check @TopComb.GHomologyTheory.map_rightExcision_boundary
/--
info: 'TopComb.GHomologyTheory.map_rightExcision_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_rightExcision_boundary

#check @TopComb.GHomologyTheory.relativeD_naturality
/--
info: 'TopComb.GHomologyTheory.relativeD_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.relativeD_naturality

#check @TopComb.GHomologyTheory.boundary_naturality
/--
info: 'TopComb.GHomologyTheory.boundary_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.boundary_naturality

#check @TopComb.GHomologyTheory.exact_boundary_map
/--
info: 'TopComb.GHomologyTheory.exact_boundary_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_boundary_map

#check @TopComb.GHomologyTheory.exact_map_map_relative
/--
info: 'TopComb.GHomologyTheory.exact_map_map_relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_map_relative

#check @TopComb.GHomologyTheory.exact_map_boundary
/--
info: 'TopComb.GHomologyTheory.exact_map_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_boundary

#check @TopComb.GHomologyTheory.exact_relativeD_map
/--
info: 'TopComb.GHomologyTheory.exact_relativeD_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_relativeD_map

#check @TopComb.GHomologyTheory.exact_map_map_right
/--
info: 'TopComb.GHomologyTheory.exact_map_map_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_map_right

#check @TopComb.GHomologyTheory.exact_map_relativeD
/--
info: 'TopComb.GHomologyTheory.exact_map_relativeD' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_relativeD

#check @TopComb.GHomologyTheory.relative
/--
info: 'TopComb.GHomologyTheory.relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.relative

#check @TopComb.GHomologyTheory.relativeMap
/--
info: 'TopComb.GHomologyTheory.relativeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.relativeMap

#check @TopComb.GHomologyTheory.relativeMap_eq_of_gHomotopic
/--
info: 'TopComb.GHomologyTheory.relativeMap_eq_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.relativeMap_eq_of_gHomotopic

#check @TopComb.GHomologyTheory.Hom.app_map
/--
info: 'TopComb.GHomologyTheory.Hom.app_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.app_map

#check @TopComb.GHomologyTheory.Hom.app_tripleδ
/--
info: 'TopComb.GHomologyTheory.Hom.app_tripleδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.app_tripleδ

#check @TopComb.GHomologyTheory.Hom.relative
/--
info: 'TopComb.GHomologyTheory.Hom.relative' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.relative

#check @TopComb.GHomologyTheory.Hom.relative_isIsoOn_iff
/--
info: 'TopComb.GHomologyTheory.Hom.relative_isIsoOn_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.relative_isIsoOn_iff

/-! ## `SequenceModels.lean` -/

#check @TopComb.exists_sequence_limit
/--
info: 'TopComb.exists_sequence_limit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sequence_limit

#check @TopComb.continuous_of_sequence
/--
info: 'TopComb.continuous_of_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_of_sequence

#check @TopComb.continuousOn_of_sequence
/--
info: 'TopComb.continuousOn_of_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_of_sequence

#check @TopComb.continuous_homotopy_of_sequence
/--
info: 'TopComb.continuous_homotopy_of_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_homotopy_of_sequence

#check @TopComb.subgroupContractible_sequence
/--
info: 'TopComb.subgroupContractible_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupContractible_sequence

#check @TopComb.exists_function_of_sequence
/--
info: 'TopComb.exists_function_of_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_function_of_sequence

#check @TopComb.isFamilyClassifying_iUnion
/--
info: 'TopComb.isFamilyClassifying_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_iUnion

/-! ## `SmashContraction.lean` -/

#check @TopComb.Collapse.exists_descend_self
/--
info: 'TopComb.Collapse.exists_descend_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.exists_descend_self

#check @TopComb.PairSmash
/--
info: 'TopComb.PairSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PairSmash

#check @TopComb.IsFamilyPair.exists_contraction
/--
info: 'TopComb.IsFamilyPair.exists_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.exists_contraction

#check @TopComb.IsFamilyPair.exists_smash_contraction
/--
info: 'TopComb.IsFamilyPair.exists_smash_contraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.exists_smash_contraction

#check @TopComb.IsFamilyPair.exists_smash_parametricContraction
/--
info: 'TopComb.IsFamilyPair.exists_smash_parametricContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyPair.exists_smash_parametricContraction

/-! ## `SmashFixedPoints.lean` -/

#check @TopComb.pointedClassesCongr
/--
info: 'TopComb.pointedClassesCongr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedClassesCongr

#check @TopComb.fixedBasepoint
/--
info: 'TopComb.fixedBasepoint' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedBasepoint

#check @TopComb.smul_fixedBasepoint
/--
info: 'TopComb.smul_fixedBasepoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_fixedBasepoint

#check @TopComb.FixedSmash
/--
info: 'TopComb.FixedSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedSmash

#check @TopComb.smashFixedInclFun
/--
info: 'TopComb.smashFixedInclFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFixedInclFun

#check @TopComb.continuous_smashFixedInclFun
/--
info: 'TopComb.continuous_smashFixedInclFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_smashFixedInclFun

#check @TopComb.smashFixedInclFun_mem
/--
info: 'TopComb.smashFixedInclFun_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFixedInclFun_mem

#check @TopComb.smashFixedMap
/--
info: 'TopComb.smashFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFixedMap

#check @TopComb.smashFixedMap_bijective
/--
info: 'TopComb.smashFixedMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFixedMap_bijective

#check @TopComb.isClosedMap_smashFixedMap
/--
info: 'TopComb.isClosedMap_smashFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedMap_smashFixedMap

#check @TopComb.smashFixedPointsHomeomorph
/--
info: 'TopComb.smashFixedPointsHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFixedPointsHomeomorph

#check @TopComb.smashFixedPointsClass
/--
info: 'TopComb.smashFixedPointsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashFixedPointsClass

/-! ## `Theory.lean` -/

#check @TopComb.continuousSMul_sigma_of_forall
/--
info: 'TopComb.continuousSMul_sigma_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_sigma_of_forall

#check @TopComb.GHomologyTheory
/--
info: 'TopComb.GHomologyTheory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory

#check @TopComb.GHomologyTheory.map
/--
info: 'TopComb.GHomologyTheory.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map

#check @TopComb.GHomologyTheory.d
/--
info: 'TopComb.GHomologyTheory.d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.d

#check @TopComb.GHomologyTheory.map_id
/--
info: 'TopComb.GHomologyTheory.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_id

#check @TopComb.GHomologyTheory.map_map
/--
info: 'TopComb.GHomologyTheory.map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_map

#check @TopComb.GHomologyTheory.d_map
/--
info: 'TopComb.GHomologyTheory.d_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.d_map

#check @TopComb.GHomologyTheory.map_eq_of_gHomotopic
/--
info: 'TopComb.GHomologyTheory.map_eq_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_eq_of_gHomotopic

#check @TopComb.GHomologyTheory.exact_d_map
/--
info: 'TopComb.GHomologyTheory.exact_d_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_d_map

#check @TopComb.GHomologyTheory.exact_map_map
/--
info: 'TopComb.GHomologyTheory.exact_map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_map

#check @TopComb.GHomologyTheory.exact_map_d
/--
info: 'TopComb.GHomologyTheory.exact_map_d' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_d

#check @TopComb.GHomologyTheory.map_map_of_gHomotopic
/--
info: 'TopComb.GHomologyTheory.map_map_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_map_of_gHomotopic

#check @TopComb.GHomologyTheory.bijective_map_of_gHomotopic
/--
info: 'TopComb.GHomologyTheory.bijective_map_of_gHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_of_gHomotopic

#check @TopComb.GHomologyTheory.bijective_map_of_inverse
/--
info: 'TopComb.GHomologyTheory.bijective_map_of_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_of_inverse

#check @TopComb.GHomologyTheory.sigmaSpace
/--
info: 'TopComb.GHomologyTheory.sigmaSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.sigmaSpace

#check @TopComb.GHomologyTheory.sigmaIncl
/--
info: 'TopComb.GHomologyTheory.sigmaIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.sigmaIncl

#check @TopComb.GHomologyTheory.IsAdditive
/--
info: 'TopComb.GHomologyTheory.IsAdditive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.IsAdditive

#check @TopComb.GHomologyTheory.longExactSeq
/--
info: 'TopComb.GHomologyTheory.longExactSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.longExactSeq

#check @TopComb.GHomologyTheory.Hom
/--
info: 'TopComb.GHomologyTheory.Hom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom

#check @TopComb.GHomologyTheory.Hom.id
/--
info: 'TopComb.GHomologyTheory.Hom.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.id

#check @TopComb.GHomologyTheory.Hom.comp
/--
info: 'TopComb.GHomologyTheory.Hom.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.comp

#check @TopComb.GHomologyTheory.Hom.naturality_apply
/--
info: 'TopComb.GHomologyTheory.Hom.naturality_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.naturality_apply

#check @TopComb.GHomologyTheory.Hom.IsIsoOn
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOn

#check @TopComb.GHomologyTheory.Hom.longExactHom
/--
info: 'TopComb.GHomologyTheory.Hom.longExactHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.longExactHom

#check @TopComb.GHomologyTheory.Hom.isIsoOn_pair
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_pair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_pair

#check @TopComb.GHomologyTheory.Hom.isIsoOn_space
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_space' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_space

#check @TopComb.GHomologyTheory.Hom.isIsoOn_sub
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_sub

#check @TopComb.GHomologyTheory.Hom.IsIsoOn.of_retract
/--
info: 'TopComb.GHomologyTheory.Hom.IsIsoOn.of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.IsIsoOn.of_retract

#check @TopComb.GHomologyTheory.Hom.isIsoOn_within_iff
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_within_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_within_iff

#check @TopComb.GHomologyTheory.Hom.isIsoOn_of_isOpen_union
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_of_isOpen_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_of_isOpen_union

#check @TopComb.GHomologyTheory.Hom.isIsoOn_sigma
/--
info: 'TopComb.GHomologyTheory.Hom.isIsoOn_sigma' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.Hom.isIsoOn_sigma

/-! ## `Triple.lean` -/

#check @TopComb.exact_triple_middle
/--
info: 'TopComb.exact_triple_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_triple_middle

#check @TopComb.exact_triple_right
/--
info: 'TopComb.exact_triple_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_triple_right

#check @TopComb.exact_triple_left
/--
info: 'TopComb.exact_triple_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_triple_left

#check @TopComb.GHomologyTheory.subsingleton_of_sub_eq_top
/--
info: 'TopComb.GHomologyTheory.subsingleton_of_sub_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.subsingleton_of_sub_eq_top

#check @TopComb.GTopPair.changeSub
/--
info: 'TopComb.GTopPair.changeSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.changeSub

#check @TopComb.GTopPair.subIncl
/--
info: 'TopComb.GTopPair.subIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.subIncl

#check @TopComb.GTopPair.withinSubMap
/--
info: 'TopComb.GTopPair.withinSubMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.withinSubMap

#check @TopComb.GHomologyTheory.tripleδ
/--
info: 'TopComb.GHomologyTheory.tripleδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.tripleδ

#check @TopComb.GHomologyTheory.withinδ
/--
info: 'TopComb.GHomologyTheory.withinδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.withinδ

#check @TopComb.GHomologyTheory.bijective_map_withinSubMap
/--
info: 'TopComb.GHomologyTheory.bijective_map_withinSubMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.bijective_map_withinSubMap

#check @TopComb.GHomologyTheory.map_subIncl_withinSubMap
/--
info: 'TopComb.GHomologyTheory.map_subIncl_withinSubMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_subIncl_withinSubMap

#check @TopComb.GHomologyTheory.exact_withinδ
/--
info: 'TopComb.GHomologyTheory.exact_withinδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_withinδ

#check @TopComb.GHomologyTheory.exact_map_subIncl
/--
info: 'TopComb.GHomologyTheory.exact_map_subIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_map_subIncl

#check @TopComb.GHomologyTheory.exact_toPair_withinδ
/--
info: 'TopComb.GHomologyTheory.exact_toPair_withinδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_toPair_withinδ

#check @TopComb.GHomologyTheory.map_fromSub_comp_subIncl
/--
info: 'TopComb.GHomologyTheory.map_fromSub_comp_subIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_fromSub_comp_subIncl

#check @TopComb.GHomologyTheory.map_changeSub_withinToPair
/--
info: 'TopComb.GHomologyTheory.map_changeSub_withinToPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_changeSub_withinToPair

#check @TopComb.GHomologyTheory.map_withinToPair_toPair
/--
info: 'TopComb.GHomologyTheory.map_withinToPair_toPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.map_withinToPair_toPair

#check @TopComb.GHomologyTheory.exact_tripleδ_incl
/--
info: 'TopComb.GHomologyTheory.exact_tripleδ_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_tripleδ_incl

#check @TopComb.GHomologyTheory.exact_incl_proj
/--
info: 'TopComb.GHomologyTheory.exact_incl_proj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_incl_proj

#check @TopComb.GHomologyTheory.exact_proj_tripleδ
/--
info: 'TopComb.GHomologyTheory.exact_proj_tripleδ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.exact_proj_tripleδ

#check @TopComb.GHomologyTheory.tripleδ_naturality
/--
info: 'TopComb.GHomologyTheory.tripleδ_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GHomologyTheory.tripleδ_naturality

/-! ## `UnionModels.lean` -/

#check @TopComb.IsGCofibration.exists_strong_halo
/--
info: 'TopComb.IsGCofibration.exists_strong_halo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGCofibration.exists_strong_halo

#check @TopComb.isFamilyNumerable_of_countable_cover
/--
info: 'TopComb.isFamilyNumerable_of_countable_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyNumerable_of_countable_cover

#check @TopComb.restrictSubgroupFamily
/--
info: 'TopComb.restrictSubgroupFamily' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.restrictSubgroupFamily

#check @TopComb.IsOpenSubgroupFamily
/--
info: 'TopComb.IsOpenSubgroupFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenSubgroupFamily

#check @TopComb.IsFamilyNumerable.restrict
/--
info: 'TopComb.IsFamilyNumerable.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.restrict

#check @TopComb.SubgroupContractible.restrict
/--
info: 'TopComb.SubgroupContractible.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SubgroupContractible.restrict

#check @TopComb.traceSub
/--
info: 'TopComb.traceSub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceSub

#check @TopComb.mem_traceSub
/--
info: 'TopComb.mem_traceSub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_traceSub

#check @TopComb.exists_concat
/--
info: 'TopComb.exists_concat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_concat

#check @TopComb.exists_strong_deformation
/--
info: 'TopComb.exists_strong_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_strong_deformation

#check @TopComb.subgroupContractible_union
/--
info: 'TopComb.subgroupContractible_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupContractible_union

#check @TopComb.subgroupContractible_union_of_mem
/--
info: 'TopComb.subgroupContractible_union_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupContractible_union_of_mem

#check @TopComb.exists_function_of_strong_halo
/--
info: 'TopComb.exists_function_of_strong_halo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_function_of_strong_halo

#check @TopComb.traceSwap
/--
info: 'TopComb.traceSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.traceSwap

#check @TopComb.isFamilyClassifying_union
/--
info: 'TopComb.isFamilyClassifying_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_union
