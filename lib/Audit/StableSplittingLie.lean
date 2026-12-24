module

import TopComb.EquivariantHomotopy.StableSplittingLie.AdjacentSplitting
import TopComb.EquivariantHomotopy.StableSplittingLie.ClosedExhaustion
import TopComb.EquivariantHomotopy.StableSplittingLie.ConeInjective
import TopComb.EquivariantHomotopy.StableSplittingLie.FamilyExhaustion
import TopComb.EquivariantHomotopy.StableSplittingLie.FamilyInduction
import TopComb.EquivariantHomotopy.StableSplittingLie.FamilySplitting
import TopComb.EquivariantHomotopy.StableSplittingLie.FamilyUnion
import TopComb.EquivariantHomotopy.StableSplittingLie.FiniteComparison
import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPointHomotopy
import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPointInjective
import TopComb.EquivariantHomotopy.StableSplittingLie.FixedPoints
import TopComb.EquivariantHomotopy.StableSplittingLie.GradedWirthmullerLie
import TopComb.EquivariantHomotopy.StableSplittingLie.InducedFixedPoints
import TopComb.EquivariantHomotopy.StableSplittingLie.NormalizerExpansion
import TopComb.EquivariantHomotopy.StableSplittingLie.SplittingMap
import TopComb.EquivariantHomotopy.StableSplittingLie.SplittingTheorem
import TopComb.EquivariantHomotopy.StableSplittingLie.ThreeMapsLie
import TopComb.EquivariantHomotopy.StableSplittingLie.WeylFixedPoints
import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSplittingLie
import TopComb.EquivariantHomotopy.StableSplittingLie.WeylSuspensionLie
import TopComb.EquivariantHomotopy.StableSplittingLie.WeylTheoryLie

/-! The splitting of the equivariant stable homotopy groups of compact Lie groups; tom Dieck,
*Transformation Groups*, II (7.6), (7.7), p. 153–155. Each `#print axioms` is guarded to list only
Lean's three standard axioms. -/

#check @TopComb.map_conj_eq_conjPreimage
/--
info: 'TopComb.map_conj_eq_conjPreimage' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_eq_conjPreimage

#check @TopComb.IsOpenSubgroupFamily.mem_of_fixed
/--
info: 'TopComb.IsOpenSubgroupFamily.mem_of_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOpenSubgroupFamily.mem_of_fixed

#check @TopComb.IsAdjacentClosedFamily
/--
info: 'TopComb.IsAdjacentClosedFamily' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentClosedFamily

#check @TopComb.IsAdjacentClosedFamily.isClosed
/--
info: 'TopComb.IsAdjacentClosedFamily.isClosed' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentClosedFamily.isClosed

#check @TopComb.IsAdjacentClosedFamily.eq_of_le
/--
info: 'TopComb.IsAdjacentClosedFamily.eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentClosedFamily.eq_of_le

#check @TopComb.isFamilyClassifying_fixedPoints_of_maximal
/--
info: 'TopComb.isFamilyClassifying_fixedPoints_of_maximal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_fixedPoints_of_maximal

#check @TopComb.IsAdjacentClosedFamily.isConcentratedAt_cone
/--
info: 'TopComb.IsAdjacentClosedFamily.isConcentratedAt_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsAdjacentClosedFamily.isConcentratedAt_cone

#check @TopComb.HalfSmashClasses.toCone
/--
info: 'TopComb.HalfSmashClasses.toCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.toCone

#check @TopComb.bijective_cone_familySplittingLie
/--
info: 'TopComb.bijective_cone_familySplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_cone_familySplittingLie

#check @TopComb.Smash.isClosed_base
/--
info: 'TopComb.Smash.isClosed_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.isClosed_base

#check @TopComb.Smash.isClosedEmbedding_smashFun
/--
info: 'TopComb.Smash.isClosedEmbedding_smashFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.isClosedEmbedding_smashFun

#check @TopComb.isClosedEmbedding_repSmashMap
/--
info: 'TopComb.isClosedEmbedding_repSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_repSmashMap

#check @TopComb.locallyFinite_singleton_image
/--
info: 'TopComb.locallyFinite_singleton_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyFinite_singleton_image

#check @TopComb.Smash.locallyFinite_mk
/--
info: 'TopComb.Smash.locallyFinite_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.locallyFinite_mk

#check @TopComb.PointedEquivariantMap.exists_lift
/--
info: 'TopComb.PointedEquivariantMap.exists_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.exists_lift

#check @TopComb.PointedEquivariantMap.homotopic_of_range_subset
/--
info: 'TopComb.PointedEquivariantMap.homotopic_of_range_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedEquivariantMap.homotopic_of_range_subset

#check @TopComb.ClosedExhaustion
/--
info: 'TopComb.ClosedExhaustion' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion

#check @TopComb.ClosedExhaustion.incl
/--
info: 'TopComb.ClosedExhaustion.incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.incl

#check @TopComb.ClosedExhaustion.step
/--
info: 'TopComb.ClosedExhaustion.step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.step

#check @TopComb.ClosedExhaustion.incl_comp_step
/--
info: 'TopComb.ClosedExhaustion.incl_comp_step' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.incl_comp_step

#check @TopComb.ClosedExhaustion.locallyFinite
/--
info: 'TopComb.ClosedExhaustion.locallyFinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.locallyFinite

#check @TopComb.ClosedExhaustion.repIncl
/--
info: 'TopComb.ClosedExhaustion.repIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.repIncl

#check @TopComb.ClosedExhaustion.isClosedEmbedding_repIncl
/--
info: 'TopComb.ClosedExhaustion.isClosedEmbedding_repIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.isClosedEmbedding_repIncl

#check @TopComb.ClosedExhaustion.exists_subset_range
/--
info: 'TopComb.ClosedExhaustion.exists_subset_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_subset_range

#check @TopComb.ClosedExhaustion.comap
/--
info: 'TopComb.ClosedExhaustion.comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.comap

#check @TopComb.ClosedExhaustion.comapStage
/--
info: 'TopComb.ClosedExhaustion.comapStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.comapStage

#check @TopComb.ClosedExhaustion.incl_comp_comapStage
/--
info: 'TopComb.ClosedExhaustion.incl_comp_comapStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.incl_comp_comapStage

#check @TopComb.SphereHalfSmash.mk_eq_base_of_map
/--
info: 'TopComb.SphereHalfSmash.mk_eq_base_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.mk_eq_base_of_map

#check @TopComb.ClosedExhaustion.exists_subset_range_comap
/--
info: 'TopComb.ClosedExhaustion.exists_subset_range_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_subset_range_comap

#check @TopComb.ClosedExhaustion.exists_map_eq_of_subset_range
/--
info: 'TopComb.ClosedExhaustion.exists_map_eq_of_subset_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_map_eq_of_subset_range

#check @TopComb.ClosedExhaustion.exists_map_eq
/--
info: 'TopComb.ClosedExhaustion.exists_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_map_eq

#check @TopComb.ClosedExhaustion.exists_map_eq_comap
/--
info: 'TopComb.ClosedExhaustion.exists_map_eq_comap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_map_eq_comap

#check @TopComb.ClosedExhaustion.exists_map_eq_zero
/--
info: 'TopComb.ClosedExhaustion.exists_map_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_map_eq_zero

#check @TopComb.MappingCone.continuousSMul
/--
info: 'TopComb.MappingCone.continuousSMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MappingCone.continuousSMul

#check @TopComb.StableClassesOver.mapHom_injective_of_surjective
/--
info: 'TopComb.StableClassesOver.mapHom_injective_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_injective_of_surjective

#check @TopComb.IsFamilyNumerable.exists_closedExhaustion
/--
info: 'TopComb.IsFamilyNumerable.exists_closedExhaustion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFamilyNumerable.exists_closedExhaustion

#check @TopComb.IsClosedConjugacyRepresentatives
/--
info: 'TopComb.IsClosedConjugacyRepresentatives' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedConjugacyRepresentatives

#check @TopComb.isClosedConjugacyRepresentatives_iff
/--
info: 'TopComb.isClosedConjugacyRepresentatives_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedConjugacyRepresentatives_iff

#check @TopComb.SphereSourceSystem
/--
info: 'TopComb.SphereSourceSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSourceSystem

#check @TopComb.SphereSourceSystem.zeroSphere
/--
info: 'TopComb.SphereSourceSystem.zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSourceSystem.zeroSphere

#check @TopComb.SphereSourceSystem.suspension
/--
info: 'TopComb.SphereSourceSystem.suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereSourceSystem.suspension

#check @TopComb.SplittingSummandLie
/--
info: 'TopComb.SplittingSummandLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SplittingSummandLie

#check @TopComb.summandMapLie
/--
info: 'TopComb.summandMapLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandMapLie

#check @TopComb.summandMapLie_congr
/--
info: 'TopComb.summandMapLie_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandMapLie_congr

#check @TopComb.summandMapLie_of
/--
info: 'TopComb.summandMapLie_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandMapLie_of

#check @TopComb.summandMapLie_id
/--
info: 'TopComb.summandMapLie_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandMapLie_id

#check @TopComb.summandMapLie_summandMapLie
/--
info: 'TopComb.summandMapLie_summandMapLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summandMapLie_summandMapLie

#check @TopComb.surjective_summand_of_mem
/--
info: 'TopComb.surjective_summand_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_summand_of_mem

#check @TopComb.summand_eq_zero_of_notMem
/--
info: 'TopComb.summand_eq_zero_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.summand_eq_zero_of_notMem

#check @TopComb.exists_eq_of_add_summandMapLie
/--
info: 'TopComb.exists_eq_of_add_summandMapLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_of_add_summandMapLie

#check @TopComb.splittingSumLie
/--
info: 'TopComb.splittingSumLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingSumLie

#check @TopComb.splittingSumLie_of
/--
info: 'TopComb.splittingSumLie_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.splittingSumLie_of

#check @TopComb.map_splittingSumLie
/--
info: 'TopComb.map_splittingSumLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_splittingSumLie

#check @TopComb.FamilySplits
/--
info: 'TopComb.FamilySplits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilySplits

#check @TopComb.familySplits_empty
/--
info: 'TopComb.familySplits_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySplits_empty

#check @TopComb.bijective_splittingSumLie_of_equiv
/--
info: 'TopComb.bijective_splittingSumLie_of_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_splittingSumLie_of_equiv

#check @TopComb.FamilySplits.of_adjacent
/--
info: 'TopComb.FamilySplits.of_adjacent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilySplits.of_adjacent

#check @TopComb.NormalizerTangent
/--
info: 'TopComb.NormalizerTangent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent

#check @TopComb.NormalizerTangent.nonempty
/--
info: 'TopComb.NormalizerTangent.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.nonempty

#check @TopComb.SphereHalfSmash.continuousSMul_of_compactGroup
/--
info: 'TopComb.SphereHalfSmash.continuousSMul_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereHalfSmash.continuousSMul_of_compactGroup

#check @TopComb.HalfSmashClasses
/--
info: 'TopComb.HalfSmashClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses

#check @TopComb.HalfSmashClasses.map
/--
info: 'TopComb.HalfSmashClasses.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.map

#check @TopComb.HalfSmashClasses.map_id
/--
info: 'TopComb.HalfSmashClasses.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.map_id

#check @TopComb.HalfSmashClasses.map_map
/--
info: 'TopComb.HalfSmashClasses.map_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.map_map

#check @TopComb.HalfSmashClasses.map_congr
/--
info: 'TopComb.HalfSmashClasses.map_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.map_congr

#check @TopComb.HalfSmashClasses.bijective_map
/--
info: 'TopComb.HalfSmashClasses.bijective_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.bijective_map

#check @TopComb.HalfSmashClasses.eq_zero_of_isEmpty
/--
info: 'TopComb.HalfSmashClasses.eq_zero_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmashClasses.eq_zero_of_isEmpty

#check @TopComb.NormalizerTangent.compactSpace
/--
info: 'TopComb.NormalizerTangent.compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.compactSpace

#check @TopComb.NormalizerTangent.compactSpace_quotient
/--
info: 'TopComb.NormalizerTangent.compactSpace_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.compactSpace_quotient

#check @TopComb.NormalizerTangent.continuousSMul_source
/--
info: 'TopComb.NormalizerTangent.continuousSMul_source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.continuousSMul_source

#check @TopComb.familySplittingLie
/--
info: 'TopComb.familySplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySplittingLie

#check @TopComb.map_familySplittingLie
/--
info: 'TopComb.map_familySplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_familySplittingLie

#check @TopComb.conjPreimage_one
/--
info: 'TopComb.conjPreimage_one' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjPreimage_one

#check @TopComb.conjPreimage_conjPreimage
/--
info: 'TopComb.conjPreimage_conjPreimage' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjPreimage_conjPreimage

#check @TopComb.conjPreimage_strictMono
/--
info: 'TopComb.conjPreimage_strictMono' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conjPreimage_strictMono

#check @TopComb.isOpenSubgroupFamily_sUnion
/--
info: 'TopComb.isOpenSubgroupFamily_sUnion' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenSubgroupFamily_sUnion

#check @TopComb.IsClosedConjugacyRepresentatives.countable
/--
info: 'TopComb.IsClosedConjugacyRepresentatives.countable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedConjugacyRepresentatives.countable

#check @TopComb.IsClosedConjugacyRepresentatives.exists_representatives
/--
info: 'TopComb.IsClosedConjugacyRepresentatives.exists_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClosedConjugacyRepresentatives.exists_representatives

#check @TopComb.ClosedExhaustion.exists_stage_eq_zero
/--
info: 'TopComb.ClosedExhaustion.exists_stage_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.exists_stage_eq_zero

#check @TopComb.ClosedExhaustion.fixedPoints
/--
info: 'TopComb.ClosedExhaustion.fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.fixedPoints

#check @TopComb.prodFixedProj
/--
info: 'TopComb.prodFixedProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodFixedProj

#check @TopComb.ClosedExhaustion.stageProd
/--
info: 'TopComb.ClosedExhaustion.stageProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.stageProd

#check @TopComb.ClosedExhaustion.weylProdMap_comp_stageProd
/--
info: 'TopComb.ClosedExhaustion.weylProdMap_comp_stageProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedExhaustion.weylProdMap_comp_stageProd

#check @TopComb.exists_summandMapLie_eq
/--
info: 'TopComb.exists_summandMapLie_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_summandMapLie_eq

#check @TopComb.FamilySplits.iUnion
/--
info: 'TopComb.FamilySplits.iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilySplits.iUnion

#check @TopComb.FamilySplits.sUnion_chain
/--
info: 'TopComb.FamilySplits.sUnion_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FamilySplits.sUnion_chain

#check @TopComb.familySplits_isClosed
/--
info: 'TopComb.familySplits_isClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familySplits_isClosed

#check @TopComb.NormalizerTangent.discreteEquiv_wirthmuller
/--
info: 'TopComb.NormalizerTangent.discreteEquiv_wirthmuller' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.discreteEquiv_wirthmuller

#check @TopComb.inflSource
/--
info: 'TopComb.inflSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflSource

#check @TopComb.inflOrigin_eq_inflSource
/--
info: 'TopComb.inflOrigin_eq_inflSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inflOrigin_eq_inflSource

#check @TopComb.discreteEquiv_inflSource
/--
info: 'TopComb.discreteEquiv_inflSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteEquiv_inflSource

#check @TopComb.NormalizerTangent.splitting_eq_inflSource
/--
info: 'TopComb.NormalizerTangent.splitting_eq_inflSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.splitting_eq_inflSource

#check @TopComb.NormalizerTangent.discreteEquiv_splitting
/--
info: 'TopComb.NormalizerTangent.discreteEquiv_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.discreteEquiv_splitting

#check @TopComb.discreteEquiv_weylSplittingLie
/--
info: 'TopComb.discreteEquiv_weylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteEquiv_weylSplittingLie

#check @TopComb.bijective_weylSplittingSum_iff
/--
info: 'TopComb.bijective_weylSplittingSum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_weylSplittingSum_iff

#check @TopComb.IsRepresentationSphere
/--
info: 'TopComb.IsRepresentationSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRepresentationSphere

#check @TopComb.isGENR_fixedSaturation_onePoint
/--
info: 'TopComb.isGENR_fixedSaturation_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGENR_fixedSaturation_onePoint

#check @TopComb.homotopic_of_fixedPoints_homotopy
/--
info: 'TopComb.homotopic_of_fixedPoints_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_fixedPoints_homotopy

#check @TopComb.outerTime
/--
info: 'TopComb.outerTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerTime

#check @TopComb.innerTime
/--
info: 'TopComb.innerTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.innerTime

#check @TopComb.outerTime_zero
/--
info: 'TopComb.outerTime_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerTime_zero

#check @TopComb.outerTime_one
/--
info: 'TopComb.outerTime_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerTime_one

#check @TopComb.innerTime_zero
/--
info: 'TopComb.innerTime_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.innerTime_zero

#check @TopComb.innerTime_one
/--
info: 'TopComb.innerTime_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.innerTime_one

#check @TopComb.outerTime_or_innerTime
/--
info: 'TopComb.outerTime_or_innerTime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.outerTime_or_innerTime

#check @TopComb.homotopic_repSmashMap_of_fixedPoints
/--
info: 'TopComb.homotopic_repSmashMap_of_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_repSmashMap_of_fixedPoints

#check @TopComb.IsStableSphere
/--
info: 'TopComb.IsStableSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStableSphere

#check @TopComb.isStableSphere_zeroSphere
/--
info: 'TopComb.isStableSphere_zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStableSphere_zeroSphere

#check @TopComb.IsStableSphere.repSuspension
/--
info: 'TopComb.IsStableSphere.repSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsStableSphere.repSuspension

#check @TopComb.IsConcentratedAt
/--
info: 'TopComb.IsConcentratedAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentratedAt

#check @TopComb.IsConcentratedAt.smash
/--
info: 'TopComb.IsConcentratedAt.smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentratedAt.smash

#check @TopComb.IsConcentratedAt.contractibleSpace
/--
info: 'TopComb.IsConcentratedAt.contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsConcentratedAt.contractibleSpace

#check @TopComb.stableClassOver_eq_of_isFixedMap
/--
info: 'TopComb.stableClassOver_eq_of_isFixedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableClassOver_eq_of_isFixedMap

#check @TopComb.StableClassesOver.fixedPoints_resHom_injective
/--
info: 'TopComb.StableClassesOver.fixedPoints_resHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints_resHom_injective

#check @TopComb.AdmissibleReps.HasFixedReps
/--
info: 'TopComb.AdmissibleReps.HasFixedReps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.HasFixedReps

#check @TopComb.AdmissibleReps.hasFixedReps_continuous
/--
info: 'TopComb.AdmissibleReps.hasFixedReps_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.hasFixedReps_continuous

#check @TopComb.IsFixedMap.stableClassOver_eq
/--
info: 'TopComb.IsFixedMap.stableClassOver_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap.stableClassOver_eq

#check @TopComb.StableClassesOver.exists_fixedPoints
/--
info: 'TopComb.StableClassesOver.exists_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_fixedPoints

#check @TopComb.StableClassesOver.fixedPoints
/--
info: 'TopComb.StableClassesOver.fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints

#check @TopComb.StableClassesOver.fixedPoints_stableClassOver
/--
info: 'TopComb.StableClassesOver.fixedPoints_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints_stableClassOver

#check @TopComb.StableClassesOver.fixedPoints_mapHom
/--
info: 'TopComb.StableClassesOver.fixedPoints_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints_mapHom

#check @TopComb.StableClassesOver.fixedPoints_inflHom
/--
info: 'TopComb.StableClassesOver.fixedPoints_inflHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints_inflHom

#check @TopComb.StableClassesOver.fixedPoints_inflHom_self
/--
info: 'TopComb.StableClassesOver.fixedPoints_inflHom_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints_inflHom_self

#check @TopComb.StableClassesOver.toStableClasses_fixedPoints
/--
info: 'TopComb.StableClassesOver.toStableClasses_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.toStableClasses_fixedPoints

#check @TopComb.sphereSwap
/--
info: 'TopComb.sphereSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSwap

#check @TopComb.sphereSwap_mk
/--
info: 'TopComb.sphereSwap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSwap_mk

#check @TopComb.sphereSwap_sphereSwap
/--
info: 'TopComb.sphereSwap_sphereSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereSwap_sphereSwap

#check @TopComb.GradedStableClassesOver.swapSphere
/--
info: 'TopComb.GradedStableClassesOver.swapSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.swapSphere

#check @TopComb.GradedStableClassesOver.swapSphere_mk
/--
info: 'TopComb.GradedStableClassesOver.swapSphere_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.swapSphere_mk

#check @TopComb.GradedStableClassesOver.swapEquiv
/--
info: 'TopComb.GradedStableClassesOver.swapEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.swapEquiv

#check @TopComb.GradedStableClassesOver.sourceResEquiv
/--
info: 'TopComb.GradedStableClassesOver.sourceResEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.sourceResEquiv

#check @TopComb.GradedStableClassesOver.inducedSmashEquiv
/--
info: 'TopComb.GradedStableClassesOver.inducedSmashEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.inducedSmashEquiv

#check @TopComb.GradedStableClassesOver.wirthmullerCompactLie
/--
info: 'TopComb.GradedStableClassesOver.wirthmullerCompactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.wirthmullerCompactLie

#check @TopComb.Collapse.isClosedMap_mk
/--
info: 'TopComb.Collapse.isClosedMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.isClosedMap_mk

#check @TopComb.Collapse.isClosed_pt
/--
info: 'TopComb.Collapse.isClosed_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Collapse.isClosed_pt

#check @TopComb.PointedInduced.mem_basepointOrbit_iff
/--
info: 'TopComb.PointedInduced.mem_basepointOrbit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.mem_basepointOrbit_iff

#check @TopComb.PointedInduced.mk_eq_base_iff
/--
info: 'TopComb.PointedInduced.mk_eq_base_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.mk_eq_base_iff

#check @TopComb.PointedInduced.mk_eq_mk_iff
/--
info: 'TopComb.PointedInduced.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.mk_eq_mk_iff

#check @TopComb.PointedInduced.isClosed_basepointOrbit
/--
info: 'TopComb.PointedInduced.isClosed_basepointOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.isClosed_basepointOrbit

#check @TopComb.PointedInduced.isClosedEmbedding_mk_one
/--
info: 'TopComb.PointedInduced.isClosedEmbedding_mk_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.isClosedEmbedding_mk_one

#check @TopComb.isOpenQuotientMap_weylProj
/--
info: 'TopComb.isOpenQuotientMap_weylProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenQuotientMap_weylProj

#check @TopComb.continuousSMul_inflated_weylProj
/--
info: 'TopComb.continuousSMul_inflated_weylProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_inflated_weylProj

#check @TopComb.inducedModelLie
/--
info: 'TopComb.inducedModelLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inducedModelLie

#check @TopComb.originModel
/--
info: 'TopComb.originModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originModel

#check @TopComb.eventually_stabilizer_le_normalizer
/--
info: 'TopComb.eventually_stabilizer_le_normalizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_stabilizer_le_normalizer

#check @TopComb.radialExpand
/--
info: 'TopComb.radialExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialExpand

#check @TopComb.radialExpand_coe
/--
info: 'TopComb.radialExpand_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialExpand_coe

#check @TopComb.radialExpand_infty
/--
info: 'TopComb.radialExpand_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.radialExpand_infty

#check @TopComb.continuous_radialExpand
/--
info: 'TopComb.continuous_radialExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_radialExpand

#check @TopComb.continuous_supNorm
/--
info: 'TopComb.continuous_supNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_supNorm

#check @TopComb.exists_normalizerExpansion
/--
info: 'TopComb.exists_normalizerExpansion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normalizerExpansion

#check @TopComb.AdmissibleReps.continuous_le_comap_weylProj
/--
info: 'TopComb.AdmissibleReps.continuous_le_comap_weylProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.continuous_le_comap_weylProj

#check @TopComb.StableClassesOver.inflOrigin
/--
info: 'TopComb.StableClassesOver.inflOrigin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inflOrigin

#check @TopComb.StableClassesOver.splittingLie
/--
info: 'TopComb.StableClassesOver.splittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.splittingLie

#check @TopComb.StableClassesOver.splittingLie_apply
/--
info: 'TopComb.StableClassesOver.splittingLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.splittingLie_apply

#check @TopComb.StableClassesOver.mapHom_splittingLie
/--
info: 'TopComb.StableClassesOver.mapHom_splittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_splittingLie

#check @TopComb.StableClassesOver.splittingLie_mapHom
/--
info: 'TopComb.StableClassesOver.splittingLie_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.splittingLie_mapHom

#check @TopComb.StableClassesOver.eq_zero_of_fixed_tangent
/--
info: 'TopComb.StableClassesOver.eq_zero_of_fixed_tangent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.eq_zero_of_fixed_tangent

#check @TopComb.StableClassesOver.fixedPoints_splittingLie
/--
info: 'TopComb.StableClassesOver.fixedPoints_splittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.fixedPoints_splittingLie

#check @TopComb.isFamilyClassifying_isClosed_punit
/--
info: 'TopComb.isFamilyClassifying_isClosed_punit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFamilyClassifying_isClosed_punit

#check @TopComb.bijective_mapHom_deleteZeroSphere
/--
info: 'TopComb.bijective_mapHom_deleteZeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_mapHom_deleteZeroSphere

#check @TopComb.bijective_sphereWeylSplittingLie
/--
info: 'TopComb.bijective_sphereWeylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sphereWeylSplittingLie

#check @TopComb.bijective_sourceWeylSplittingLie
/--
info: 'TopComb.bijective_sourceWeylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_sourceWeylSplittingLie

#check @TopComb.weylSplittingSumLie
/--
info: 'TopComb.weylSplittingSumLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSplittingSumLie

#check @TopComb.bijective_weylSplittingSumLie
/--
info: 'TopComb.bijective_weylSplittingSumLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_weylSplittingSumLie

#check @TopComb.InducedSpace.halfSmashUnit
/--
info: 'TopComb.InducedSpace.halfSmashUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.halfSmashUnit

#check @TopComb.InducedSpace.ofHalfSmashAux
/--
info: 'TopComb.InducedSpace.ofHalfSmashAux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.ofHalfSmashAux

#check @TopComb.InducedSpace.ofHalfSmashAux_mk
/--
info: 'TopComb.InducedSpace.ofHalfSmashAux_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.ofHalfSmashAux_mk

#check @TopComb.InducedSpace.ofHalfSmash
/--
info: 'TopComb.InducedSpace.ofHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.ofHalfSmash

#check @TopComb.InducedSpace.ofHalfSmash_mk
/--
info: 'TopComb.InducedSpace.ofHalfSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.ofHalfSmash_mk

#check @TopComb.InducedSpace.toHalfSmash
/--
info: 'TopComb.InducedSpace.toHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.toHalfSmash

#check @TopComb.InducedSpace.toHalfSmash_mk
/--
info: 'TopComb.InducedSpace.toHalfSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.toHalfSmash_mk

#check @TopComb.InducedSpace.ofHalfSmash_toHalfSmash
/--
info: 'TopComb.InducedSpace.ofHalfSmash_toHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.ofHalfSmash_toHalfSmash

#check @TopComb.InducedSpace.toHalfSmash_ofHalfSmash
/--
info: 'TopComb.InducedSpace.toHalfSmash_ofHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InducedSpace.toHalfSmash_ofHalfSmash

#check @TopComb.NormalizerTangent.mapHom_wirthmuller_changeHom
/--
info: 'TopComb.NormalizerTangent.mapHom_wirthmuller_changeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.mapHom_wirthmuller_changeHom

#check @TopComb.repSmashMap_inducedSmash_mk
/--
info: 'TopComb.repSmashMap_inducedSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repSmashMap_inducedSmash_mk

#check @TopComb.NormalizerTangent.mapHom_wirthmuller_changeHom_sphere
/--
info: 'TopComb.NormalizerTangent.mapHom_wirthmuller_changeHom_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.mapHom_wirthmuller_changeHom_sphere

#check @TopComb.weylInclusionLie
/--
info: 'TopComb.weylInclusionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylInclusionLie

#check @TopComb.halfSmashEquivLie
/--
info: 'TopComb.halfSmashEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.halfSmashEquivLie

#check @TopComb.weylTransferLie
/--
info: 'TopComb.weylTransferLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylTransferLie

#check @TopComb.weylProjectionLie
/--
info: 'TopComb.weylProjectionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylProjectionLie

#check @TopComb.weylSplittingLie_eq_comp
/--
info: 'TopComb.weylSplittingLie_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSplittingLie_eq_comp

#check @TopComb.subgroupFixedPoints
/--
info: 'TopComb.subgroupFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupFixedPoints

#check @TopComb.weylFixedPoints
/--
info: 'TopComb.weylFixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedPoints

#check @TopComb.HalfSmash.free
/--
info: 'TopComb.HalfSmash.free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.free

#check @TopComb.HalfSmash.isClosed_base
/--
info: 'TopComb.HalfSmash.isClosed_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.isClosed_base

#check @TopComb.weylFixedPoints_weylSplittingLie
/--
info: 'TopComb.weylFixedPoints_weylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylFixedPoints_weylSplittingLie

#check @TopComb.bijective_toAddMonoid_of_bijective
/--
info: 'TopComb.bijective_toAddMonoid_of_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_toAddMonoid_of_bijective

#check @TopComb.HalfSmash.continuousSMul_of_compactGroup
/--
info: 'TopComb.HalfSmash.continuousSMul_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HalfSmash.continuousSMul_of_compactGroup

#check @TopComb.continuousSMul_trivialSuspension_of_compactGroup
/--
info: 'TopComb.continuousSMul_trivialSuspension_of_compactGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_trivialSuspension_of_compactGroup

#check @TopComb.NormalizerTangent.splitting
/--
info: 'TopComb.NormalizerTangent.splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.splitting

#check @TopComb.NormalizerTangent.splitting_mapHom
/--
info: 'TopComb.NormalizerTangent.splitting_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.splitting_mapHom

#check @TopComb.NormalizerTangent.continuousSMul_halfSmash
/--
info: 'TopComb.NormalizerTangent.continuousSMul_halfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.continuousSMul_halfSmash

#check @TopComb.NormalizerTangent.continuousSMul_sphereHalfSmash
/--
info: 'TopComb.NormalizerTangent.continuousSMul_sphereHalfSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.continuousSMul_sphereHalfSmash

#check @TopComb.sourceWeylSplittingLie
/--
info: 'TopComb.sourceWeylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sourceWeylSplittingLie

#check @TopComb.sphereWeylSplittingLie
/--
info: 'TopComb.sphereWeylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sphereWeylSplittingLie

#check @TopComb.weylSplittingLie
/--
info: 'TopComb.weylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSplittingLie

#check @TopComb.mapHom_weylSplittingLie
/--
info: 'TopComb.mapHom_weylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapHom_weylSplittingLie

#check @TopComb.LocalSection.project_smashInduced
/--
info: 'TopComb.LocalSection.project_smashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_smashInduced

#check @TopComb.swapSphere_negSmash
/--
info: 'TopComb.swapSphere_negSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.swapSphere_negSmash

#check @TopComb.StableClassesOver.projectHom_suspendHom
/--
info: 'TopComb.StableClassesOver.projectHom_suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_suspendHom

#check @TopComb.StableClassesOver.wirthmullerCompactLie_suspendHom
/--
info: 'TopComb.StableClassesOver.wirthmullerCompactLie_suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerCompactLie_suspendHom

#check @TopComb.NormalizerTangent.splitting_suspendHom
/--
info: 'TopComb.NormalizerTangent.splitting_suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.splitting_suspendHom

#check @TopComb.NormalizerTangent.mapHom_left_splitting
/--
info: 'TopComb.NormalizerTangent.mapHom_left_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.mapHom_left_splitting

#check @TopComb.NormalizerTangent.splitting_mapHom_comp
/--
info: 'TopComb.NormalizerTangent.splitting_mapHom_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.splitting_mapHom_comp

#check @TopComb.NormalizerTangent.mapHom_splitting
/--
info: 'TopComb.NormalizerTangent.mapHom_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NormalizerTangent.mapHom_splitting

#check @TopComb.suspendRight_weylSplittingLie
/--
info: 'TopComb.suspendRight_weylSplittingLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendRight_weylSplittingLie

#check @TopComb.GradedStableClassesOver.bijective_mapHom_of_isHomeomorph
/--
info: 'TopComb.GradedStableClassesOver.bijective_mapHom_of_isHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedStableClassesOver.bijective_mapHom_of_isHomeomorph

#check @TopComb.weylSphere_naturality'
/--
info: 'TopComb.weylSphere_naturality'' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylSphere_naturality'

#check @TopComb.weylTheoryLie
/--
info: 'TopComb.weylTheoryLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylTheoryLie

#check @TopComb.weylTransformationLie
/--
info: 'TopComb.weylTransformationLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weylTransformationLie

#check @TopComb.PointedGSpace.IsConeStable.inf
/--
info: 'TopComb.PointedGSpace.IsConeStable.inf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.IsConeStable.inf

#check @TopComb.IsWeylClass.inf_left
/--
info: 'TopComb.IsWeylClass.inf_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsWeylClass.inf_left

#check @TopComb.continuousActionSpaces
/--
info: 'TopComb.continuousActionSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousActionSpaces

#check @TopComb.isConeStable_continuousActionSpaces
/--
info: 'TopComb.isConeStable_continuousActionSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConeStable_continuousActionSpaces

#check @TopComb.isPairOf_compactHausdorff_continuousActionSpaces
/--
info: 'TopComb.isPairOf_compactHausdorff_continuousActionSpaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPairOf_compactHausdorff_continuousActionSpaces
