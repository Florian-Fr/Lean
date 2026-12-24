module

import TopComb.EquivariantHomotopy.WirthmullerLie.CompactExtension
import TopComb.EquivariantHomotopy.WirthmullerLie.CompactLieGroups
import TopComb.EquivariantHomotopy.WirthmullerLie.ExponentialSection
import TopComb.EquivariantHomotopy.WirthmullerLie.IndexNeighbourhoods
import TopComb.EquivariantHomotopy.WirthmullerLie.InducedMaps
import TopComb.EquivariantHomotopy.WirthmullerLie.InducedSphereMaps
import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitDifferential
import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTransfer
import TopComb.EquivariantHomotopy.WirthmullerLie.OrbitTube
import TopComb.EquivariantHomotopy.WirthmullerLie.OriginInclusion
import TopComb.EquivariantHomotopy.WirthmullerLie.RescaledSections
import TopComb.EquivariantHomotopy.WirthmullerLie.RestrictedCofinality
import TopComb.EquivariantHomotopy.WirthmullerLie.StableProjection
import TopComb.EquivariantHomotopy.WirthmullerLie.StemInductionLie
import TopComb.EquivariantHomotopy.WirthmullerLie.SuspendedMaps
import TopComb.EquivariantHomotopy.WirthmullerLie.TangentRepresentation
import TopComb.EquivariantHomotopy.WirthmullerLie.TubeCollapse
import TopComb.EquivariantHomotopy.WirthmullerLie.TubeCriterion
import TopComb.EquivariantHomotopy.WirthmullerLie.UnstableInverse
import TopComb.EquivariantHomotopy.WirthmullerLie.UnstableMaps
import TopComb.EquivariantHomotopy.WirthmullerLie.WirthmullerIsomorphism

/-! The Wirthmüller isomorphism and the transfer of an orbit for compact Lie groups; tom Dieck,
*Transformation Groups*, II (6.13), (6.14), p. 147–151, and IV (2.15), p. 244. Each `#print axioms`
is guarded to list only Lean's three standard axioms. -/

#check @TopComb.extendBy
/--
info: 'TopComb.extendBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendBy

#check @TopComb.extendBy_apply
/--
info: 'TopComb.extendBy_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendBy_apply

#check @TopComb.extendBy_of_notMem
/--
info: 'TopComb.extendBy_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.extendBy_of_notMem

#check @TopComb.forall_extendBy
/--
info: 'TopComb.forall_extendBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_extendBy

#check @TopComb.continuous_extendBy
/--
info: 'TopComb.continuous_extendBy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_extendBy

#check @TopComb.continuous_onePoint_of_norm
/--
info: 'TopComb.continuous_onePoint_of_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_onePoint_of_norm

#check @TopComb.fracPoint
/--
info: 'TopComb.fracPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracPoint

#check @TopComb.fracPoint_of_pos
/--
info: 'TopComb.fracPoint_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracPoint_of_pos

#check @TopComb.fracPoint_of_nonpos
/--
info: 'TopComb.fracPoint_of_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracPoint_of_nonpos

#check @TopComb.fracPoint_one
/--
info: 'TopComb.fracPoint_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracPoint_one

#check @TopComb.eventually_lt_div
/--
info: 'TopComb.eventually_lt_div' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_lt_div

#check @TopComb.continuous_fracPoint
/--
info: 'TopComb.continuous_fracPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_fracPoint

#check @TopComb.ballExpand
/--
info: 'TopComb.ballExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpand

#check @TopComb.ballExpand_of_lt
/--
info: 'TopComb.ballExpand_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpand_of_lt

#check @TopComb.ballExpand_of_le
/--
info: 'TopComb.ballExpand_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpand_of_le

#check @TopComb.ballExpand_zero
/--
info: 'TopComb.ballExpand_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpand_zero

#check @TopComb.continuous_ballExpand
/--
info: 'TopComb.continuous_ballExpand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ballExpand

#check @TopComb.fracPoint_smul
/--
info: 'TopComb.fracPoint_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fracPoint_smul

#check @TopComb.ballExpand_smul
/--
info: 'TopComb.ballExpand_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpand_smul

#check @TopComb.ballExpand_neg
/--
info: 'TopComb.ballExpand_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballExpand_neg

#check @TopComb.exists_complexRep_isotropy
/--
info: 'TopComb.exists_complexRep_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complexRep_isotropy

#check @TopComb.IsTangentSection
/--
info: 'TopComb.IsTangentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTangentSection

#check @TopComb.exists_common_orbitTube
/--
info: 'TopComb.exists_common_orbitTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_common_orbitTube

#check @TopComb.exists_orbitTube_of_isotropy
/--
info: 'TopComb.exists_orbitTube_of_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitTube_of_isotropy

#check @TopComb.exists_isTangentSection
/--
info: 'TopComb.exists_isTangentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTangentSection

#check @TopComb.StableClassesOver.continuous_le_comap_subtype
/--
info: 'TopComb.StableClassesOver.continuous_le_comap_subtype' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.continuous_le_comap_subtype

#check @TopComb.StableClassesOver.projectHom_eq_of_isTangentSection
/--
info: 'TopComb.StableClassesOver.projectHom_eq_of_isTangentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_eq_of_isTangentSection

#check @TopComb.StableClassesOver.wirthmullerCompactLie
/--
info: 'TopComb.StableClassesOver.wirthmullerCompactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerCompactLie

#check @TopComb.StableClassesOver.projectHom_wirthmullerCompactLie
/--
info: 'TopComb.StableClassesOver.projectHom_wirthmullerCompactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_wirthmullerCompactLie

#check @TopComb.StableClassesOver.bijective_projectHom_of_isTangentSection
/--
info: 'TopComb.StableClassesOver.bijective_projectHom_of_isTangentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_projectHom_of_isTangentSection

#check @TopComb.StableClassesOver.wirthmullerCompactLie_stableClassOver
/--
info: 'TopComb.StableClassesOver.wirthmullerCompactLie_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerCompactLie_stableClassOver

#check @TopComb.StableClassesOver.tubeClass_eq_of_isTangentSection
/--
info: 'TopComb.StableClassesOver.tubeClass_eq_of_isTangentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.tubeClass_eq_of_isTangentSection

#check @TopComb.StableClassesOver.wirthmullerCompactLie_mapHom
/--
info: 'TopComb.StableClassesOver.wirthmullerCompactLie_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerCompactLie_mapHom

#check @TopComb.isOpen_lieExp_image
/--
info: 'TopComb.isOpen_lieExp_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_lieExp_image

#check @TopComb.injective_orbitDifferential_comp
/--
info: 'TopComb.injective_orbitDifferential_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_orbitDifferential_comp

#check @TopComb.orbitDifferential_comp_smul
/--
info: 'TopComb.orbitDifferential_comp_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitDifferential_comp_smul

#check @TopComb.exists_orbitTube_lieExp
/--
info: 'TopComb.exists_orbitTube_lieExp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitTube_lieExp

#check @TopComb.exists_normal_representation
/--
info: 'TopComb.exists_normal_representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_normal_representation

#check @TopComb.isOpen_image_and_continuousOn
/--
info: 'TopComb.isOpen_image_and_continuousOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_image_and_continuousOn

#check @TopComb.IndexNeighbourhood
/--
info: 'TopComb.IndexNeighbourhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexNeighbourhood

#check @TopComb.IndexNeighbourhood.continuousOn_map
/--
info: 'TopComb.IndexNeighbourhood.continuousOn_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexNeighbourhood.continuousOn_map

#check @TopComb.IndexNeighbourhood.sphereFixedDegree_eq
/--
info: 'TopComb.IndexNeighbourhood.sphereFixedDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexNeighbourhood.sphereFixedDegree_eq

#check @TopComb.IndexNeighbourhood.sphereFixedDegree_eq_of_range
/--
info: 'TopComb.IndexNeighbourhood.sphereFixedDegree_eq_of_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IndexNeighbourhood.sphereFixedDegree_eq_of_range

#check @TopComb.RetractionData.indexNeighbourhood
/--
info: 'TopComb.RetractionData.indexNeighbourhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RetractionData.indexNeighbourhood

#check @TopComb.PointedInduced.exists_mk_eq
/--
info: 'TopComb.PointedInduced.exists_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.exists_mk_eq

#check @TopComb.PointedInduced.lift
/--
info: 'TopComb.PointedInduced.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.lift

#check @TopComb.PointedInduced.lift_mk
/--
info: 'TopComb.PointedInduced.lift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.lift_mk

#check @TopComb.PointedInduced.lift_base
/--
info: 'TopComb.PointedInduced.lift_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.lift_base

#check @TopComb.PointedInduced.continuous_prod_iff
/--
info: 'TopComb.PointedInduced.continuous_prod_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.continuous_prod_iff

#check @TopComb.PointedInduced.continuous_lift_prod
/--
info: 'TopComb.PointedInduced.continuous_lift_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.continuous_lift_prod

#check @TopComb.PointedInduced.unit
/--
info: 'TopComb.PointedInduced.unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.unit

#check @TopComb.PointedInduced.unit_apply
/--
info: 'TopComb.PointedInduced.unit_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.unit_apply

#check @TopComb.LocalSection.param
/--
info: 'TopComb.LocalSection.param' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.param

#check @TopComb.LocalSection.sectionExtend
/--
info: 'TopComb.LocalSection.sectionExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.sectionExtend

#check @TopComb.LocalSection.fibre_param
/--
info: 'TopComb.LocalSection.fibre_param' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.fibre_param

#check @TopComb.LocalSection.sectionExtend_apply
/--
info: 'TopComb.LocalSection.sectionExtend_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.sectionExtend_apply

#check @TopComb.LocalSection.section_cases
/--
info: 'TopComb.LocalSection.section_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.section_cases

#check @TopComb.LocalSection.sectionExtend_mul
/--
info: 'TopComb.LocalSection.sectionExtend_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.sectionExtend_mul

#check @TopComb.LocalSection.sectionExtend_smul
/--
info: 'TopComb.LocalSection.sectionExtend_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.sectionExtend_smul

#check @TopComb.LocalSection.sectionExtend_base
/--
info: 'TopComb.LocalSection.sectionExtend_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.sectionExtend_base

#check @TopComb.LocalSection.isOpen_param_image
/--
info: 'TopComb.LocalSection.isOpen_param_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.isOpen_param_image

#check @TopComb.LocalSection.continuous_sectionExtend
/--
info: 'TopComb.LocalSection.continuous_sectionExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.continuous_sectionExtend

#check @TopComb.LocalSection.inducedMap
/--
info: 'TopComb.LocalSection.inducedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.inducedMap

#check @TopComb.LocalSection.inducedMap_mk
/--
info: 'TopComb.LocalSection.inducedMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.inducedMap_mk

#check @TopComb.LocalSection.inducedMap_of_forall_ne
/--
info: 'TopComb.LocalSection.inducedMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.inducedMap_of_forall_ne

#check @TopComb.LocalSection.inducedMap_homotopic
/--
info: 'TopComb.LocalSection.inducedMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.inducedMap_homotopic

#check @TopComb.LocalSection.project
/--
info: 'TopComb.LocalSection.project' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project

#check @TopComb.LocalSection.project_mk
/--
info: 'TopComb.LocalSection.project_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_mk

#check @TopComb.LocalSection.project_of_forall_ne
/--
info: 'TopComb.LocalSection.project_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_of_forall_ne

#check @TopComb.smashInduced_mul
/--
info: 'TopComb.smashInduced_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashInduced_mul

#check @TopComb.smashInducedExtend
/--
info: 'TopComb.smashInducedExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashInducedExtend

#check @TopComb.smashInducedExtend_mk
/--
info: 'TopComb.smashInducedExtend_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashInducedExtend_mk

#check @TopComb.homotopic_of_smashInduced
/--
info: 'TopComb.homotopic_of_smashInduced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_smashInduced

#check @TopComb.continuousSMul_sphereZero
/--
info: 'TopComb.continuousSMul_sphereZero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_sphereZero

#check @TopComb.OrbitTube.inducedSphereMap
/--
info: 'TopComb.OrbitTube.inducedSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedSphereMap

#check @TopComb.OrbitTube.assocInv_mk_zeroPoint
/--
info: 'TopComb.OrbitTube.assocInv_mk_zeroPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.assocInv_mk_zeroPoint

#check @TopComb.OrbitTube.inducedSphereMap_mk
/--
info: 'TopComb.OrbitTube.inducedSphereMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedSphereMap_mk

#check @TopComb.OrbitTube.inducedSphereMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.inducedSphereMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedSphereMap_of_forall_ne

#check @TopComb.OrbitTube.inducedSphereMap_coe
/--
info: 'TopComb.OrbitTube.inducedSphereMap_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedSphereMap_coe

#check @TopComb.OrbitTube.tubeProd
/--
info: 'TopComb.OrbitTube.tubeProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tubeProd

#check @TopComb.OrbitTube.tubeDomain
/--
info: 'TopComb.OrbitTube.tubeDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tubeDomain

#check @TopComb.OrbitTube.isClosedMap_tubeProd
/--
info: 'TopComb.OrbitTube.isClosedMap_tubeProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.isClosedMap_tubeProd

#check @TopComb.OrbitTube.exists_of_tubeProd_eq
/--
info: 'TopComb.OrbitTube.exists_of_tubeProd_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.exists_of_tubeProd_eq

#check @TopComb.OrbitTube.isOpen_tubeProd_image
/--
info: 'TopComb.OrbitTube.isOpen_tubeProd_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.isOpen_tubeProd_image

#check @TopComb.OrbitTube.inducedSet
/--
info: 'TopComb.OrbitTube.inducedSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedSet

#check @TopComb.OrbitTube.inducedRetr
/--
info: 'TopComb.OrbitTube.inducedRetr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedRetr

#check @TopComb.OrbitTube.inducedRetr_tubeProd
/--
info: 'TopComb.OrbitTube.inducedRetr_tubeProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.inducedRetr_tubeProd

#check @TopComb.OrbitTube.indexNeighbourhood
/--
info: 'TopComb.OrbitTube.indexNeighbourhood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.indexNeighbourhood

#check @TopComb.OrbitTube.sphereFixedDegree_inducedSphereMap
/--
info: 'TopComb.OrbitTube.sphereFixedDegree_inducedSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sphereFixedDegree_inducedSphereMap

#check @TopComb.actionHom
/--
info: 'TopComb.actionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionHom

#check @TopComb.actionHom_apply
/--
info: 'TopComb.actionHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.actionHom_apply

#check @TopComb.continuous_actionHom
/--
info: 'TopComb.continuous_actionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_actionHom

#check @TopComb.exists_isCompl_of_compactSpace
/--
info: 'TopComb.exists_isCompl_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isCompl_of_compactSpace

#check @TopComb.contMDiff_actionHom
/--
info: 'TopComb.contMDiff_actionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contMDiff_actionHom

#check @TopComb.orbitDifferential
/--
info: 'TopComb.orbitDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitDifferential

#check @TopComb.contDiff_actionHom_lieExp
/--
info: 'TopComb.contDiff_actionHom_lieExp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contDiff_actionHom_lieExp

#check @TopComb.hasDerivAt_orbitDifferential
/--
info: 'TopComb.hasDerivAt_orbitDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_orbitDifferential

#check @TopComb.hasDerivAt_orbitDifferential_of_eq
/--
info: 'TopComb.hasDerivAt_orbitDifferential_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasDerivAt_orbitDifferential_of_eq

#check @TopComb.orbitDifferential_eq_zero_iff
/--
info: 'TopComb.orbitDifferential_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitDifferential_eq_zero_iff

#check @TopComb.orbitDifferential_Ad
/--
info: 'TopComb.orbitDifferential_Ad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitDifferential_Ad

#check @TopComb.PointedInduced.act
/--
info: 'TopComb.PointedInduced.act' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.act

#check @TopComb.PointedInduced.act_mk
/--
info: 'TopComb.PointedInduced.act_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.act_mk

#check @TopComb.PointedInduced.act_inducedMap
/--
info: 'TopComb.PointedInduced.act_inducedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.act_inducedMap

#check @TopComb.repClassesMap_assocClasses
/--
info: 'TopComb.repClassesMap_assocClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.repClassesMap_assocClasses

#check @TopComb.OrbitTube.wirthmullerMap_of_collapse
/--
info: 'TopComb.OrbitTube.wirthmullerMap_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_of_collapse

#check @TopComb.OrbitTube.suspendedMap_originMap_mk
/--
info: 'TopComb.OrbitTube.suspendedMap_originMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap_originMap_mk

#check @TopComb.OrbitTube.suspendedMap_of_collapse
/--
info: 'TopComb.OrbitTube.suspendedMap_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap_of_collapse

#check @TopComb.OrbitTube.suspendedMap_of_collapse_eq_base
/--
info: 'TopComb.OrbitTube.suspendedMap_of_collapse_eq_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap_of_collapse_eq_base

#check @TopComb.OrbitTube.suspendedMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.suspendedMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap_of_forall_ne

#check @TopComb.OrbitTube.orbitTransferMap
/--
info: 'TopComb.OrbitTube.orbitTransferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitTransferMap

#check @TopComb.OrbitTube.orbitTransferMap_mk
/--
info: 'TopComb.OrbitTube.orbitTransferMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitTransferMap_mk

#check @TopComb.OrbitTube.orbitTransferMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.orbitTransferMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitTransferMap_of_forall_ne

#check @TopComb.OrbitTube.orbitMap
/--
info: 'TopComb.OrbitTube.orbitMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap

#check @TopComb.OrbitTube.orbitMap_mk
/--
info: 'TopComb.OrbitTube.orbitMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap_mk

#check @TopComb.OrbitTube.orbitMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.orbitMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap_of_forall_ne

#check @TopComb.OrbitTube.orbitMap_restrict
/--
info: 'TopComb.OrbitTube.orbitMap_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.orbitMap_restrict

#check @TopComb.StableClassesOver.orbitTransferLie
/--
info: 'TopComb.StableClassesOver.orbitTransferLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie

#check @TopComb.StableClassesOver.orbitTransferLie_apply
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_apply

#check @TopComb.StableClassesOver.orbitTransferLie_stableClassOver
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_stableClassOver

#check @TopComb.StableClassesOver.orbitTransferLie_inducedEquivOfIsClosed
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_inducedEquivOfIsClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_inducedEquivOfIsClosed

#check @TopComb.StableClassesOver.orbitTransferLie_mapHom
/--
info: 'TopComb.StableClassesOver.orbitTransferLie_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.orbitTransferLie_mapHom

#check @TopComb.StableClassesOver.discreteEquiv_orbitTransferLie
/--
info: 'TopComb.StableClassesOver.discreteEquiv_orbitTransferLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.discreteEquiv_orbitTransferLie

#check @TopComb.UnitBall
/--
info: 'TopComb.UnitBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitBall

#check @TopComb.compactSpace_unitBall
/--
info: 'TopComb.compactSpace_unitBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.compactSpace_unitBall

#check @TopComb.PointedInduced.apply_eq_of_mk_eq
/--
info: 'TopComb.PointedInduced.apply_eq_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedInduced.apply_eq_of_mk_eq

#check @TopComb.LocalSection
/--
info: 'TopComb.LocalSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection

#check @TopComb.LocalSection.continuous
/--
info: 'TopComb.LocalSection.continuous' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.continuous

#check @TopComb.LocalSection.map_smul_mul
/--
info: 'TopComb.LocalSection.map_smul_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.map_smul_mul

#check @TopComb.LocalSection.eq_and_eq
/--
info: 'TopComb.LocalSection.eq_and_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.eq_and_eq

#check @TopComb.OrbitTube
/--
info: 'TopComb.OrbitTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube

#check @TopComb.OrbitTube.slice
/--
info: 'TopComb.OrbitTube.slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.slice

#check @TopComb.OrbitTube.smul_slice
/--
info: 'TopComb.OrbitTube.smul_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.smul_slice

#check @TopComb.OrbitTube.slice_injective
/--
info: 'TopComb.OrbitTube.slice_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.slice_injective

#check @TopComb.OrbitTube.continuous_slice
/--
info: 'TopComb.OrbitTube.continuous_slice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_slice

#check @TopComb.OrbitTube.exists_of_smul_slice_eq
/--
info: 'TopComb.OrbitTube.exists_of_smul_slice_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.exists_of_smul_slice_eq

#check @TopComb.OrbitTube.eq_and_eq
/--
info: 'TopComb.OrbitTube.eq_and_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.eq_and_eq

#check @TopComb.OrbitTube.param
/--
info: 'TopComb.OrbitTube.param' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.param

#check @TopComb.OrbitTube.localParam
/--
info: 'TopComb.OrbitTube.localParam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localParam

#check @TopComb.OrbitTube.isOpen_param_image
/--
info: 'TopComb.OrbitTube.isOpen_param_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.isOpen_param_image

#check @TopComb.OrbitTube.isOpen_localParam_image
/--
info: 'TopComb.OrbitTube.isOpen_localParam_image' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.isOpen_localParam_image

#check @TopComb.OrbitTube.tubeExtend
/--
info: 'TopComb.OrbitTube.tubeExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tubeExtend

#check @TopComb.OrbitTube.localExtend
/--
info: 'TopComb.OrbitTube.localExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localExtend

#check @TopComb.OrbitTube.fibre_param
/--
info: 'TopComb.OrbitTube.fibre_param' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.fibre_param

#check @TopComb.OrbitTube.fibre_localParam
/--
info: 'TopComb.OrbitTube.fibre_localParam' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.fibre_localParam

#check @TopComb.OrbitTube.tubeExtend_apply
/--
info: 'TopComb.OrbitTube.tubeExtend_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tubeExtend_apply

#check @TopComb.OrbitTube.localExtend_apply
/--
info: 'TopComb.OrbitTube.localExtend_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localExtend_apply

#check @TopComb.OrbitTube.tube_cases
/--
info: 'TopComb.OrbitTube.tube_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tube_cases

#check @TopComb.OrbitTube.local_cases
/--
info: 'TopComb.OrbitTube.local_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.local_cases

#check @TopComb.OrbitTube.tubeExtend_infty
/--
info: 'TopComb.OrbitTube.tubeExtend_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tubeExtend_infty

#check @TopComb.OrbitTube.localExtend_infty
/--
info: 'TopComb.OrbitTube.localExtend_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localExtend_infty

#check @TopComb.OrbitTube.tubeExtend_smul
/--
info: 'TopComb.OrbitTube.tubeExtend_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.tubeExtend_smul

#check @TopComb.OrbitTube.localExtend_smul
/--
info: 'TopComb.OrbitTube.localExtend_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localExtend_smul

#check @TopComb.OrbitTube.t2Space_onePoint
/--
info: 'TopComb.OrbitTube.t2Space_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.t2Space_onePoint

#check @TopComb.OrbitTube.continuous_tubeExtend
/--
info: 'TopComb.OrbitTube.continuous_tubeExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_tubeExtend

#check @TopComb.OrbitTube.continuous_localExtend
/--
info: 'TopComb.OrbitTube.continuous_localExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_localExtend

#check @TopComb.OrbitTube.collapse
/--
info: 'TopComb.OrbitTube.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.collapse

#check @TopComb.OrbitTube.collapse_apply
/--
info: 'TopComb.OrbitTube.collapse_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.collapse_apply

#check @TopComb.OrbitTube.collapse_of_forall_ne
/--
info: 'TopComb.OrbitTube.collapse_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.collapse_of_forall_ne

#check @TopComb.OrbitTube.map_mk_infty
/--
info: 'TopComb.OrbitTube.map_mk_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.map_mk_infty

#check @TopComb.OrbitTube.smul_map_mul
/--
info: 'TopComb.OrbitTube.smul_map_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.smul_map_mul

#check @TopComb.OrbitTube.transferMap
/--
info: 'TopComb.OrbitTube.transferMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.transferMap

#check @TopComb.OrbitTube.transferMap_mk
/--
info: 'TopComb.OrbitTube.transferMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.transferMap_mk

#check @TopComb.OrbitTube.transferMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.transferMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.transferMap_of_forall_ne

#check @TopComb.OrbitTube.transferMap_of_collapse
/--
info: 'TopComb.OrbitTube.transferMap_of_collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.transferMap_of_collapse

#check @TopComb.originMap
/--
info: 'TopComb.originMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originMap

#check @TopComb.originMap_apply
/--
info: 'TopComb.originMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originMap_apply

#check @TopComb.originMap_comp
/--
info: 'TopComb.originMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originMap_comp

#check @TopComb.negSmash_comp_originMap
/--
info: 'TopComb.negSmash_comp_originMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.negSmash_comp_originMap

#check @TopComb.originInv
/--
info: 'TopComb.originInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originInv

#check @TopComb.originInv_comp_originMap
/--
info: 'TopComb.originInv_comp_originMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originInv_comp_originMap

#check @TopComb.originMap_comp_originInv
/--
info: 'TopComb.originMap_comp_originInv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.originMap_comp_originInv

#check @TopComb.StableClassesOver.bijective_mapHom_originMap
/--
info: 'TopComb.StableClassesOver.bijective_mapHom_originMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_mapHom_originMap

#check @TopComb.LocalSection.project_eq_of_subsingleton
/--
info: 'TopComb.LocalSection.project_eq_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_eq_of_subsingleton

#check @TopComb.subsingleton_of_discreteTopology
/--
info: 'TopComb.subsingleton_of_discreteTopology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_of_discreteTopology

#check @TopComb.subsingleton_quotientModelSpace
/--
info: 'TopComb.subsingleton_quotientModelSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_quotientModelSpace

#check @TopComb.StableClassesOver.discreteEquiv_wirthmullerCompactLie
/--
info: 'TopComb.StableClassesOver.discreteEquiv_wirthmullerCompactLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.discreteEquiv_wirthmullerCompactLie

#check @TopComb.LocalSection.project_homotopic_of_rescaled
/--
info: 'TopComb.LocalSection.project_homotopic_of_rescaled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_homotopic_of_rescaled

#check @TopComb.StableClassesOver.projectHom_eq_of_rescaled
/--
info: 'TopComb.StableClassesOver.projectHom_eq_of_rescaled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_eq_of_rescaled

#check @TopComb.StableClassesOver.tubeClass_congr
/--
info: 'TopComb.StableClassesOver.tubeClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.tubeClass_congr

#check @TopComb.StableClassesOver.projectHom_eq_of_tube
/--
info: 'TopComb.StableClassesOver.projectHom_eq_of_tube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_eq_of_tube

#check @TopComb.StableClassesOver.exists_res_eq
/--
info: 'TopComb.StableClassesOver.exists_res_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_res_eq

#check @TopComb.StableClassesOver.exists_stab_eq
/--
info: 'TopComb.StableClassesOver.exists_stab_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_stab_eq

#check @TopComb.StableClassesOver.resHom_stableClassOver
/--
info: 'TopComb.StableClassesOver.resHom_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.resHom_stableClassOver

#check @TopComb.StableClassesOver.projectHom
/--
info: 'TopComb.StableClassesOver.projectHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom

#check @TopComb.StableClassesOver.projectRep
/--
info: 'TopComb.StableClassesOver.projectRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectRep

#check @TopComb.StableClassesOver.projectHom_stableClassOver
/--
info: 'TopComb.StableClassesOver.projectHom_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_stableClassOver

#check @TopComb.StableClassesOver.projectRep_stab
/--
info: 'TopComb.StableClassesOver.projectRep_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectRep_stab

#check @TopComb.StableClassesOver.projectRep_assocClasses
/--
info: 'TopComb.StableClassesOver.projectRep_assocClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectRep_assocClasses

#check @TopComb.StableClassesOver.tubeClass
/--
info: 'TopComb.StableClassesOver.tubeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.tubeClass

#check @TopComb.StableClassesOver.repClassesMap_neg_stab
/--
info: 'TopComb.StableClassesOver.repClassesMap_neg_stab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.repClassesMap_neg_stab

#check @TopComb.StableClassesOver.projectHom_tubeClass
/--
info: 'TopComb.StableClassesOver.projectHom_tubeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_tubeClass

#check @TopComb.StableClassesOver.bijective_projectHom
/--
info: 'TopComb.StableClassesOver.bijective_projectHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_projectHom

#check @TopComb.exists_tangent_representation
/--
info: 'TopComb.exists_tangent_representation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_tangent_representation

#check @TopComb.subgroupStemEquivOver
/--
info: 'TopComb.subgroupStemEquivOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupStemEquivOver

#check @TopComb.subgroupStemEquivOver_stemClassOver
/--
info: 'TopComb.subgroupStemEquivOver_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupStemEquivOver_stemClassOver

#check @TopComb.stemInductionOver
/--
info: 'TopComb.stemInductionOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionOver

#check @TopComb.stemInductionOver_stemClassOver
/--
info: 'TopComb.stemInductionOver_stemClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionOver_stemClassOver

#check @TopComb.stemInductionOver_inducedEquivOfIsClosed
/--
info: 'TopComb.stemInductionOver_inducedEquivOfIsClosed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionOver_inducedEquivOfIsClosed

#check @TopComb.two_le_finrank_prod_line
/--
info: 'TopComb.two_le_finrank_prod_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_le_finrank_prod_line

#check @TopComb.stemDegreeOver_stemInductionOver_stemIndexLie
/--
info: 'TopComb.stemDegreeOver_stemInductionOver_stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemInductionOver_stemIndexLie

#check @TopComb.discreteRingEquiv_stemInductionOver
/--
info: 'TopComb.discreteRingEquiv_stemInductionOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteRingEquiv_stemInductionOver

#check @TopComb.stemInductionOver_burnsideStemEquivLie
/--
info: 'TopComb.stemInductionOver_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionOver_burnsideStemEquivLie

#check @TopComb.exists_eq_stemInductionOver
/--
info: 'TopComb.exists_eq_stemInductionOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_stemInductionOver

#check @TopComb.stemInductionLie
/--
info: 'TopComb.stemInductionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionLie

#check @TopComb.stemInductionLie_burnsideStemEquivLie
/--
info: 'TopComb.stemInductionLie_burnsideStemEquivLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionLie_burnsideStemEquivLie

#check @TopComb.eq_stemInductionLie
/--
info: 'TopComb.eq_stemInductionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_stemInductionLie

#check @TopComb.stemInductionLie_eq
/--
info: 'TopComb.stemInductionLie_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionLie_eq

#check @TopComb.stemInductionLie_stemIndexLie
/--
info: 'TopComb.stemInductionLie_stemIndexLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionLie_stemIndexLie

#check @TopComb.stemDegreeOver_stemInductionLie
/--
info: 'TopComb.stemDegreeOver_stemInductionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemDegreeOver_stemInductionLie

#check @TopComb.stemInductionLie_eq_zero
/--
info: 'TopComb.stemInductionLie_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stemInductionLie_eq_zero

#check @TopComb.discreteRingEquiv_stemInductionLie
/--
info: 'TopComb.discreteRingEquiv_stemInductionLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteRingEquiv_stemInductionLie

#check @TopComb.exchange
/--
info: 'TopComb.exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchange

#check @TopComb.exchange_mk
/--
info: 'TopComb.exchange_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchange_mk

#check @TopComb.exchange_exchange
/--
info: 'TopComb.exchange_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchange_exchange

#check @TopComb.exchange_negSmash_exchange
/--
info: 'TopComb.exchange_negSmash_exchange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exchange_negSmash_exchange

#check @TopComb.LocalSection.project_smashInduced_homotopic
/--
info: 'TopComb.LocalSection.project_smashInduced_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_smashInduced_homotopic

#check @TopComb.OrbitTube.suspendedMap
/--
info: 'TopComb.OrbitTube.suspendedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap

#check @TopComb.OrbitTube.suspendedMap_homotopic
/--
info: 'TopComb.OrbitTube.suspendedMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap_homotopic

#check @TopComb.OrbitTube.project_suspendedMap_homotopic
/--
info: 'TopComb.OrbitTube.project_suspendedMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.project_suspendedMap_homotopic

#check @TopComb.OrbitTube.suspendedTwist
/--
info: 'TopComb.OrbitTube.suspendedTwist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedTwist

#check @TopComb.OrbitTube.suspendedTwist_suspendedTwist
/--
info: 'TopComb.OrbitTube.suspendedTwist_suspendedTwist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedTwist_suspendedTwist

#check @TopComb.OrbitTube.suspendedMap_project_homotopic
/--
info: 'TopComb.OrbitTube.suspendedMap_project_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.suspendedMap_project_homotopic

#check @TopComb.cosetDifferential
/--
info: 'TopComb.cosetDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetDifferential

#check @TopComb.surjective_cosetDifferential
/--
info: 'TopComb.surjective_cosetDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_cosetDifferential

#check @TopComb.cosetDifferential_eq_zero_iff
/--
info: 'TopComb.cosetDifferential_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetDifferential_eq_zero_iff

#check @TopComb.cosetDifferential_Ad
/--
info: 'TopComb.cosetDifferential_Ad' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cosetDifferential_Ad

#check @TopComb.IsTangentLift
/--
info: 'TopComb.IsTangentLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTangentLift

#check @TopComb.isCompl_of_cosetDifferential
/--
info: 'TopComb.isCompl_of_cosetDifferential' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isCompl_of_cosetDifferential

#check @TopComb.IsTangentLift.isCompl
/--
info: 'TopComb.IsTangentLift.isCompl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTangentLift.isCompl

#check @TopComb.exists_isTangentLift
/--
info: 'TopComb.exists_isTangentLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTangentLift

#check @TopComb.OrbitTube.height
/--
info: 'TopComb.OrbitTube.height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height

#check @TopComb.OrbitTube.continuous_height
/--
info: 'TopComb.OrbitTube.continuous_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_height

#check @TopComb.OrbitTube.height_of_le
/--
info: 'TopComb.OrbitTube.height_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height_of_le

#check @TopComb.OrbitTube.height_le_one
/--
info: 'TopComb.OrbitTube.height_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height_le_one

#check @TopComb.OrbitTube.height_nonneg
/--
info: 'TopComb.OrbitTube.height_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height_nonneg

#check @TopComb.OrbitTube.height_of_lt
/--
info: 'TopComb.OrbitTube.height_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height_of_lt

#check @TopComb.OrbitTube.height_zero
/--
info: 'TopComb.OrbitTube.height_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height_zero

#check @TopComb.OrbitTube.ne_zero_of_height_nonpos
/--
info: 'TopComb.OrbitTube.ne_zero_of_height_nonpos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.ne_zero_of_height_nonpos

#check @TopComb.OrbitTube.denom
/--
info: 'TopComb.OrbitTube.denom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.denom

#check @TopComb.OrbitTube.denom_pos
/--
info: 'TopComb.OrbitTube.denom_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.denom_pos

#check @TopComb.OrbitTube.denom_le
/--
info: 'TopComb.OrbitTube.denom_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.denom_le

#check @TopComb.OrbitTube.div_le_norm_denom_smul
/--
info: 'TopComb.OrbitTube.div_le_norm_denom_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.div_le_norm_denom_smul

#check @TopComb.OrbitTube.continuous_denom
/--
info: 'TopComb.OrbitTube.continuous_denom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_denom

#check @TopComb.OrbitTube.localMap
/--
info: 'TopComb.OrbitTube.localMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localMap

#check @TopComb.OrbitTube.localMap_eq
/--
info: 'TopComb.OrbitTube.localMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localMap_eq

#check @TopComb.OrbitTube.localMap_apply
/--
info: 'TopComb.OrbitTube.localMap_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localMap_apply

#check @TopComb.OrbitTube.localMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.localMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localMap_of_forall_ne

#check @TopComb.OrbitTube.localMap_homotopic
/--
info: 'TopComb.OrbitTube.localMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localMap_homotopic

#check @TopComb.OrbitTube.sphereAdd_sum_smul
/--
info: 'TopComb.OrbitTube.sphereAdd_sum_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sphereAdd_sum_smul

#check @TopComb.OrbitTube.localCollapse
/--
info: 'TopComb.OrbitTube.localCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localCollapse

#check @TopComb.OrbitTube.localCollapse_apply
/--
info: 'TopComb.OrbitTube.localCollapse_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localCollapse_apply

#check @TopComb.OrbitTube.localCollapse_homotopic_height
/--
info: 'TopComb.OrbitTube.localCollapse_homotopic_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localCollapse_homotopic_height

#check @TopComb.OrbitTube.height_homotopic_translate
/--
info: 'TopComb.OrbitTube.height_homotopic_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.height_homotopic_translate

#check @TopComb.OrbitTube.translate_homotopic_id
/--
info: 'TopComb.OrbitTube.translate_homotopic_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.translate_homotopic_id

#check @TopComb.OrbitTube.localCollapse_homotopic
/--
info: 'TopComb.OrbitTube.localCollapse_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.localCollapse_homotopic

#check @TopComb.exists_orbitTube_of_hasStrictFDerivAt
/--
info: 'TopComb.exists_orbitTube_of_hasStrictFDerivAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orbitTube_of_hasStrictFDerivAt

#check @TopComb.OrbitTube.reflect
/--
info: 'TopComb.OrbitTube.reflect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflect

#check @TopComb.OrbitTube.reflect_apply
/--
info: 'TopComb.OrbitTube.reflect_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflect_apply

#check @TopComb.OrbitTube.reflect_smul
/--
info: 'TopComb.OrbitTube.reflect_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflect_smul

#check @TopComb.OrbitTube.continuous_reflect
/--
info: 'TopComb.OrbitTube.continuous_reflect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_reflect

#check @TopComb.OrbitTube.reflectSmash
/--
info: 'TopComb.OrbitTube.reflectSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflectSmash

#check @TopComb.OrbitTube.reflectSmash_coe
/--
info: 'TopComb.OrbitTube.reflectSmash_coe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflectSmash_coe

#check @TopComb.OrbitTube.reflectSmash_homotopic
/--
info: 'TopComb.OrbitTube.reflectSmash_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflectSmash_homotopic

#check @TopComb.OrbitTube.reflectSmash_pi_div_two
/--
info: 'TopComb.OrbitTube.reflectSmash_pi_div_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflectSmash_pi_div_two

#check @TopComb.OrbitTube.reflectSmash_zero
/--
info: 'TopComb.OrbitTube.reflectSmash_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.reflectSmash_zero

#check @TopComb.OrbitTube.pairing
/--
info: 'TopComb.OrbitTube.pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.pairing

#check @TopComb.OrbitTube.pairing_wedge
/--
info: 'TopComb.OrbitTube.pairing_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.pairing_wedge

#check @TopComb.OrbitTube.pairing_mk
/--
info: 'TopComb.OrbitTube.pairing_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.pairing_mk

#check @TopComb.OrbitTube.pairing_base
/--
info: 'TopComb.OrbitTube.pairing_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.pairing_base

#check @TopComb.OrbitTube.pairing_infty
/--
info: 'TopComb.OrbitTube.pairing_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.pairing_infty

#check @TopComb.OrbitTube.pairing_smul
/--
info: 'TopComb.OrbitTube.pairing_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.pairing_smul

#check @TopComb.OrbitTube.continuous_pairing
/--
info: 'TopComb.OrbitTube.continuous_pairing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.continuous_pairing

#check @TopComb.OrbitTube.project_wirthmullerMap_homotopic
/--
info: 'TopComb.OrbitTube.project_wirthmullerMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.project_wirthmullerMap_homotopic

#check @TopComb.OrbitTube.negLeft
/--
info: 'TopComb.OrbitTube.negLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.negLeft

#check @TopComb.OrbitTube.negLeft_sum
/--
info: 'TopComb.OrbitTube.negLeft_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.negLeft_sum

#check @TopComb.OrbitTube.negLeft_negLeft
/--
info: 'TopComb.OrbitTube.negLeft_negLeft' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.negLeft_negLeft

#check @TopComb.OrbitTube.negLeft_smul
/--
info: 'TopComb.OrbitTube.negLeft_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.negLeft_smul

#check @TopComb.OrbitTube.map_negLeft_sphereAdd
/--
info: 'TopComb.OrbitTube.map_negLeft_sphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.map_negLeft_sphereAdd

#check @TopComb.OrbitTube.twistUnit
/--
info: 'TopComb.OrbitTube.twistUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.twistUnit

#check @TopComb.OrbitTube.twistUnit_mk
/--
info: 'TopComb.OrbitTube.twistUnit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.twistUnit_mk

#check @TopComb.OrbitTube.twist
/--
info: 'TopComb.OrbitTube.twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.twist

#check @TopComb.OrbitTube.twist_mk
/--
info: 'TopComb.OrbitTube.twist_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.twist_mk

#check @TopComb.OrbitTube.twist_twist
/--
info: 'TopComb.OrbitTube.twist_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.twist_twist

#check @TopComb.OrbitTube.wirthmullerMap_project_homotopic
/--
info: 'TopComb.OrbitTube.wirthmullerMap_project_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_project_homotopic

#check @TopComb.Smash.exists_mk_eq
/--
info: 'TopComb.Smash.exists_mk_eq' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.exists_mk_eq

#check @TopComb.Smash.lift
/--
info: 'TopComb.Smash.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.lift

#check @TopComb.Smash.lift_mk
/--
info: 'TopComb.Smash.lift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.lift_mk

#check @TopComb.Smash.lift_base
/--
info: 'TopComb.Smash.lift_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.lift_base

#check @TopComb.Smash.continuous_lift_prod
/--
info: 'TopComb.Smash.continuous_lift_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smash.continuous_lift_prod

#check @TopComb.linSmashMap
/--
info: 'TopComb.linSmashMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linSmashMap

#check @TopComb.linSmashMap_mk
/--
info: 'TopComb.linSmashMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linSmashMap_mk

#check @TopComb.linSmashMap_homotopic
/--
info: 'TopComb.linSmashMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linSmashMap_homotopic

#check @TopComb.negSmash
/--
info: 'TopComb.negSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.negSmash

#check @TopComb.negSmash_mk
/--
info: 'TopComb.negSmash_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.negSmash_mk

#check @TopComb.negSmash_negSmash
/--
info: 'TopComb.negSmash_negSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.negSmash_negSmash

#check @TopComb.OrbitTube.smash_homotopic_of_local
/--
info: 'TopComb.OrbitTube.smash_homotopic_of_local' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.smash_homotopic_of_local

#check @TopComb.OrbitTube.transferMap_homotopic
/--
info: 'TopComb.OrbitTube.transferMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.transferMap_homotopic

#check @TopComb.OrbitTube.sumUnit
/--
info: 'TopComb.OrbitTube.sumUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sumUnit

#check @TopComb.OrbitTube.sumUnit_mk
/--
info: 'TopComb.OrbitTube.sumUnit_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.sumUnit_mk

#check @TopComb.OrbitTube.wirthmullerMap
/--
info: 'TopComb.OrbitTube.wirthmullerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap

#check @TopComb.OrbitTube.wirthmullerMap_mk
/--
info: 'TopComb.OrbitTube.wirthmullerMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_mk

#check @TopComb.OrbitTube.wirthmullerMap_mk_of_eq
/--
info: 'TopComb.OrbitTube.wirthmullerMap_mk_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_mk_of_eq

#check @TopComb.OrbitTube.wirthmullerMap_of_forall_ne
/--
info: 'TopComb.OrbitTube.wirthmullerMap_of_forall_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_of_forall_ne

#check @TopComb.OrbitTube.wirthmullerMap_comp
/--
info: 'TopComb.OrbitTube.wirthmullerMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_comp

#check @TopComb.OrbitTube.wirthmullerMap_homotopic
/--
info: 'TopComb.OrbitTube.wirthmullerMap_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.wirthmullerMap_homotopic

#check @TopComb.ComplexRep.smulCommClass_real
/--
info: 'TopComb.ComplexRep.smulCommClass_real' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRep.smulCommClass_real

#check @TopComb.OrbitTube.smulCommClass
/--
info: 'TopComb.OrbitTube.smulCommClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OrbitTube.smulCommClass

#check @TopComb.StableClassesOver.bijective_projectHom_of_hasTube
/--
info: 'TopComb.StableClassesOver.bijective_projectHom_of_hasTube' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.bijective_projectHom_of_hasTube

#check @TopComb.StableClassesOver.negEquiv
/--
info: 'TopComb.StableClassesOver.negEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.negEquiv

#check @TopComb.StableClassesOver.wirthmullerLie
/--
info: 'TopComb.StableClassesOver.wirthmullerLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerLie

#check @TopComb.StableClassesOver.projectHom_wirthmullerLie
/--
info: 'TopComb.StableClassesOver.projectHom_wirthmullerLie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_wirthmullerLie

#check @TopComb.StableClassesOver.wirthmullerLie_stableClassOver
/--
info: 'TopComb.StableClassesOver.wirthmullerLie_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerLie_stableClassOver

#check @TopComb.StableClassesOver.tubeClass_eq
/--
info: 'TopComb.StableClassesOver.tubeClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.tubeClass_eq

#check @TopComb.LocalSection.project_inducedMap
/--
info: 'TopComb.LocalSection.project_inducedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalSection.project_inducedMap

#check @TopComb.StableClassesOver.projectHom_mapHom
/--
info: 'TopComb.StableClassesOver.projectHom_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.projectHom_mapHom

#check @TopComb.StableClassesOver.wirthmullerLie_mapHom
/--
info: 'TopComb.StableClassesOver.wirthmullerLie_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.wirthmullerLie_mapHom
