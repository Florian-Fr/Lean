module

import TopComb.TransformationGroups.InvolutionOrder.ArcsCircle
import TopComb.TransformationGroups.InvolutionOrder.ArcsCollar
import TopComb.TransformationGroups.InvolutionOrder.ArcsDuality
import TopComb.TransformationGroups.InvolutionOrder.ArcsFilling
import TopComb.TransformationGroups.InvolutionOrder.ArcsLagrangian
import TopComb.TransformationGroups.InvolutionOrder.ArcsSectors
import TopComb.TransformationGroups.InvolutionOrder.IsotropicSubspaces

/-! # Axiom audit of the library: extendable classes of the pages of a filling

Prints the statements on the classes of the pages of a phased space that extend over a filling, and
the linear algebra of invariant isotropic subspaces, used for Theorem VI.8.4 of Bredon's
*Introduction to Compact Transformation Groups*, and checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/InvolutionOrderArcs.lean`. -/

#check TopComb.Cech.cohomologyMap_cohomologyInConnecting_apply
/-- info: 'TopComb.Cech.cohomologyMap_cohomologyInConnecting_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_cohomologyInConnecting_apply

#check TopComb.Cech.cohomologyMap_eq_zero_of_restrict
/-- info: 'TopComb.Cech.cohomologyMap_eq_zero_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyMap_eq_zero_of_restrict

#check TopComb.Cech.collar_mapsTo
/-- info: 'TopComb.Cech.collar_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.collar_mapsTo

#check TopComb.Cech.injective_restrictMap_of_collar
/-- info: 'TopComb.Cech.injective_restrictMap_of_collar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.injective_restrictMap_of_collar

#check TopComb.surjective_singularMap_of_injective
/-- info: 'TopComb.surjective_singularMap_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_singularMap_of_injective

#check TopComb.subsingleton_cohomology_intField
/-- info: 'TopComb.subsingleton_cohomology_intField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_cohomology_intField

#check TopComb.cohomologyMap_intField_eq_zero
/-- info: 'TopComb.cohomologyMap_intField_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cohomologyMap_intField_eq_zero

#check TopComb.AlexanderDuality.injective_singularHomologyMap_of_restrictMap
/-- info: 'TopComb.AlexanderDuality.injective_singularHomologyMap_of_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.injective_singularHomologyMap_of_restrictMap

#check TopComb.AlexanderDuality.surjective_cechMap_of_restrictMap
/-- info: 'TopComb.AlexanderDuality.surjective_cechMap_of_restrictMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AlexanderDuality.surjective_cechMap_of_restrictMap

#check TopComb.pullClass_pullClass
/-- info: 'TopComb.pullClass_pullClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullClass_pullClass

#check TopComb.pullClass_eq_self
/-- info: 'TopComb.pullClass_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullClass_eq_self

#check TopComb.pullClass_eq_of_homotopic
/-- info: 'TopComb.pullClass_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pullClass_eq_of_homotopic

#check TopComb.PhasedSpace.mem_sector
/-- info: 'TopComb.PhasedSpace.mem_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.mem_sector

#check TopComb.PhasedSpace.binding_subset_sector
/-- info: 'TopComb.PhasedSpace.binding_subset_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.binding_subset_sector

#check TopComb.PhasedSpace.sector_mono
/-- info: 'TopComb.PhasedSpace.sector_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.sector_mono

#check TopComb.PhasedSpace.isClosed_sector
/-- info: 'TopComb.PhasedSpace.isClosed_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.isClosed_sector

#check TopComb.PhasedSpace.sector_union_eq_univ
/-- info: 'TopComb.PhasedSpace.sector_union_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.sector_union_eq_univ

#check TopComb.PhasedSpace.pairing_apply
/-- info: 'TopComb.PhasedSpace.pairing_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.pairing_apply

#check TopComb.IsPhasedMap.mem_sector_iff
/-- info: 'TopComb.IsPhasedMap.mem_sector_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPhasedMap.mem_sector_iff

#check TopComb.IsPhasedMap.fieldRestrict_sectorMap
/-- info: 'TopComb.IsPhasedMap.fieldRestrict_sectorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPhasedMap.fieldRestrict_sectorMap

#check TopComb.IsPhasedMap.pairing_naturality
/-- info: 'TopComb.IsPhasedMap.pairing_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPhasedMap.pairing_naturality

#check TopComb.PhasedCollar.isClosed_boundary
/-- info: 'TopComb.PhasedCollar.isClosed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.isClosed_boundary

#check TopComb.PhasedCollar.isClosed_core
/-- info: 'TopComb.PhasedCollar.isClosed_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.isClosed_core

#check TopComb.PhasedCollar.toMap_mem_sector_iff
/-- info: 'TopComb.PhasedCollar.toMap_mem_sector_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.toMap_mem_sector_iff

#check TopComb.PhasedCollar.toMap_mem_boundary_iff
/-- info: 'TopComb.PhasedCollar.toMap_mem_boundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.toMap_mem_boundary_iff

#check TopComb.PhasedCollar.toMap_mem_core_iff
/-- info: 'TopComb.PhasedCollar.toMap_mem_core_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.toMap_mem_core_iff

#check TopComb.PhasedCollar.range_union_core
/-- info: 'TopComb.PhasedCollar.range_union_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.range_union_core

#check TopComb.PhasedCollar.notMem_boundary_of_mem_core
/-- info: 'TopComb.PhasedCollar.notMem_boundary_of_mem_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.notMem_boundary_of_mem_core

#check TopComb.PhasedCollar.exists_along
/-- info: 'TopComb.PhasedCollar.exists_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.exists_along

#check TopComb.PhasedCollar.subsingleton_core
/-- info: 'TopComb.PhasedCollar.subsingleton_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_core

#check TopComb.PhasedCollar.exists_extension
/-- info: 'TopComb.PhasedCollar.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.exists_extension

#check TopComb.PhasedSpace.exists_restrictSector_sub
/-- info: 'TopComb.PhasedSpace.exists_restrictSector_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.exists_restrictSector_sub

#check TopComb.PhasedCollar.map_extendable_le
/-- info: 'TopComb.PhasedCollar.map_extendable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.map_extendable_le

#check TopComb.PhasedCollar.map_extendable_eq
/-- info: 'TopComb.PhasedCollar.map_extendable_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.map_extendable_eq

#check TopComb.PhasedCollar.pairing_eq_zero_of_mem
/-- info: 'TopComb.PhasedCollar.pairing_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.pairing_eq_zero_of_mem

#check TopComb.PhasedCollar.restrictSector_mem_extendable
/-- info: 'TopComb.PhasedCollar.restrictSector_mem_extendable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.restrictSector_mem_extendable

#check TopComb.PhasedCollar.subsingleton_of_extendable_eq_bot
/-- info: 'TopComb.PhasedCollar.subsingleton_of_extendable_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_of_extendable_eq_bot

#check TopComb.PhasedCollar.subsingleton_page_of_forall_isotropic
/-- info: 'TopComb.PhasedCollar.subsingleton_page_of_forall_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_page_of_forall_isotropic

#check TopComb.PhasedCollar.subsingleton_page
/-- info: 'TopComb.PhasedCollar.subsingleton_page' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_page

#check TopComb.PhasedCollar.subsingleton_page_of_cyclic
/-- info: 'TopComb.PhasedCollar.subsingleton_page_of_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_page_of_cyclic

#check TopComb.isClosed_circleArc
/-- info: 'TopComb.isClosed_circleArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_circleArc

#check TopComb.singleton_subset_circleArc
/-- info: 'TopComb.singleton_subset_circleArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_subset_circleArc

#check TopComb.singleton_subset_circleArc_add
/-- info: 'TopComb.singleton_subset_circleArc_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singleton_subset_circleArc_add

#check TopComb.circleArc_union
/-- info: 'TopComb.circleArc_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleArc_union

#check TopComb.circleExp_injOn
/-- info: 'TopComb.circleExp_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleExp_injOn

#check TopComb.circleArc_inter
/-- info: 'TopComb.circleArc_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleArc_inter

#check TopComb.circleExp_notMem_circleArc
/-- info: 'TopComb.circleExp_notMem_circleArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circleExp_notMem_circleArc

#check TopComb.PhasedSpace.compactSpace_sector
/-- info: 'TopComb.PhasedSpace.compactSpace_sector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.compactSpace_sector

#check TopComb.PhasedSpace.bijective_restrictSector
/-- info: 'TopComb.PhasedSpace.bijective_restrictSector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.bijective_restrictSector

#check TopComb.PhasedSpace.pullClass_monodromy
/-- info: 'TopComb.PhasedSpace.pullClass_monodromy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedSpace.pullClass_monodromy

#check TopComb.PhasedCollar.pi_lt_add_two_pi
/-- info: 'TopComb.PhasedCollar.pi_lt_add_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.pi_lt_add_two_pi

#check TopComb.PhasedCollar.singleton_subset_pushArc
/-- info: 'TopComb.PhasedCollar.singleton_subset_pushArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.singleton_subset_pushArc

#check TopComb.PhasedCollar.subsingleton_page_of_arcs
/-- info: 'TopComb.PhasedCollar.subsingleton_page_of_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PhasedCollar.subsingleton_page_of_arcs

#check TopComb.exists_eq_aeval_of_commute
/-- info: 'TopComb.exists_eq_aeval_of_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_aeval_of_commute

#check TopComb.aeval_comp_mem
/-- info: 'TopComb.aeval_comp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.aeval_comp_mem

#check TopComb.exists_invariant_posDef
/-- info: 'TopComb.exists_invariant_posDef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_posDef

#check TopComb.eq_bot_of_isotropic_of_cyclic
/-- info: 'TopComb.eq_bot_of_isotropic_of_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_bot_of_isotropic_of_cyclic

#check TopComb.eq_bot_of_isotropic
/-- info: 'TopComb.eq_bot_of_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_bot_of_isotropic

#check TopComb.invariant_eq_bot_or_top
/-- info: 'TopComb.invariant_eq_bot_or_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invariant_eq_bot_or_top

#check TopComb.map_eq_of_forall_exists_sub
/-- info: 'TopComb.map_eq_of_forall_exists_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_eq_of_forall_exists_sub
