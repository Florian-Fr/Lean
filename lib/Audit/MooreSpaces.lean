module

import TopComb.Homotopy.HomotopyGroupVanishing
import TopComb.Homotopy.MooreSpaces.FiniteModel

/-! # Axiom audit of the library: mapping cones of self-maps of spheres

Prints the statements of `TopComb/Homotopy/MooreSpaces` on the homology, the cohomology and the
homotopy groups of the mapping cone of a self-map of a sphere and on maps
`S^{2q-1} → S^q ∪ e^{q+1}`, and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/MooreSpaces.lean`. -/

#check TopComb.MooreSpace.startFibration_apply
/-- info: 'TopComb.MooreSpace.startFibration_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.startFibration_apply

#check TopComb.MooreSpace.startFibration_mem
/-- info: 'TopComb.MooreSpace.startFibration_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.startFibration_mem

#check TopComb.MooreSpace.fiberToPaths_apply
/-- info: 'TopComb.MooreSpace.fiberToPaths_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.fiberToPaths_apply

#check TopComb.MooreSpace.isWeakHomotopyEquivalence_fiberToPaths
/-- info: 'TopComb.MooreSpace.isWeakHomotopyEquivalence_fiberToPaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isWeakHomotopyEquivalence_fiberToPaths

#check TopComb.MooreSpace.homotopicRel_startFibration
/-- info: 'TopComb.MooreSpace.homotopicRel_startFibration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.homotopicRel_startFibration

#check TopComb.MooreSpace.map_map_eq_map_map
/-- info: 'TopComb.MooreSpace.map_map_eq_map_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.map_map_eq_map_map

#check TopComb.MooreSpace.map_const_class
/-- info: 'TopComb.MooreSpace.map_const_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.map_const_class

#check TopComb.MooreSpace.exists_map_eq_of_cover
/-- info: 'TopComb.MooreSpace.exists_map_eq_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_map_eq_of_cover

#check TopComb.MooreSpace.base_mem
/-- info: 'TopComb.MooreSpace.base_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.base_mem

#check TopComb.MooreSpace.polarPoint_mem
/-- info: 'TopComb.MooreSpace.polarPoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.polarPoint_mem

#check TopComb.MooreSpace.norm_polarPoint_fst
/-- info: 'TopComb.MooreSpace.norm_polarPoint_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.norm_polarPoint_fst

#check TopComb.MooreSpace.norm_snd
/-- info: 'TopComb.MooreSpace.norm_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.norm_snd

#check TopComb.MooreSpace.norm_fst_le
/-- info: 'TopComb.MooreSpace.norm_fst_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.norm_fst_le

#check TopComb.MooreSpace.move_mem
/-- info: 'TopComb.MooreSpace.move_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.move_mem

#check TopComb.MooreSpace.isOpen_outer
/-- info: 'TopComb.MooreSpace.isOpen_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isOpen_outer

#check TopComb.MooreSpace.isOpen_inner
/-- info: 'TopComb.MooreSpace.isOpen_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isOpen_inner

#check TopComb.MooreSpace.outer_union_inner
/-- info: 'TopComb.MooreSpace.outer_union_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.outer_union_inner

#check TopComb.MooreSpace.outerMap_outerBase
/-- info: 'TopComb.MooreSpace.outerMap_outerBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.outerMap_outerBase

#check TopComb.MooreSpace.snd_ne_zero
/-- info: 'TopComb.MooreSpace.snd_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.snd_ne_zero

#check TopComb.MooreSpace.overlapMap_polarPoint
/-- info: 'TopComb.MooreSpace.overlapMap_polarPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.overlapMap_polarPoint

#check TopComb.MooreSpace.exists_eq_overlap
/-- info: 'TopComb.MooreSpace.exists_eq_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_eq_overlap

#check TopComb.MooreSpace.outerMap_inclusion
/-- info: 'TopComb.MooreSpace.outerMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.outerMap_inclusion

#check TopComb.MooreSpace.contractibleSpace_inner
/-- info: 'TopComb.MooreSpace.contractibleSpace_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.contractibleSpace_inner

#check TopComb.MooreSpace.coneMap_polarPoint
/-- info: 'TopComb.MooreSpace.coneMap_polarPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.coneMap_polarPoint

#check TopComb.MooreSpace.coneMap_base
/-- info: 'TopComb.MooreSpace.coneMap_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.coneMap_base

#check TopComb.MooreSpace.mapsTo_coneMap_outer
/-- info: 'TopComb.MooreSpace.mapsTo_coneMap_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.mapsTo_coneMap_outer

#check TopComb.MooreSpace.mapsTo_coneMap_inner
/-- info: 'TopComb.MooreSpace.mapsTo_coneMap_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.mapsTo_coneMap_inner

#check TopComb.MooreSpace.overlapMap_coneMap
/-- info: 'TopComb.MooreSpace.overlapMap_coneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.overlapMap_coneMap

#check TopComb.MooreSpace.surjective_homologyMap_of_cover
/-- info: 'TopComb.MooreSpace.surjective_homologyMap_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.surjective_homologyMap_of_cover

#check TopComb.MooreSpace.exists_cohomology_eq_of_cover
/-- info: 'TopComb.MooreSpace.exists_cohomology_eq_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_cohomology_eq_of_cover

#check TopComb.MooreSpace.subsingleton_cohomology_of_cover
/-- info: 'TopComb.MooreSpace.subsingleton_cohomology_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_cohomology_of_cover

#check TopComb.MooreSpace.bijective_cohomologyMap
/-- info: 'TopComb.MooreSpace.bijective_cohomologyMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.bijective_cohomologyMap

#check TopComb.MooreSpace.finite_homology_sphere
/-- info: 'TopComb.MooreSpace.finite_homology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.finite_homology_sphere

#check TopComb.MooreSpace.free_homology_sphere
/-- info: 'TopComb.MooreSpace.free_homology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.free_homology_sphere

#check TopComb.MooreSpace.subsingleton_homology_sphere
/-- info: 'TopComb.MooreSpace.subsingleton_homology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_homology_sphere

#check TopComb.MooreSpace.homologyMap_sphere_eq_zsmul
/-- info: 'TopComb.MooreSpace.homologyMap_sphere_eq_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.homologyMap_sphere_eq_zsmul

#check TopComb.MooreSpace.injective_homologyMap_sphere
/-- info: 'TopComb.MooreSpace.injective_homologyMap_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.injective_homologyMap_sphere

#check TopComb.MooreSpace.subsingleton_cohomology_sphere
/-- info: 'TopComb.MooreSpace.subsingleton_cohomology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_cohomology_sphere

#check TopComb.MooreSpace.singularCohomologyMap_sphere_eq_zsmul
/-- info: 'TopComb.MooreSpace.singularCohomologyMap_sphere_eq_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.singularCohomologyMap_sphere_eq_zsmul

#check TopComb.MooreSpace.cohomologyMap_sphere_eq_zsmul
/-- info: 'TopComb.MooreSpace.cohomologyMap_sphere_eq_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.cohomologyMap_sphere_eq_zsmul

#check TopComb.MooreSpace.nonempty_sphere
/-- info: 'TopComb.MooreSpace.nonempty_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.nonempty_sphere

#check TopComb.MooreSpace.subsingleton_homology_inner
/-- info: 'TopComb.MooreSpace.subsingleton_homology_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_homology_inner

#check TopComb.MooreSpace.homologyMap_outerMap_inclusion
/-- info: 'TopComb.MooreSpace.homologyMap_outerMap_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.homologyMap_outerMap_inclusion

#check TopComb.MooreSpace.surjective_homologyMap_outer
/-- info: 'TopComb.MooreSpace.surjective_homologyMap_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.surjective_homologyMap_outer

#check TopComb.MooreSpace.zsmul_homology_cone_eq_zero
/-- info: 'TopComb.MooreSpace.zsmul_homology_cone_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.zsmul_homology_cone_eq_zero

#check TopComb.MooreSpace.simplyConnectedSpace_cone
/-- info: 'TopComb.MooreSpace.simplyConnectedSpace_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.simplyConnectedSpace_cone

#check TopComb.MooreSpace.finite_homology_cone
/-- info: 'TopComb.MooreSpace.finite_homology_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.finite_homology_cone

#check TopComb.MooreSpace.subsingleton_cohomology_inner
/-- info: 'TopComb.MooreSpace.subsingleton_cohomology_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_cohomology_inner

#check TopComb.MooreSpace.subsingleton_cohomology_cone
/-- info: 'TopComb.MooreSpace.subsingleton_cohomology_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_cohomology_cone

#check TopComb.MooreSpace.exists_cohomology_cone_base_eq
/-- info: 'TopComb.MooreSpace.exists_cohomology_cone_base_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_cohomology_cone_base_eq

#check TopComb.MooreSpace.exists_iterate_eq_one
/-- info: 'TopComb.MooreSpace.exists_iterate_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_iterate_eq_one

#check TopComb.MooreSpace.iter_fixed
/-- info: 'TopComb.MooreSpace.iter_fixed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.iter_fixed

#check TopComb.MooreSpace.comp_iter
/-- info: 'TopComb.MooreSpace.comp_iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.comp_iter

#check TopComb.MooreSpace.map_iter
/-- info: 'TopComb.MooreSpace.map_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.map_iter

#check TopComb.MooreSpace.map_injective_of_homotopyEquiv
/-- info: 'TopComb.MooreSpace.map_injective_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.map_injective_of_homotopyEquiv

#check TopComb.MooreSpace.isNConnected_of_subsingleton
/-- info: 'TopComb.MooreSpace.isNConnected_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isNConnected_of_subsingleton

#check TopComb.subsingleton_homotopyGroup_of_homotopyEquiv
/-- info: 'TopComb.subsingleton_homotopyGroup_of_homotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_homotopyGroup_of_homotopyEquiv

#check TopComb.MooreSpace.isNConnected_inter
/-- info: 'TopComb.MooreSpace.isNConnected_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isNConnected_inter

#check TopComb.MooreSpace.exists_toSphere_homotopic
/-- info: 'TopComb.MooreSpace.exists_toSphere_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_toSphere_homotopic

#check TopComb.MooreSpace.exists_toSphere_comp_homotopic
/-- info: 'TopComb.MooreSpace.exists_toSphere_comp_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_toSphere_comp_homotopic

#check TopComb.MooreSpace.subsingleton_homotopyGroup_sphere
/-- info: 'TopComb.MooreSpace.subsingleton_homotopyGroup_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.subsingleton_homotopyGroup_sphere

#check TopComb.MooreSpace.fg_homotopyGroup_sphere
/-- info: 'TopComb.MooreSpace.fg_homotopyGroup_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.fg_homotopyGroup_sphere

#check TopComb.MooreSpace.isNConnected_outer
/-- info: 'TopComb.MooreSpace.isNConnected_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isNConnected_outer

#check TopComb.MooreSpace.isNConnected_inner
/-- info: 'TopComb.MooreSpace.isNConnected_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.isNConnected_inner

#check TopComb.MooreSpace.exists_map_outer_eq
/-- info: 'TopComb.MooreSpace.exists_map_outer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_map_outer_eq

#check TopComb.MooreSpace.exists_comp_homotopic
/-- info: 'TopComb.MooreSpace.exists_comp_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_comp_homotopic

#check TopComb.MooreSpace.exists_coneMap_comp_homotopic
/-- info: 'TopComb.MooreSpace.exists_coneMap_comp_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_coneMap_comp_homotopic

#check TopComb.MooreSpace.exists_card_homotopyGroup_cone
/-- info: 'TopComb.MooreSpace.exists_card_homotopyGroup_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_card_homotopyGroup_cone

#check TopComb.MooreSpace.exists_degree_two
/-- info: 'TopComb.MooreSpace.exists_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_degree_two

#check TopComb.MooreSpace.natAbs_sphereDegree_iter
/-- info: 'TopComb.MooreSpace.natAbs_sphereDegree_iter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.natAbs_sphereDegree_iter

#check TopComb.MooreSpace.nontrivial_cohomology_sphere
/-- info: 'TopComb.MooreSpace.nontrivial_cohomology_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.nontrivial_cohomology_sphere

#check TopComb.MooreSpace.exists_finite_model
/-- info: 'TopComb.MooreSpace.exists_finite_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MooreSpace.exists_finite_model
