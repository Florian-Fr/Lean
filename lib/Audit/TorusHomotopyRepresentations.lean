module

import TopComb.EquivariantHomotopy.TorusRep.CellBounds
import TopComb.EquivariantHomotopy.TorusRep.CellExtension
import TopComb.EquivariantHomotopy.TorusRep.CharacterKernels
import TopComb.EquivariantHomotopy.TorusRep.Classification
import TopComb.EquivariantHomotopy.TorusRep.DegreeConstancy
import TopComb.EquivariantHomotopy.TorusRep.EquivalenceByDimension
import TopComb.EquivariantHomotopy.TorusRep.JoinClassification
import TopComb.EquivariantHomotopy.TorusRep.JoinMaps
import TopComb.EquivariantHomotopy.TorusRep.LinearGenerators
import TopComb.EquivariantHomotopy.TorusRep.LinearModel
import TopComb.EquivariantHomotopy.TorusRep.LinearSplitting
import TopComb.EquivariantHomotopy.TorusRep.Polydisc
import TopComb.EquivariantHomotopy.TorusRep.PolydiscExtension
import TopComb.EquivariantHomotopy.TorusRep.RationalSpheres
import TopComb.EquivariantHomotopy.TorusRep.RealRepresentationRing
import TopComb.EquivariantHomotopy.TorusRep.RepresentationGroups
import TopComb.EquivariantHomotopy.TorusRep.SphereExtension
import TopComb.EquivariantHomotopy.TorusRep.StableLinearity

#check @TopComb.TorusRep.diskExtension_of_hasIndex
/--
info: 'TopComb.TorusRep.diskExtension_of_hasIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.diskExtension_of_hasIndex

#check @TopComb.TorusRep.exists_arc
/--
info: 'TopComb.TorusRep.exists_arc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_arc

#check @TopComb.TorusRep.halfPoint
/--
info: 'TopComb.TorusRep.halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.halfPoint

#check @TopComb.TorusRep.norm_halfPoint
/--
info: 'TopComb.TorusRep.norm_halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.norm_halfPoint

#check @TopComb.TorusRep.continuous_halfPoint
/--
info: 'TopComb.TorusRep.continuous_halfPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_halfPoint

#check @TopComb.TorusRep.halfPoint_injective
/--
info: 'TopComb.TorusRep.halfPoint_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.halfPoint_injective

#check @TopComb.TorusRep.not_hasCoveringDimLT_isotropy
/--
info: 'TopComb.TorusRep.not_hasCoveringDimLT_isotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.not_hasCoveringDimLT_isotropy

#check @TopComb.TorusRep.not_hasCoveringDimLT_isotropy_succ
/--
info: 'TopComb.TorusRep.not_hasCoveringDimLT_isotropy_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.not_hasCoveringDimLT_isotropy_succ

#check @TopComb.TorusRep.dimension_antitone
/--
info: 'TopComb.TorusRep.dimension_antitone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dimension_antitone

#check @TopComb.TorusRep.cell_lt
/--
info: 'TopComb.TorusRep.cell_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cell_lt

#check @TopComb.TorusRep.cell_succ_lt
/--
info: 'TopComb.TorusRep.cell_succ_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cell_succ_lt

#check @TopComb.cellProblem
/--
info: 'TopComb.cellProblem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellProblem

#check @TopComb.GCellAttachment.exists_extend_equivariant
/--
info: 'TopComb.GCellAttachment.exists_extend_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.exists_extend_equivariant

#check @TopComb.RelGCWComplex.exists_extend_equivariant
/--
info: 'TopComb.RelGCWComplex.exists_extend_equivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_equivariant

#check @TopComb.TorusRep.finite_kernels
/--
info: 'TopComb.TorusRep.finite_kernels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finite_kernels

#check @TopComb.TorusRep.finite_stabilizers
/--
info: 'TopComb.TorusRep.finite_stabilizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finite_stabilizers

#check @TopComb.TorusRep.compactSpace_of_finiteComplex
/--
info: 'TopComb.TorusRep.compactSpace_of_finiteComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.compactSpace_of_finiteComplex

#check @TopComb.TorusRep.exists_sum_eq
/--
info: 'TopComb.TorusRep.exists_sum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_sum_eq

#check @TopComb.TorusRep.origin
/--
info: 'TopComb.TorusRep.origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.origin

#check @TopComb.TorusRep.smul_origin
/--
info: 'TopComb.TorusRep.smul_origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_origin

#check @TopComb.TorusRep.count_top
/--
info: 'TopComb.TorusRep.count_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.count_top

#check @TopComb.TorusRep.homotopyBase
/--
info: 'TopComb.TorusRep.homotopyBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.homotopyBase

#check @TopComb.TorusRep.mapBase
/--
info: 'TopComb.TorusRep.mapBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mapBase

#check @TopComb.TorusRep.isClosed_stationary
/--
info: 'TopComb.TorusRep.isClosed_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_stationary

#check @TopComb.TorusRep.isClosed_mapBase
/--
info: 'TopComb.TorusRep.isClosed_mapBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_mapBase

#check @TopComb.TorusRep.isClosed_homotopyBase
/--
info: 'TopComb.TorusRep.isClosed_homotopyBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_homotopyBase

#check @TopComb.TorusRep.smul_mem_mapBase
/--
info: 'TopComb.TorusRep.smul_mem_mapBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_mem_mapBase

#check @TopComb.TorusRep.smul_mem_homotopyBase
/--
info: 'TopComb.TorusRep.smul_mem_homotopyBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_mem_homotopyBase

#check @TopComb.TorusRep.cellHomeomorph
/--
info: 'TopComb.TorusRep.cellHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cellHomeomorph

#check @TopComb.TorusRep.cellHomeomorph_boundary
/--
info: 'TopComb.TorusRep.cellHomeomorph_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cellHomeomorph_boundary

#check @TopComb.TorusRep.stationary_iff
/--
info: 'TopComb.TorusRep.stationary_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.stationary_iff

#check @TopComb.TorusRep.extends_cell
/--
info: 'TopComb.TorusRep.extends_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.extends_cell

#check @TopComb.TorusRep.exists_extend_map
/--
info: 'TopComb.TorusRep.exists_extend_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_extend_map

#check @TopComb.TorusRep.exists_extend_homotopy
/--
info: 'TopComb.TorusRep.exists_extend_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_extend_homotopy

#check @TopComb.trivialRep
/--
info: 'TopComb.trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialRep

#check @TopComb.modelMap
/--
info: 'TopComb.modelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.modelMap

#check @TopComb.isStable_model
/--
info: 'TopComb.isStable_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isStable_model

#check @TopComb.selfDegree_model
/--
info: 'TopComb.selfDegree_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.selfDegree_model

#check @TopComb.homotopic_of_degree_eq
/--
info: 'TopComb.homotopic_of_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopic_of_degree_eq

#check @TopComb.exists_degree_eq
/--
info: 'TopComb.exists_degree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_degree_eq

#check @TopComb.TorusRep.join_isGHomotopic_of_trivial
/--
info: 'TopComb.TorusRep.join_isGHomotopic_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.join_isGHomotopic_of_trivial

#check @TopComb.TorusRep.selfDegree_gmap
/--
info: 'TopComb.TorusRep.selfDegree_gmap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.selfDegree_gmap

#check @TopComb.TorusRep.selfDegree_congr
/--
info: 'TopComb.TorusRep.selfDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.selfDegree_congr

#check @TopComb.TorusRep.selfDegree_eq_top
/--
info: 'TopComb.TorusRep.selfDegree_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.selfDegree_eq_top

#check @TopComb.TorusRep.associated_degreeFunction_top
/--
info: 'TopComb.TorusRep.associated_degreeFunction_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.associated_degreeFunction_top

#check @TopComb.TorusRep.t2Space_of_generalized
/--
info: 'TopComb.TorusRep.t2Space_of_generalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.t2Space_of_generalized

#check @TopComb.TorusRep.pointIncl
/--
info: 'TopComb.TorusRep.pointIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.pointIncl

#check @TopComb.TorusRep.pointIncl_fixed
/--
info: 'TopComb.TorusRep.pointIncl_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.pointIncl_fixed

#check @TopComb.TorusRep.exists_map_of_stationary
/--
info: 'TopComb.TorusRep.exists_map_of_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_map_of_stationary

#check @TopComb.TorusRep.isGHomotopic_id_of_stationary
/--
info: 'TopComb.TorusRep.isGHomotopic_id_of_stationary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isGHomotopic_id_of_stationary

#check @TopComb.TorusRep.gHomotopyEquivalent_join
/--
info: 'TopComb.TorusRep.gHomotopyEquivalent_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.gHomotopyEquivalent_join

#check @TopComb.TorusRep.gHomotopyEquivalent_of_dimensions
/--
info: 'TopComb.TorusRep.gHomotopyEquivalent_of_dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.gHomotopyEquivalent_of_dimensions

#check @TopComb.TorusRep.sphereIncl
/--
info: 'TopComb.TorusRep.sphereIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sphereIncl

#check @TopComb.TorusRep.sphereIncl_smul
/--
info: 'TopComb.TorusRep.sphereIncl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sphereIncl_smul

#check @TopComb.TorusRep.joinMap_sphere
/--
info: 'TopComb.TorusRep.joinMap_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.joinMap_sphere

#check @TopComb.TorusRep.size_origin
/--
info: 'TopComb.TorusRep.size_origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.size_origin

#check @TopComb.TorusRep.comp_clamp
/--
info: 'TopComb.TorusRep.comp_clamp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.comp_clamp

#check @TopComb.TorusRep.isEmpty_join
/--
info: 'TopComb.TorusRep.isEmpty_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isEmpty_join

#check @TopComb.TorusRep.exists_sphere_map
/--
info: 'TopComb.TorusRep.exists_sphere_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_sphere_map

#check @TopComb.TorusRep.exists_sphere_homotopy
/--
info: 'TopComb.TorusRep.exists_sphere_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_sphere_homotopy

#check @TopComb.TorusRep.exists_join_map
/--
info: 'TopComb.TorusRep.exists_join_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_join_map

#check @TopComb.TorusRep.join_isGHomotopic
/--
info: 'TopComb.TorusRep.join_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.join_isGHomotopic

#check @TopComb.TorusRep.vec
/--
info: 'TopComb.TorusRep.vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vec

#check @TopComb.TorusRep.continuous_vec
/--
info: 'TopComb.TorusRep.continuous_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_vec

#check @TopComb.TorusRep.vec_injective
/--
info: 'TopComb.TorusRep.vec_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vec_injective

#check @TopComb.TorusRep.continuous_of_vec
/--
info: 'TopComb.TorusRep.continuous_of_vec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_of_vec

#check @TopComb.TorusRep.mag
/--
info: 'TopComb.TorusRep.mag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mag

#check @TopComb.TorusRep.continuous_mag
/--
info: 'TopComb.TorusRep.continuous_mag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_mag

#check @TopComb.TorusRep.mag_eq_one_iff
/--
info: 'TopComb.TorusRep.mag_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mag_eq_one_iff

#check @TopComb.TorusRep.norm_vec_smul
/--
info: 'TopComb.TorusRep.norm_vec_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.norm_vec_smul

#check @TopComb.TorusRep.mag_smul
/--
info: 'TopComb.TorusRep.mag_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mag_smul

#check @TopComb.TorusRep.scale
/--
info: 'TopComb.TorusRep.scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scale

#check @TopComb.TorusRep.vec_scale
/--
info: 'TopComb.TorusRep.vec_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vec_scale

#check @TopComb.TorusRep.scale_one
/--
info: 'TopComb.TorusRep.scale_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scale_one

#check @TopComb.TorusRep.scale_zero
/--
info: 'TopComb.TorusRep.scale_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scale_zero

#check @TopComb.TorusRep.scale_smul
/--
info: 'TopComb.TorusRep.scale_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scale_smul

#check @TopComb.TorusRep.mag_scale
/--
info: 'TopComb.TorusRep.mag_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mag_scale

#check @TopComb.TorusRep.dir
/--
info: 'TopComb.TorusRep.dir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dir

#check @TopComb.TorusRep.vec_dir
/--
info: 'TopComb.TorusRep.vec_dir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vec_dir

#check @TopComb.TorusRep.dir_smul
/--
info: 'TopComb.TorusRep.dir_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dir_smul

#check @TopComb.TorusRep.continuous_dir
/--
info: 'TopComb.TorusRep.continuous_dir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_dir

#check @TopComb.TorusRep.scale_dir
/--
info: 'TopComb.TorusRep.scale_dir' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.scale_dir

#check @TopComb.TorusRep.mag_sphere
/--
info: 'TopComb.TorusRep.mag_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mag_sphere

#check @TopComb.TorusRep.dir_scale
/--
info: 'TopComb.TorusRep.dir_scale' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dir_scale

#check @TopComb.TorusRep.joinMap
/--
info: 'TopComb.TorusRep.joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.joinMap

#check @TopComb.TorusRep.joinMap_smul
/--
info: 'TopComb.TorusRep.joinMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.joinMap_smul

#check @TopComb.TorusRep.ball
/--
info: 'TopComb.TorusRep.ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ball

#check @TopComb.TorusRep.ball_of_lt
/--
info: 'TopComb.TorusRep.ball_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ball_of_lt

#check @TopComb.TorusRep.ball_of_not_lt
/--
info: 'TopComb.TorusRep.ball_of_not_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ball_of_not_lt

#check @TopComb.TorusRep.mag_ball
/--
info: 'TopComb.TorusRep.mag_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mag_ball

#check @TopComb.TorusRep.continuous_ball
/--
info: 'TopComb.TorusRep.continuous_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_ball

#check @TopComb.TorusRep.ball_smul
/--
info: 'TopComb.TorusRep.ball_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ball_smul

#check @TopComb.TorusRep.joinMap_ball
/--
info: 'TopComb.TorusRep.joinMap_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.joinMap_ball

#check @TopComb.TorusRep.clampWt
/--
info: 'TopComb.TorusRep.clampWt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clampWt

#check @TopComb.TorusRep.pos_of_clampWt
/--
info: 'TopComb.TorusRep.pos_of_clampWt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.pos_of_clampWt

#check @TopComb.TorusRep.lt_one_of_clampWt
/--
info: 'TopComb.TorusRep.lt_one_of_clampWt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.lt_one_of_clampWt

#check @TopComb.TorusRep.clamp
/--
info: 'TopComb.TorusRep.clamp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clamp

#check @TopComb.TorusRep.clamp_zero
/--
info: 'TopComb.TorusRep.clamp_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clamp_zero

#check @TopComb.TorusRep.clamp_smul
/--
info: 'TopComb.TorusRep.clamp_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clamp_smul

#check @TopComb.TorusRep.clamp_isGHomotopic
/--
info: 'TopComb.TorusRep.clamp_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clamp_isGHomotopic

#check @TopComb.TorusRep.clampOne
/--
info: 'TopComb.TorusRep.clampOne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clampOne

#check @TopComb.TorusRep.clampOne_wt
/--
info: 'TopComb.TorusRep.clampOne_wt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.clampOne_wt

#check @TopComb.TorusRep.exists_join_family
/--
info: 'TopComb.TorusRep.exists_join_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_join_family

#check @TopComb.TorusRep.finiteComplex_of_trivial
/--
info: 'TopComb.TorusRep.finiteComplex_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteComplex_of_trivial

#check @TopComb.TorusRep.vecAction
/--
info: 'TopComb.TorusRep.vecAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vecAction

#check @TopComb.TorusRep.vecAction_isometric
/--
info: 'TopComb.TorusRep.vecAction_isometric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vecAction_isometric

#check @TopComb.TorusRep.vecAction_add
/--
info: 'TopComb.TorusRep.vecAction_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.vecAction_add

#check @TopComb.TorusRep.dim_vecAction
/--
info: 'TopComb.TorusRep.dim_vecAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dim_vecAction

#check @TopComb.TorusRep.hasDimensions_dim
/--
info: 'TopComb.TorusRep.hasDimensions_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasDimensions_dim

#check @TopComb.TorusRep.ordinary_repSphere_of_finite
/--
info: 'TopComb.TorusRep.ordinary_repSphere_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ordinary_repSphere_of_finite

#check @TopComb.TorusRep.exists_homeomorph_of_dim
/--
info: 'TopComb.TorusRep.exists_homeomorph_of_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_homeomorph_of_dim

#check @TopComb.TorusRep.trivialSphereRep
/--
info: 'TopComb.TorusRep.trivialSphereRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.trivialSphereRep

#check @TopComb.TorusRep.finiteComplex_trivialSphere
/--
info: 'TopComb.TorusRep.finiteComplex_trivialSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteComplex_trivialSphere

#check @TopComb.TorusRep.dim_trivialSphereRep
/--
info: 'TopComb.TorusRep.dim_trivialSphereRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dim_trivialSphereRep

#check @TopComb.TorusRep.characterCircle
/--
info: 'TopComb.TorusRep.characterCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.characterCircle

#check @TopComb.TorusRep.finiteComplex_characterCircle
/--
info: 'TopComb.TorusRep.finiteComplex_characterCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteComplex_characterCircle

#check @TopComb.TorusRep.CharSpace
/--
info: 'TopComb.TorusRep.CharSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.CharSpace

#check @TopComb.TorusRep.charRep
/--
info: 'TopComb.TorusRep.charRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.charRep

#check @TopComb.TorusRep.charRep_apply
/--
info: 'TopComb.TorusRep.charRep_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.charRep_apply

#check @TopComb.TorusRep.hasDimensions_repSphere
/--
info: 'TopComb.TorusRep.hasDimensions_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasDimensions_repSphere

#check @TopComb.TorusRep.exists_homeomorph_repSphere
/--
info: 'TopComb.TorusRep.exists_homeomorph_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_homeomorph_repSphere

#check @TopComb.TorusRep.hasDimensions_polySphere
/--
info: 'TopComb.TorusRep.hasDimensions_polySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.hasDimensions_polySphere

#check @TopComb.TorusRep.even_card_kernels
/--
info: 'TopComb.TorusRep.even_card_kernels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.even_card_kernels

#check @TopComb.TorusRep.exists_splitting
/--
info: 'TopComb.TorusRep.exists_splitting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_splitting

#check @TopComb.TorusRep.Disc
/--
info: 'TopComb.TorusRep.Disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Disc

#check @TopComb.TorusRep.rot
/--
info: 'TopComb.TorusRep.rot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rot

#check @TopComb.TorusRep.ray
/--
info: 'TopComb.TorusRep.ray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ray

#check @TopComb.TorusRep.rot_one
/--
info: 'TopComb.TorusRep.rot_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rot_one

#check @TopComb.TorusRep.rot_mul
/--
info: 'TopComb.TorusRep.rot_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rot_mul

#check @TopComb.TorusRep.norm_rot
/--
info: 'TopComb.TorusRep.norm_rot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.norm_rot

#check @TopComb.TorusRep.norm_ray
/--
info: 'TopComb.TorusRep.norm_ray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.norm_ray

#check @TopComb.TorusRep.continuous_rot
/--
info: 'TopComb.TorusRep.continuous_rot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_rot

#check @TopComb.TorusRep.continuous_ray
/--
info: 'TopComb.TorusRep.continuous_ray' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_ray

#check @TopComb.TorusRep.exists_polar
/--
info: 'TopComb.TorusRep.exists_polar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_polar

#check @TopComb.TorusRep.zero
/--
info: 'TopComb.TorusRep.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.zero

#check @TopComb.TorusRep.ray_zero
/--
info: 'TopComb.TorusRep.ray_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ray_zero

#check @TopComb.TorusRep.ray_eq_zero_iff
/--
info: 'TopComb.TorusRep.ray_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.ray_eq_zero_iff

#check @TopComb.TorusRep.norm_ray_eq_one_iff
/--
info: 'TopComb.TorusRep.norm_ray_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.norm_ray_eq_one_iff

#check @TopComb.TorusRep.rot_zero
/--
info: 'TopComb.TorusRep.rot_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rot_zero

#check @TopComb.TorusRep.rot_eq_zero_iff
/--
info: 'TopComb.TorusRep.rot_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rot_eq_zero_iff

#check @TopComb.TorusRep.rot_ray_inj
/--
info: 'TopComb.TorusRep.rot_ray_inj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rot_ray_inj

#check @TopComb.TorusRep.exists_spread
/--
info: 'TopComb.TorusRep.exists_spread' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_spread

#check @TopComb.TorusRep.Triv
/--
info: 'TopComb.TorusRep.Triv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Triv

#check @TopComb.TorusRep.smul_triv
/--
info: 'TopComb.TorusRep.smul_triv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_triv

#check @TopComb.TorusRep.CharDisc
/--
info: 'TopComb.TorusRep.CharDisc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.CharDisc

#check @TopComb.TorusRep.smul_charDisc
/--
info: 'TopComb.TorusRep.smul_charDisc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_charDisc

#check @TopComb.TorusRep.Extends
/--
info: 'TopComb.TorusRep.Extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Extends

#check @TopComb.TorusRep.cylBoundary
/--
info: 'TopComb.TorusRep.cylBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cylBoundary

#check @TopComb.TorusRep.isClosed_cylBoundary
/--
info: 'TopComb.TorusRep.isClosed_cylBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_cylBoundary

#check @TopComb.TorusRep.discBoundary
/--
info: 'TopComb.TorusRep.discBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.discBoundary

#check @TopComb.TorusRep.rayMap
/--
info: 'TopComb.TorusRep.rayMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rayMap

#check @TopComb.TorusRep.rayMap_mem
/--
info: 'TopComb.TorusRep.rayMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rayMap_mem

#check @TopComb.TorusRep.sectorMap
/--
info: 'TopComb.TorusRep.sectorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sectorMap

#check @TopComb.TorusRep.sectorMap_mem
/--
info: 'TopComb.TorusRep.sectorMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sectorMap_mem

#check @TopComb.TorusRep.exists_extend_step_of_surjective
/--
info: 'TopComb.TorusRep.exists_extend_step_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_extend_step_of_surjective

#check @TopComb.TorusRep.exists_extend_step_of_finite
/--
info: 'TopComb.TorusRep.exists_extend_step_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_extend_step_of_finite

#check @TopComb.TorusRep.DiskExtension
/--
info: 'TopComb.TorusRep.DiskExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.DiskExtension

#check @TopComb.TorusRep.circle_subgroup
/--
info: 'TopComb.TorusRep.circle_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.circle_subgroup

#check @TopComb.TorusRep.Extends.congr
/--
info: 'TopComb.TorusRep.Extends.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Extends.congr

#check @TopComb.TorusRep.Extends.congr_set
/--
info: 'TopComb.TorusRep.Extends.congr_set' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Extends.congr_set

#check @TopComb.TorusRep.Extends.succ
/--
info: 'TopComb.TorusRep.Extends.succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Extends.succ

#check @TopComb.TorusRep.Poly
/--
info: 'TopComb.TorusRep.Poly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Poly

#check @TopComb.TorusRep.size
/--
info: 'TopComb.TorusRep.size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.size

#check @TopComb.TorusRep.continuous_size
/--
info: 'TopComb.TorusRep.continuous_size' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuous_size

#check @TopComb.TorusRep.size_smul
/--
info: 'TopComb.TorusRep.size_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.size_smul

#check @TopComb.TorusRep.polyBoundary
/--
info: 'TopComb.TorusRep.polyBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.polyBoundary

#check @TopComb.TorusRep.isClosed_polyBoundary
/--
info: 'TopComb.TorusRep.isClosed_polyBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_polyBoundary

#check @TopComb.TorusRep.smul_mem_polyBoundary
/--
info: 'TopComb.TorusRep.smul_mem_polyBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.smul_mem_polyBoundary

#check @TopComb.TorusRep.count
/--
info: 'TopComb.TorusRep.count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.count

#check @TopComb.TorusRep.count_succ
/--
info: 'TopComb.TorusRep.count_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.count_succ

#check @TopComb.TorusRep.consHomeomorph
/--
info: 'TopComb.TorusRep.consHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.consHomeomorph

#check @TopComb.TorusRep.consHomeomorph_smul
/--
info: 'TopComb.TorusRep.consHomeomorph_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.consHomeomorph_smul

#check @TopComb.TorusRep.cylHomeomorph
/--
info: 'TopComb.TorusRep.cylHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cylHomeomorph

#check @TopComb.TorusRep.cylHomeomorph_mem
/--
info: 'TopComb.TorusRep.cylHomeomorph_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.cylHomeomorph_mem

#check @TopComb.TorusRep.Extends.cylinder
/--
info: 'TopComb.TorusRep.Extends.cylinder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Extends.cylinder

#check @TopComb.TorusRep.Extends.cylinder₂
/--
info: 'TopComb.TorusRep.Extends.cylinder₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Extends.cylinder₂

#check @TopComb.TorusRep.extends_polydisc
/--
info: 'TopComb.TorusRep.extends_polydisc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.extends_polydisc

#check @TopComb.TorusRep.puncturedBoundary
/--
info: 'TopComb.TorusRep.puncturedBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.puncturedBoundary

#check @TopComb.TorusRep.extends_punctured
/--
info: 'TopComb.TorusRep.extends_punctured' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.extends_punctured

#check @TopComb.TorusRep.rankENat_cohomology_point_le_rat
/--
info: 'TopComb.TorusRep.rankENat_cohomology_point_le_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rankENat_cohomology_point_le_rat

#check @TopComb.TorusRep.rankENat_cohomology_singleton_rat
/--
info: 'TopComb.TorusRep.rankENat_cohomology_singleton_rat' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rankENat_cohomology_singleton_rat

#check @TopComb.TorusRep.isRatCohomologySphere_onePoint
/--
info: 'TopComb.TorusRep.isRatCohomologySphere_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isRatCohomologySphere_onePoint

#check @TopComb.TorusRep.isRatCohomologySphere_sphere
/--
info: 'TopComb.TorusRep.isRatCohomologySphere_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isRatCohomologySphere_sphere

#check @TopComb.TorusRep.isRatCohomologySphere_of_hasIndex
/--
info: 'TopComb.TorusRep.isRatCohomologySphere_of_hasIndex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isRatCohomologySphere_of_hasIndex

#check @TopComb.TorusRep.exists_orthogonal_model
/--
info: 'TopComb.TorusRep.exists_orthogonal_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_orthogonal_model

#check @TopComb.TorusRep.toContFDRep
/--
info: 'TopComb.TorusRep.toContFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.toContFDRep

#check @TopComb.TorusRep.rank_toContFDRep
/--
info: 'TopComb.TorusRep.rank_toContFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.rank_toContFDRep

#check @TopComb.TorusRep.sphereClass
/--
info: 'TopComb.TorusRep.sphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sphereClass

#check @TopComb.TorusRep.Dim_sphereClass
/--
info: 'TopComb.TorusRep.Dim_sphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Dim_sphereClass

#check @TopComb.TorusRep.modelClass
/--
info: 'TopComb.TorusRep.modelClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.modelClass

#check @TopComb.TorusRep.Dim_modelClass
/--
info: 'TopComb.TorusRep.Dim_modelClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Dim_modelClass

#check @TopComb.TorusRep.sphereHom
/--
info: 'TopComb.TorusRep.sphereHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sphereHom

#check @TopComb.TorusRep.Dim_sphereHom
/--
info: 'TopComb.TorusRep.Dim_sphereHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Dim_sphereHom

#check @TopComb.TorusRep.sphereHom_of
/--
info: 'TopComb.TorusRep.sphereHom_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sphereHom_of

#check @TopComb.TorusRep.sphereHom_bijective
/--
info: 'TopComb.TorusRep.sphereHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.sphereHom_bijective

#check @TopComb.TorusRep.finiteSphereHom
/--
info: 'TopComb.TorusRep.finiteSphereHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteSphereHom

#check @TopComb.TorusRep.finiteSphereHom_bijective
/--
info: 'TopComb.TorusRep.finiteSphereHom_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteSphereHom_bijective

#check @TopComb.TorusRep.map_finiteSphereHom_injective
/--
info: 'TopComb.TorusRep.map_finiteSphereHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_finiteSphereHom_injective

#check @TopComb.TorusRep.map_finite_injective
/--
info: 'TopComb.TorusRep.map_finite_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_finite_injective

#check @TopComb.TorusRep.generatedTypes
/--
info: 'TopComb.TorusRep.generatedTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.generatedTypes

#check @TopComb.TorusRep.finiteRepTypes
/--
info: 'TopComb.TorusRep.finiteRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteRepTypes

#check @TopComb.TorusRep.repTypes
/--
info: 'TopComb.TorusRep.repTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.repTypes

#check @TopComb.TorusRep.generalizedRepTypes
/--
info: 'TopComb.TorusRep.generalizedRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.generalizedRepTypes

#check @TopComb.TorusRep.generatedTypes_mono
/--
info: 'TopComb.TorusRep.generatedTypes_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.generatedTypes_mono

#check @TopComb.TorusRep.finiteRepTypes_le
/--
info: 'TopComb.TorusRep.finiteRepTypes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finiteRepTypes_le

#check @TopComb.TorusRep.repTypes_le
/--
info: 'TopComb.TorusRep.repTypes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.repTypes_le

#check @TopComb.TorusRep.generalizedRepTypes_le
/--
info: 'TopComb.TorusRep.generalizedRepTypes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.generalizedRepTypes_le

#check @TopComb.TorusRep.mk_mem_generatedTypes
/--
info: 'TopComb.TorusRep.mk_mem_generatedTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mk_mem_generatedTypes

#check @TopComb.TorusRep.generatedTypes_eq
/--
info: 'TopComb.TorusRep.generatedTypes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.generatedTypes_eq

#check @TopComb.TorusRep.mk_eq_of_dim
/--
info: 'TopComb.TorusRep.mk_eq_of_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mk_eq_of_dim

#check @TopComb.TorusRep.mk_eq_add_of_dim
/--
info: 'TopComb.TorusRep.mk_eq_add_of_dim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mk_eq_add_of_dim

#check @TopComb.TorusRep.dim_charRep
/--
info: 'TopComb.TorusRep.dim_charRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.dim_charRep

#check @TopComb.TorusRep.mk_trivialSphere_mem
/--
info: 'TopComb.TorusRep.mk_trivialSphere_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mk_trivialSphere_mem

#check @TopComb.TorusRep.mk_charRep_mem
/--
info: 'TopComb.TorusRep.mk_charRep_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mk_charRep_mem

#check @TopComb.TorusRep.linearTypes_le_finiteRepTypes
/--
info: 'TopComb.TorusRep.linearTypes_le_finiteRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.linearTypes_le_finiteRepTypes

#check @TopComb.TorusRep.exists_stable_linear
/--
info: 'TopComb.TorusRep.exists_stable_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_stable_linear

#check @TopComb.TorusRep.Dim_linear_injective
/--
info: 'TopComb.TorusRep.Dim_linear_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.Dim_linear_injective

#check @TopComb.TorusRep.map_linear_injective
/--
info: 'TopComb.TorusRep.map_linear_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_linear_injective

#check @TopComb.TorusRep.map_linear_surjective
/--
info: 'TopComb.TorusRep.map_linear_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_linear_surjective

#check @TopComb.TorusRep.map_linear_bijective
/--
info: 'TopComb.TorusRep.map_linear_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.map_linear_bijective

#check @TopComb.TorusRep.PolySphere
/--
info: 'TopComb.TorusRep.PolySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.PolySphere

#check @TopComb.TorusRep.isClosed_polySphere
/--
info: 'TopComb.TorusRep.isClosed_polySphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.isClosed_polySphere

#check @TopComb.TorusRep.FundamentalSet
/--
info: 'TopComb.TorusRep.FundamentalSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.FundamentalSet

#check @TopComb.TorusRep.CylinderSides
/--
info: 'TopComb.TorusRep.CylinderSides' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.CylinderSides

#check @TopComb.TorusRep.exists_retraction
/--
info: 'TopComb.TorusRep.exists_retraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_retraction

#check @TopComb.TorusRep.exists_glue
/--
info: 'TopComb.TorusRep.exists_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_glue

#check @TopComb.TorusRep.extends_sphere
/--
info: 'TopComb.TorusRep.extends_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.extends_sphere

#check @TopComb.TorusRep.coordinateAction
/--
info: 'TopComb.TorusRep.coordinateAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.coordinateAction

#check @TopComb.TorusRep.coordinateAction_smul
/--
info: 'TopComb.TorusRep.coordinateAction_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.coordinateAction_smul

#check @TopComb.TorusRep.continuousSMul_coordinate
/--
info: 'TopComb.TorusRep.continuousSMul_coordinate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.continuousSMul_coordinate

#check @TopComb.TorusRep.coordinateChar
/--
info: 'TopComb.TorusRep.coordinateChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.coordinateChar

#check @TopComb.TorusRep.coordinateChar_surjective
/--
info: 'TopComb.TorusRep.coordinateChar_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.coordinateChar_surjective

#check @TopComb.TorusRep.mem_ker_coordinateChar
/--
info: 'TopComb.TorusRep.mem_ker_coordinateChar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.mem_ker_coordinateChar

#check @TopComb.TorusRep.coordinateFixed
/--
info: 'TopComb.TorusRep.coordinateFixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.coordinateFixed

#check @TopComb.TorusRep.shiftedSphere_eq
/--
info: 'TopComb.TorusRep.shiftedSphere_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.shiftedSphere_eq

#check @TopComb.TorusRep.exists_multiplicities
/--
info: 'TopComb.TorusRep.exists_multiplicities' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_multiplicities

#check @TopComb.TorusRep.exists_family
/--
info: 'TopComb.TorusRep.exists_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_family

#check @TopComb.TorusRep.finite_stabilizers_repSphere
/--
info: 'TopComb.TorusRep.finite_stabilizers_repSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.finite_stabilizers_repSphere

#check @TopComb.TorusRep.exists_characters
/--
info: 'TopComb.TorusRep.exists_characters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TorusRep.exists_characters
