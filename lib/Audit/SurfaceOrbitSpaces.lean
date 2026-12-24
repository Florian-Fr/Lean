module

import TopComb.Cech.AbelianTorsors
import TopComb.Manifold.TopologicalSurface.Orientable
import TopComb.TransformationGroups.SurfaceOrbitSpaceCone
import TopComb.TransformationGroups.SurfaceOrbitSpaceThree
import TopComb.Cech.AbelianTorsorsCohomology
import TopComb.Cech.TorsorMonodromy
import TopComb.Cech.TorsorWinding
import TopComb.Manifold.TopologicalSurface.PointWinding
import TopComb.TransformationGroups.SurfaceOrbitSpaceRotation
import TopComb.TransformationGroups.SurfaceOrbitSpaceTorsor
import TopComb.TransformationGroups.SurfaceOrbitSpaceDisk
import TopComb.TransformationGroups.SurfaceOrbitSpaceSeparation
import TopComb.TransformationGroups.SurfaceOrbitSpaceAcyclic
import TopComb.TransformationGroups.SurfaceOrbitSpaceSides
import TopComb.TransformationGroups.SurfaceOrbitSpaceLabels
import TopComb.TransformationGroups.SurfaceOrbitSpaceConical
import TopComb.TransformationGroups.SurfaceOrbitSpaceEuclidean
import TopComb.Cech.LoopHomology
import TopComb.TransformationGroups.SpecialExceptionalTorsion
import TopComb.Cech.TorsorHomology
import TopComb.Cech.TorsorDescent
import TopComb.Manifold.TopologicalSurface.BoundaryHomology
import TopComb.TransformationGroups.SurfaceOrbitSpaceLoops
import TopComb.TransformationGroups.SurfaceOrbitSpaceSections
import TopComb.TransformationGroups.SurfaceOrbitSpaceHomology

/-! # Axiom audit of the library: orbit spaces of dimension two and three

Prints the public theorems of the modules on orbit spaces in codimension two and three (Bredon,
*Introduction to Compact Transformation Groups*, Sections IV.4 and IV.8) and of the general modules
they use, and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/SurfaceOrbitSpaces.lean`. -/

#check TopComb.Cech.trivialTorsorsOn_zmod_two_iff
/-- info: 'TopComb.Cech.trivialTorsorsOn_zmod_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialTorsorsOn_zmod_two_iff

#check TopComb.Cech.IsTorsorData.mono
/-- info: 'TopComb.Cech.IsTorsorData.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.mono

#check TopComb.Cech.IsTorsorData.comp
/-- info: 'TopComb.Cech.IsTorsorData.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.comp

#check TopComb.Cech.IsTorsorSection.eventually_sub_eq
/-- info: 'TopComb.Cech.IsTorsorSection.eventually_sub_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorSection.eventually_sub_eq

#check TopComb.Cech.TrivialTorsorsOn.homeomorph
/-- info: 'TopComb.Cech.TrivialTorsorsOn.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialTorsorsOn.homeomorph

#check TopComb.Cech.IsTorsorData.mem_torsorDomain
/-- info: 'TopComb.Cech.IsTorsorData.mem_torsorDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.mem_torsorDomain

#check TopComb.Cech.trivialTorsorsOn_univ_of_simplyConnected
/-- info: 'TopComb.Cech.trivialTorsorsOn_univ_of_simplyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialTorsorsOn_univ_of_simplyConnected

#check TopComb.Cech.exists_character_of_isTorsorData
/-- info: 'TopComb.Cech.exists_character_of_isTorsorData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_character_of_isTorsorData

#check TopComb.Cech.trivialTorsorsOn_orbitSpace
/-- info: 'TopComb.Cech.trivialTorsorsOn_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialTorsorsOn_orbitSpace

#check TopComb.Smith.cochainHom_vertexCochainOf
/-- info: 'TopComb.Smith.cochainHom_vertexCochainOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_vertexCochainOf

#check TopComb.Smith.tupleEval_vertexCochainOf
/-- info: 'TopComb.Smith.tupleEval_vertexCochainOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_vertexCochainOf

#check TopComb.Smith.tupleEval_d_edge_ring
/-- info: 'TopComb.Smith.tupleEval_d_edge_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_edge_ring

#check TopComb.Smith.tupleEval_d_vertex_ring
/-- info: 'TopComb.Smith.tupleEval_d_vertex_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_d_vertex_ring

#check TopComb.Smith.cohomologyMap_homologyπ_eq_zero_iff_ring
/-- info: 'TopComb.Smith.cohomologyMap_homologyπ_eq_zero_iff_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cohomologyMap_homologyπ_eq_zero_iff_ring

#check TopComb.Cech.exists_comp_eq_d_comp
/-- info: 'TopComb.Cech.exists_comp_eq_d_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_comp_eq_d_comp

#check TopComb.Cech.tupleEval_iCycles_cocycle
/-- info: 'TopComb.Cech.tupleEval_iCycles_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.tupleEval_iCycles_cocycle

#check TopComb.Cech.TrivialTorsorsOn.subsingleton_cohomology_one
/-- info: 'TopComb.Cech.TrivialTorsorsOn.subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialTorsorsOn.subsingleton_cohomology_one

#check TopComb.Cech.surjective_restrictMap_compl
/-- info: 'TopComb.Cech.surjective_restrictMap_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.surjective_restrictMap_compl

#check TopComb.Cech.subsingleton_cohomology_of_isClosedEmbedding
/-- info: 'TopComb.Cech.subsingleton_cohomology_of_isClosedEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_isClosedEmbedding

#check TopComb.Cech.subsingleton_modCohomology_of_torsionFree
/-- info: 'TopComb.Cech.subsingleton_modCohomology_of_torsionFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_modCohomology_of_torsionFree

#check TopComb.Surface.trivialDoubleCoversOn_of_isOrientable
/-- info: 'TopComb.Surface.trivialDoubleCoversOn_of_isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.trivialDoubleCoversOn_of_isOrientable

#check TopComb.OpenCone.isHomeomorph_sphereToSpace
/-- info: 'TopComb.OpenCone.isHomeomorph_sphereToSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isHomeomorph_sphereToSpace

#check TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_sphere
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_sphere

#check TopComb.norm_diskConePoint
/-- info: 'TopComb.norm_diskConePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_diskConePoint

#check TopComb.OpenCone.isHomeomorph_diskToHalfSpace
/-- info: 'TopComb.OpenCone.isHomeomorph_diskToHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isHomeomorph_diskToHalfSpace

#check TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_disk
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_disk

#check TopComb.eq_one_of_isOpen_ker
/-- info: 'TopComb.eq_one_of_isOpen_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_one_of_isOpen_ker

#check TopComb.isManifoldWithBoundaryOfDim_orthogonalSphere_one
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orthogonalSphere_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orthogonalSphere_one

#check TopComb.isManifoldWithBoundaryOfDim_orthogonal_two
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orthogonal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orthogonal_two

#check TopComb.eq_zero_of_orthogonalFixedSplit_mem
/-- info: 'TopComb.eq_zero_of_orthogonalFixedSplit_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_orthogonalFixedSplit_mem

#check TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace_of_isOrientable
/-- info: 'TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace_of_isOrientable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace_of_isOrientable

#check TopComb.conicalCharts_preimage_lowDimComponents_add
/-- info: 'TopComb.conicalCharts_preimage_lowDimComponents_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conicalCharts_preimage_lowDimComponents_add

#check TopComb.trivialDoubleCoversOn_compl_lowDimComponents_add
/-- info: 'TopComb.trivialDoubleCoversOn_compl_lowDimComponents_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialDoubleCoversOn_compl_lowDimComponents_add

#check TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_four
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents_four

#check TopComb.isOrientable_interior_compl_lowDimComponents_four
/-- info: 'TopComb.isOrientable_interior_compl_lowDimComponents_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrientable_interior_compl_lowDimComponents_four

#check TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimThree
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimThree

#check TopComb.isZero_singularHomology_one_compl_lowDimComponents_add
/-- info: 'TopComb.isZero_singularHomology_one_compl_lowDimComponents_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_singularHomology_one_compl_lowDimComponents_add

#check TopComb.Smith.cochainHom_edgeCochainOf
/-- info: 'TopComb.Smith.cochainHom_edgeCochainOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.cochainHom_edgeCochainOf

#check TopComb.Smith.tupleEval_edgeCochainOf
/-- info: 'TopComb.Smith.tupleEval_edgeCochainOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.tupleEval_edgeCochainOf

#check TopComb.Cech.exists_cohomologyMap_eq_zero_ring
/-- info: 'TopComb.Cech.exists_cohomologyMap_eq_zero_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_cohomologyMap_eq_zero_ring

#check TopComb.Cech.trivialTorsorsOn_of_subsingleton_cohomology_one
/-- info: 'TopComb.Cech.trivialTorsorsOn_of_subsingleton_cohomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialTorsorsOn_of_subsingleton_cohomology_one

#check TopComb.Cech.subsingleton_cohomology_one_iff_trivialTorsorsOn
/-- info: 'TopComb.Cech.subsingleton_cohomology_one_iff_trivialTorsorsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_one_iff_trivialTorsorsOn

#check TopComb.Cech.IsSectionAlong.comp
/-- info: 'TopComb.Cech.IsSectionAlong.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSectionAlong.comp

#check TopComb.Cech.IsTorsorData.exists_isSectionAlong
/-- info: 'TopComb.Cech.IsTorsorData.exists_isSectionAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.exists_isSectionAlong

#check TopComb.Cech.IsSectionAlong.sub_eq
/-- info: 'TopComb.Cech.IsSectionAlong.sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSectionAlong.sub_eq

#check TopComb.Cech.IsSectionAlong.eq_of_forall_eq
/-- info: 'TopComb.Cech.IsSectionAlong.eq_of_forall_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsSectionAlong.eq_of_forall_eq

#check TopComb.Cech.monodromy_eq
/-- info: 'TopComb.Cech.monodromy_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.monodromy_eq

#check TopComb.Cech.monodromy_eq_real
/-- info: 'TopComb.Cech.monodromy_eq_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.monodromy_eq_real

#check TopComb.Cech.IsTorsorData.monodromy_eq_of_homotopic
/-- info: 'TopComb.Cech.IsTorsorData.monodromy_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.monodromy_eq_of_homotopic

#check TopComb.Cech.monodromy_refl
/-- info: 'TopComb.Cech.monodromy_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.monodromy_refl

#check TopComb.Cech.IsTorsorData.monodromy_trans
/-- info: 'TopComb.Cech.IsTorsorData.monodromy_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.monodromy_trans

#check TopComb.Cech.IsTorsorData.monodromy_symm
/-- info: 'TopComb.Cech.IsTorsorData.monodromy_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.monodromy_symm

#check TopComb.Cech.monodromy_eq_sub
/-- info: 'TopComb.Cech.monodromy_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.monodromy_eq_sub

#check TopComb.Cech.IsTorsorData.exists_isTorsorSection
/-- info: 'TopComb.Cech.IsTorsorData.exists_isTorsorSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.exists_isTorsorSection

#check TopComb.Cech.exists_loopHomology_eq
/-- info: 'TopComb.Cech.exists_loopHomology_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_loopHomology_eq

#check TopComb.Cech.IsTorsorData.exists_homology_addMonoidHom
/-- info: 'TopComb.Cech.IsTorsorData.exists_homology_addMonoidHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.exists_homology_addMonoidHom

#check TopComb.Cech.trivialTorsorsOn_of_isZero_singularHomology_one
/-- info: 'TopComb.Cech.trivialTorsorsOn_of_isZero_singularHomology_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.trivialTorsorsOn_of_isZero_singularHomology_one

#check TopComb.Cech.exists_isTorsorData_of_localSections
/-- info: 'TopComb.Cech.exists_isTorsorData_of_localSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isTorsorData_of_localSections

#check TopComb.Cech.turns_int_mul
/-- info: 'TopComb.Cech.turns_int_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.turns_int_mul

#check TopComb.Cech.turns_zero
/-- info: 'TopComb.Cech.turns_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.turns_zero

#check TopComb.Cech.turns_add
/-- info: 'TopComb.Cech.turns_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.turns_add

#check TopComb.Cech.eventually_eq_of_exp_eq_one
/-- info: 'TopComb.Cech.eventually_eq_of_exp_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_eq_of_exp_eq_one

#check TopComb.Cech.eventually_turns_sub_eq
/-- info: 'TopComb.Cech.eventually_turns_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_turns_sub_eq

#check TopComb.Cech.IsLogSection.eventually_sub_eq
/-- info: 'TopComb.Cech.IsLogSection.eventually_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLogSection.eventually_sub_eq

#check TopComb.Cech.exists_isLogSection
/-- info: 'TopComb.Cech.exists_isLogSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isLogSection

#check TopComb.Cech.exists_isTorsorData_isLogSection
/-- info: 'TopComb.Cech.exists_isTorsorData_isLogSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isTorsorData_isLogSection

#check TopComb.Cech.eventually_add_turns_eq
/-- info: 'TopComb.Cech.eventually_add_turns_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_add_turns_eq

#check TopComb.Cech.exists_log_of_rotation
/-- info: 'TopComb.Cech.exists_log_of_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_log_of_rotation

#check TopComb.Cech.log_add_int
/-- info: 'TopComb.Cech.log_add_int' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.log_add_int

#check TopComb.Cech.exists_isLogSection_of_branched
/-- info: 'TopComb.Cech.exists_isLogSection_of_branched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isLogSection_of_branched

#check TopComb.Cech.natAbs_eq_one_of_isWindingAt
/-- info: 'TopComb.Cech.natAbs_eq_one_of_isWindingAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.natAbs_eq_one_of_isWindingAt

#check TopComb.Surface.windingModel_of_le
/-- info: 'TopComb.Surface.windingModel_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.windingModel_of_le

#check TopComb.Surface.windingModel_eq
/-- info: 'TopComb.Surface.windingModel_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.windingModel_eq

#check TopComb.Surface.continuousAt_windingModel
/-- info: 'TopComb.Surface.continuousAt_windingModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.continuousAt_windingModel

#check TopComb.Surface.eq_of_pow_eq_one
/-- info: 'TopComb.Surface.eq_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.eq_of_pow_eq_one

#check TopComb.Surface.windingModel_no_root
/-- info: 'TopComb.Surface.windingModel_no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.windingModel_no_root

#check TopComb.Surface.eventually_exists_homeomorph
/-- info: 'TopComb.Surface.eventually_exists_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.eventually_exists_homeomorph

#check TopComb.Surface.IsWindingAt.comp_homeomorph
/-- info: 'TopComb.Surface.IsWindingAt.comp_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.IsWindingAt.comp_homeomorph

#check TopComb.Surface.eventually_exists_isWindingAt
/-- info: 'TopComb.Surface.eventually_exists_isWindingAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.eventually_exists_isWindingAt

#check TopComb.Surface.exists_isWindingAt
/-- info: 'TopComb.Surface.exists_isWindingAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_isWindingAt

#check TopComb.Surface.exists_isWindingAt_of_homeomorph
/-- info: 'TopComb.Surface.exists_isWindingAt_of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.exists_isWindingAt_of_homeomorph

#check TopComb.exists_rotation_of_notMem_manifoldBoundary
/-- info: 'TopComb.exists_rotation_of_notMem_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rotation_of_notMem_manifoldBoundary

#check TopComb.exists_eq_exp_of_finite
/-- info: 'TopComb.exists_eq_exp_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_exp_of_finite

#check TopComb.exists_isRotationChart
/-- info: 'TopComb.exists_isRotationChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isRotationChart

#check TopComb.isConnected_ball_diff_singleton
/-- info: 'TopComb.isConnected_ball_diff_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnected_ball_diff_singleton

#check TopComb.IsRotationChart.mk_eq_iff
/-- info: 'TopComb.IsRotationChart.mk_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.mk_eq_iff

#check TopComb.IsRotationChart.isPrincipalOrbit
/-- info: 'TopComb.IsRotationChart.isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.isPrincipalOrbit

#check TopComb.IsRotationChart.exists_tube_at
/-- info: 'TopComb.IsRotationChart.exists_tube_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.exists_tube_at

#check TopComb.IsRotationChart.exists_isConnected_diff
/-- info: 'TopComb.IsRotationChart.exists_isConnected_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.exists_isConnected_diff

#check TopComb.IsRotationChart.exists_isTorsorData
/-- info: 'TopComb.IsRotationChart.exists_isTorsorData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.exists_isTorsorData

#check TopComb.Surface.mem_manifoldBoundary_iff_norm_eq_one
/-- info: 'TopComb.Surface.mem_manifoldBoundary_iff_norm_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.mem_manifoldBoundary_iff_norm_eq_one

#check TopComb.exists_prime_not_trivialTorsorsOn
/-- info: 'TopComb.exists_prime_not_trivialTorsorsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_prime_not_trivialTorsorsOn

#check TopComb.exists_homeomorph_disk_of_trivialTorsorsOn
/-- info: 'TopComb.exists_homeomorph_disk_of_trivialTorsorsOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_disk_of_trivialTorsorsOn

#check TopComb.isOpenEmbedding_subgroupCosetMap
/-- info: 'TopComb.isOpenEmbedding_subgroupCosetMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_subgroupCosetMap

#check TopComb.exists_ne_add_of_lt_of_lt
/-- info: 'TopComb.exists_ne_add_of_lt_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ne_add_of_lt_of_lt

#check TopComb.Cech.TrivialTorsorsOn.exists_sub_eq
/-- info: 'TopComb.Cech.TrivialTorsorsOn.exists_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialTorsorsOn.exists_sub_eq

#check TopComb.IsSidePath.sup_lt
/-- info: 'TopComb.IsSidePath.sup_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSidePath.sup_lt

#check TopComb.IsSidePath.apply_eq
/-- info: 'TopComb.IsSidePath.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSidePath.apply_eq

#check TopComb.false_of_isSidePath
/-- info: 'TopComb.false_of_isSidePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.false_of_isSidePath

#check TopComb.coveringDim_orbit_connectedComponentOfOne
/-- info: 'TopComb.coveringDim_orbit_connectedComponentOfOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbit_connectedComponentOfOne

#check TopComb.trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk
/-- info: 'TopComb.trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.trivialTorsorsOn_orbitSpace_of_isModCohomologyDisk

#check TopComb.eventually_coveringDim_lt_or_stabilizer_le
/-- info: 'TopComb.eventually_coveringDim_lt_or_stabilizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_coveringDim_lt_or_stabilizer_le

#check TopComb.eventually_coveringDim_lt_or_forall_connectedComponent
/-- info: 'TopComb.eventually_coveringDim_lt_or_forall_connectedComponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eventually_coveringDim_lt_or_forall_connectedComponent

#check TopComb.exists_continuousOn_quotient_stabilizer
/-- info: 'TopComb.exists_continuousOn_quotient_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousOn_quotient_stabilizer

#check TopComb.exists_lift_path_stabilizer_eq
/-- info: 'TopComb.exists_lift_path_stabilizer_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_path_stabilizer_eq

#check TopComb.exists_isSidePath
/-- info: 'TopComb.exists_isSidePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSidePath

#check TopComb.hasNoSeparation_orbitStructure
/-- info: 'TopComb.hasNoSeparation_orbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasNoSeparation_orbitStructure

#check TopComb.IsSurfaceLabelling.isOpen
/-- info: 'TopComb.IsSurfaceLabelling.isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSurfaceLabelling.isOpen

#check TopComb.hasSidePath_of_path
/-- info: 'TopComb.hasSidePath_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSidePath_of_path

#check TopComb.hasSidePath_of_isOpen
/-- info: 'TopComb.hasSidePath_of_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasSidePath_of_isOpen

#check TopComb.contractsWithLabels_of_isEmbedding
/-- info: 'TopComb.contractsWithLabels_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contractsWithLabels_of_isEmbedding

#check TopComb.HasNoSeparation.subsingleton_of_homeomorph_complex
/-- info: 'TopComb.HasNoSeparation.subsingleton_of_homeomorph_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNoSeparation.subsingleton_of_homeomorph_complex

#check TopComb.IsManifoldWithBoundaryOfDim.exists_isConnected_inter_compl
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_isConnected_inter_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_isConnected_inter_compl

#check TopComb.Cech.TrivialDoubleCoversOn.compl_of_subset_manifoldBoundary
/-- info: 'TopComb.Cech.TrivialDoubleCoversOn.compl_of_subset_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.TrivialDoubleCoversOn.compl_of_subset_manifoldBoundary

#check TopComb.exists_isConical_of_homeomorph_halfPlane
/-- info: 'TopComb.exists_isConical_of_homeomorph_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isConical_of_homeomorph_halfPlane

#check TopComb.HasNoSeparation.exists_isConical_of_homeomorph_complex
/-- info: 'TopComb.HasNoSeparation.exists_isConical_of_homeomorph_complex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNoSeparation.exists_isConical_of_homeomorph_complex

#check TopComb.IsManifoldWithBoundaryOfDim.exists_isPreconnected_inter_manifoldBoundary
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_isPreconnected_inter_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_isPreconnected_inter_manifoldBoundary

#check TopComb.IsManifoldWithBoundaryOfDim.exists_mem_nhds_inter_subset_connectedComponentIn
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.exists_mem_nhds_inter_subset_connectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.exists_mem_nhds_inter_subset_connectedComponentIn

#check TopComb.HasNoSeparation.false_of_halfPlane
/-- info: 'TopComb.HasNoSeparation.false_of_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNoSeparation.false_of_halfPlane

#check TopComb.HasNoSeparation.exists_isConical
/-- info: 'TopComb.HasNoSeparation.exists_isConical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasNoSeparation.exists_isConical

#check TopComb.isPrincipalOrbit_of_sphereProj
/-- info: 'TopComb.isPrincipalOrbit_of_sphereProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_of_sphereProj

#check TopComb.isPrincipalOrbit_of_fixed_line
/-- info: 'TopComb.isPrincipalOrbit_of_fixed_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_of_fixed_line

#check TopComb.isSurfaceLabelling_orbitStructure
/-- info: 'TopComb.isSurfaceLabelling_orbitStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSurfaceLabelling_orbitStructure

#check TopComb.Cech.IsLocallyEuclidean.nontrivial_cohomology_zmod_two
/-- info: 'TopComb.Cech.IsLocallyEuclidean.nontrivial_cohomology_zmod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsLocallyEuclidean.nontrivial_cohomology_zmod_two

#check TopComb.Cech.IsModCohomologyDisk.subsingleton_cohomology
/-- info: 'TopComb.Cech.IsModCohomologyDisk.subsingleton_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsModCohomologyDisk.subsingleton_cohomology

#check TopComb.eq_top_of_retract_of_isModCohomologyDisk
/-- info: 'TopComb.eq_top_of_retract_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_top_of_retract_of_isModCohomologyDisk

#check TopComb.exists_homeomorph_euclideanSpace_of_isModCohomologyDisk
/-- info: 'TopComb.exists_homeomorph_euclideanSpace_of_isModCohomologyDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_euclideanSpace_of_isModCohomologyDisk

#check TopComb.Cech.loopHomology_eq_of_freeHomotopy
/-- info: 'TopComb.Cech.loopHomology_eq_of_freeHomotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopHomology_eq_of_freeHomotopy

#check TopComb.Cech.loopHomology_trans
/-- info: 'TopComb.Cech.loopHomology_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopHomology_trans

#check TopComb.Cech.map_loopHomology
/-- info: 'TopComb.Cech.map_loopHomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.map_loopHomology

#check TopComb.exists_coloursNear_of_strataChart
/-- info: 'TopComb.exists_coloursNear_of_strataChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloursNear_of_strataChart

#check TopComb.exists_isTorsorData_dual
/-- info: 'TopComb.exists_isTorsorData_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorsorData_dual

#check TopComb.exists_reflection_of_finrank_orthogonalFixed
/-- info: 'TopComb.exists_reflection_of_finrank_orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_reflection_of_finrank_orthogonalFixed

#check TopComb.IsSpecialExceptionalOrbit.exists_two_sides
/-- info: 'TopComb.IsSpecialExceptionalOrbit.exists_two_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialExceptionalOrbit.exists_two_sides

#check TopComb.monodromy_ne_zero_of_two_sides
/-- info: 'TopComb.monodromy_ne_zero_of_two_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monodromy_ne_zero_of_two_sides

#check TopComb.smulPoint_mem_orbit
/-- info: 'TopComb.smulPoint_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smulPoint_mem_orbit

#check TopComb.loopHomology_smulPoint_eq
/-- info: 'TopComb.loopHomology_smulPoint_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopHomology_smulPoint_eq

#check TopComb.loopHomology_smulPoint_eq_zero
/-- info: 'TopComb.loopHomology_smulPoint_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopHomology_smulPoint_eq_zero

#check TopComb.exists_path_stabilizer_eq_of_isPrincipalOrbit
/-- info: 'TopComb.exists_path_stabilizer_eq_of_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_path_stabilizer_eq_of_isPrincipalOrbit

#check TopComb.singularHomologyMap_orbit_eq_zero
/-- info: 'TopComb.singularHomologyMap_orbit_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularHomologyMap_orbit_eq_zero

#check TopComb.not_isSpecialExceptionalOrbit_of_homology
/-- info: 'TopComb.not_isSpecialExceptionalOrbit_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isSpecialExceptionalOrbit_of_homology

#check TopComb.Cech.loopHomology_eq_of_homotopic
/-- info: 'TopComb.Cech.loopHomology_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopHomology_eq_of_homotopic

#check TopComb.Cech.loopHomology_conj
/-- info: 'TopComb.Cech.loopHomology_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.loopHomology_conj

#check TopComb.Cech.pathClass_eq_of_homotopic
/-- info: 'TopComb.Cech.pathClass_eq_of_homotopic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pathClass_eq_of_homotopic

#check TopComb.Cech.pathClass_trans
/-- info: 'TopComb.Cech.pathClass_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pathClass_trans

#check TopComb.Cech.pathClass_cast
/-- info: 'TopComb.Cech.pathClass_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pathClass_cast

#check TopComb.Cech.pathClass_loop
/-- info: 'TopComb.Cech.pathClass_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.pathClass_loop

#check TopComb.Cech.exists_pathClass_eq_sub
/-- info: 'TopComb.Cech.exists_pathClass_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_pathClass_eq_sub

#check TopComb.Cech.eventually_sub_eq_of_pathClass
/-- info: 'TopComb.Cech.eventually_sub_eq_of_pathClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eventually_sub_eq_of_pathClass

#check TopComb.Cech.exists_isTorsorData_of_homology
/-- info: 'TopComb.Cech.exists_isTorsorData_of_homology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isTorsorData_of_homology

#check TopComb.Cech.IsTorsorData.monodromy_map
/-- info: 'TopComb.Cech.IsTorsorData.monodromy_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.monodromy_map

#check TopComb.Cech.IsTorsorData.exists_fg_isTorsorSection
/-- info: 'TopComb.Cech.IsTorsorData.exists_fg_isTorsorSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsTorsorData.exists_fg_isTorsorSection

#check TopComb.Cech.fg_HOneInt
/-- info: 'TopComb.Cech.fg_HOneInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.fg_HOneInt

#check TopComb.Cech.exists_descent
/-- info: 'TopComb.Cech.exists_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_descent

#check TopComb.natCard_quotient_two
/-- info: 'TopComb.natCard_quotient_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_quotient_two

#check TopComb.eq_zero_of_smul_eq_zero_of_isZero
/-- info: 'TopComb.eq_zero_of_smul_eq_zero_of_isZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_smul_eq_zero_of_isZero

#check TopComb.finrank_HOneInt_eq
/-- info: 'TopComb.finrank_HOneInt_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_HOneInt_eq

#check TopComb.Surface.free_HOneInt_of_manifoldBoundary_nonempty
/-- info: 'TopComb.Surface.free_HOneInt_of_manifoldBoundary_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Surface.free_HOneInt_of_manifoldBoundary_nonempty

#check TopComb.loopHomology_orbitLoop_eq
/-- info: 'TopComb.loopHomology_orbitLoop_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopHomology_orbitLoop_eq

#check TopComb.exists_loopHomology_orbitLoop_add
/-- info: 'TopComb.exists_loopHomology_orbitLoop_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_loopHomology_orbitLoop_add

#check TopComb.loopHomology_orbitLoop_eq_zero
/-- info: 'TopComb.loopHomology_orbitLoop_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopHomology_orbitLoop_eq_zero

#check TopComb.IsRotationChart.exists_loop_class
/-- info: 'TopComb.IsRotationChart.exists_loop_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.exists_loop_class

#check TopComb.relIndex_eq_of_map_conj
/-- info: 'TopComb.relIndex_eq_of_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.relIndex_eq_of_map_conj

#check TopComb.IsRotationChart.relIndex_eq
/-- info: 'TopComb.IsRotationChart.relIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.relIndex_eq

#check TopComb.exists_isTorsorSection_of_isConnected_inter
/-- info: 'TopComb.exists_isTorsorSection_of_isConnected_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isTorsorSection_of_isConnected_inter

#check TopComb.exists_section_of_loops
/-- info: 'TopComb.exists_section_of_loops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_loops

#check TopComb.exists_section_of_mem_manifoldBoundary
/-- info: 'TopComb.exists_section_of_mem_manifoldBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_section_of_mem_manifoldBoundary

#check TopComb.nonempty_torsion_equiv
/-- info: 'TopComb.nonempty_torsion_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_torsion_equiv

#check TopComb.IsRotationChart.isPrincipalOrbit_of_ne_zero
/-- info: 'TopComb.IsRotationChart.isPrincipalOrbit_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsRotationChart.isPrincipalOrbit_of_ne_zero

#check TopComb.isExceptionalOrbit_congr
/-- info: 'TopComb.isExceptionalOrbit_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isExceptionalOrbit_congr

#check TopComb.finite_image_isExceptionalOrbit
/-- info: 'TopComb.finite_image_isExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_image_isExceptionalOrbit

#check TopComb.stratumCodim_ne_one_of_not_isSpecialExceptionalOrbit
/-- info: 'TopComb.stratumCodim_ne_one_of_not_isSpecialExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stratumCodim_ne_one_of_not_isSpecialExceptionalOrbit

#check TopComb.loopHomology_orbitLoop_eq_zero_of_isPrincipalOrbit
/-- info: 'TopComb.loopHomology_orbitLoop_eq_zero_of_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.loopHomology_orbitLoop_eq_zero_of_isPrincipalOrbit

#check TopComb.mem_of_map_orbitMap_eq_zero
/-- info: 'TopComb.mem_of_map_orbitMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_map_orbitMap_eq_zero

#check TopComb.exists_torsion_equiv_of_isSingularOrbit
/-- info: 'TopComb.exists_torsion_equiv_of_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_torsion_equiv_of_isSingularOrbit
