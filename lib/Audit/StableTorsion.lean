module

import TopComb.StableTorsion.StableRange

/-!
# Audit of the torsion theorems in the stable range

The axioms of the public results of `TopComb.StableTorsion`: homotopy groups in the stable range of
a space with vanishing rational homology in one degree, homotopy groups of spheres in the stable
range, and the kernel on homotopy groups of an attachment of cells.
Run with `lake env lean -DwarningAsError=true Audit/StableTorsion.lean`.
-/

#check TopComb.StableTorsion.HasTorsionKernel
/-- info: 'TopComb.StableTorsion.HasTorsionKernel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.HasTorsionKernel

#check TopComb.StableTorsion.HasTorsionKernel.of_injective
/-- info: 'TopComb.StableTorsion.HasTorsionKernel.of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.HasTorsionKernel.of_injective

#check TopComb.StableTorsion.HasTorsionKernel.isOfFinOrder
/-- info: 'TopComb.StableTorsion.HasTorsionKernel.isOfFinOrder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.HasTorsionKernel.isOfFinOrder

#check TopComb.StableTorsion.HasTorsionKernel.comp
/-- info: 'TopComb.StableTorsion.HasTorsionKernel.comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.HasTorsionKernel.comp

#check TopComb.StableTorsion.hasTorsionKernel_of_basepoint
/-- info: 'TopComb.StableTorsion.hasTorsionKernel_of_basepoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.hasTorsionKernel_of_basepoint

#check TopComb.StableTorsion.exists_map_inclusion_eq
/-- info: 'TopComb.StableTorsion.exists_map_inclusion_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.exists_map_inclusion_eq

#check TopComb.StableTorsion.hasTorsionKernel_of_cover
/-- info: 'TopComb.StableTorsion.hasTorsionKernel_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.hasTorsionKernel_of_cover

#check TopComb.StableTorsion.subsingleton_homotopyGroup_of_cover
/-- info: 'TopComb.StableTorsion.subsingleton_homotopyGroup_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.subsingleton_homotopyGroup_of_cover

#check TopComb.StableTorsion.ConnectedBelow
/-- info: 'TopComb.StableTorsion.ConnectedBelow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow

#check TopComb.StableTorsion.ConnectedBelow.pathConnectedSpace
/-- info: 'TopComb.StableTorsion.ConnectedBelow.pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.pathConnectedSpace

#check TopComb.StableTorsion.ConnectedBelow.of_basepoint
/-- info: 'TopComb.StableTorsion.ConnectedBelow.of_basepoint' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.of_basepoint

#check TopComb.StableTorsion.ConnectedBelow.of_homotopyEquiv
/-- info: 'TopComb.StableTorsion.ConnectedBelow.of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.of_homotopyEquiv

#check TopComb.StableTorsion.ConnectedBelow.of_contractibleSpace
/-- info: 'TopComb.StableTorsion.ConnectedBelow.of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.of_contractibleSpace

#check TopComb.StableTorsion.ConnectedBelow.isNConnected
/-- info: 'TopComb.StableTorsion.ConnectedBelow.isNConnected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.isNConnected

#check TopComb.StableTorsion.ConnectedBelow.mono
/-- info: 'TopComb.StableTorsion.ConnectedBelow.mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.mono

#check TopComb.StableTorsion.preimageValHomeomorph
/-- info: 'TopComb.StableTorsion.preimageValHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.preimageValHomeomorph

#check TopComb.StableTorsion.connectedBelow_and_hasTorsionKernel_of_cover
/-- info: 'TopComb.StableTorsion.connectedBelow_and_hasTorsionKernel_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.connectedBelow_and_hasTorsionKernel_of_cover

#check TopComb.StableTorsion.normShell
/-- info: 'TopComb.StableTorsion.normShell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.normShell

#check TopComb.StableTorsion.norm_pos_of_normShell
/-- info: 'TopComb.StableTorsion.norm_pos_of_normShell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.norm_pos_of_normShell

#check TopComb.StableTorsion.div_norm_smul_mem_sphere
/-- info: 'TopComb.StableTorsion.div_norm_smul_mem_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.div_norm_smul_mem_sphere

#check TopComb.StableTorsion.shellProjection
/-- info: 'TopComb.StableTorsion.shellProjection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.shellProjection

#check TopComb.StableTorsion.shellInclusion
/-- info: 'TopComb.StableTorsion.shellInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.shellInclusion

#check TopComb.StableTorsion.normShellHomotopyEquiv
/-- info: 'TopComb.StableTorsion.normShellHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.normShellHomotopyEquiv

#check TopComb.StableTorsion.halfShellHomotopyEquiv
/-- info: 'TopComb.StableTorsion.halfShellHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.halfShellHomotopyEquiv

#check TopComb.StableTorsion.cellNbhd
/-- info: 'TopComb.StableTorsion.cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhd

#check TopComb.StableTorsion.core_subset_openCell
/-- info: 'TopComb.StableTorsion.core_subset_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.core_subset_openCell

#check TopComb.StableTorsion.mem_cellNbhd
/-- info: 'TopComb.StableTorsion.mem_cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.mem_cellNbhd

#check TopComb.StableTorsion.cellNbhd_mono
/-- info: 'TopComb.StableTorsion.cellNbhd_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhd_mono

#check TopComb.StableTorsion.eq_of_mem_openCell
/-- info: 'TopComb.StableTorsion.eq_of_mem_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.eq_of_mem_openCell

#check TopComb.StableTorsion.cellNbhd_union_openCell
/-- info: 'TopComb.StableTorsion.cellNbhd_union_openCell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhd_union_openCell

#check TopComb.StableTorsion.map_mem_cellNbhd
/-- info: 'TopComb.StableTorsion.map_mem_cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.map_mem_cellNbhd

#check TopComb.StableTorsion.isOpen_openCell_top
/-- info: 'TopComb.StableTorsion.isOpen_openCell_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.isOpen_openCell_top

#check TopComb.StableTorsion.isOpen_cellNbhd
/-- info: 'TopComb.StableTorsion.isOpen_cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.isOpen_cellNbhd

#check TopComb.StableTorsion.exists_mem_cellNbhd
/-- info: 'TopComb.StableTorsion.exists_mem_cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.exists_mem_cellNbhd

#check TopComb.StableTorsion.cellNbhdInterHomotopyEquiv
/-- info: 'TopComb.StableTorsion.cellNbhdInterHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhdInterHomotopyEquiv

#check TopComb.StableTorsion.skeletonLT_subset_cellNbhd
/-- info: 'TopComb.StableTorsion.skeletonLT_subset_cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.skeletonLT_subset_cellNbhd

#check TopComb.StableTorsion.skeletonNeighborhoodHomotopy_mem_cellNbhd
/-- info: 'TopComb.StableTorsion.skeletonNeighborhoodHomotopy_mem_cellNbhd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.skeletonNeighborhoodHomotopy_mem_cellNbhd

#check TopComb.StableTorsion.cellNbhd_empty_subset
/-- info: 'TopComb.StableTorsion.cellNbhd_empty_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhd_empty_subset

#check TopComb.StableTorsion.mem_skeletonLT_top
/-- info: 'TopComb.StableTorsion.mem_skeletonLT_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.mem_skeletonLT_top

#check TopComb.StableTorsion.cellNbhdRetraction
/-- info: 'TopComb.StableTorsion.cellNbhdRetraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhdRetraction

#check TopComb.StableTorsion.cellNbhdHomotopy
/-- info: 'TopComb.StableTorsion.cellNbhdHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhdHomotopy

#check TopComb.StableTorsion.cellNbhdEmptyHomotopyEquiv
/-- info: 'TopComb.StableTorsion.cellNbhdEmptyHomotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhdEmptyHomotopyEquiv

#check TopComb.StableTorsion.exists_map_inclusion_eq_one
/-- info: 'TopComb.StableTorsion.exists_map_inclusion_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.exists_map_inclusion_eq_one

#check TopComb.StableTorsion.connectedBelow_sphere
/-- info: 'TopComb.StableTorsion.connectedBelow_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.connectedBelow_sphere

#check TopComb.StableTorsion.cellNbhd_insert
/-- info: 'TopComb.StableTorsion.cellNbhd_insert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhd_insert

#check TopComb.StableTorsion.cellNbhd_finset
/-- info: 'TopComb.StableTorsion.cellNbhd_finset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.cellNbhd_finset

#check TopComb.StableTorsion.hasTorsionKernel_of_relCWComplex
/-- info: 'TopComb.StableTorsion.hasTorsionKernel_of_relCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.hasTorsionKernel_of_relCWComplex

#check TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl
/-- info: 'TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl

#check TopComb.StableTorsion.isOfFinOrder_homotopyGroup_sph
/-- info: 'TopComb.StableTorsion.isOfFinOrder_homotopyGroup_sph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.isOfFinOrder_homotopyGroup_sph

#check TopComb.StableTorsion.isAddTorsion_homotopyGroup_sph
/-- info: 'TopComb.StableTorsion.isAddTorsion_homotopyGroup_sph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.isAddTorsion_homotopyGroup_sph

#check TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl_of_lt
/-- info: 'TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.hasTorsionKernel_cellAttachmentIncl_of_lt

#check TopComb.StableTorsion.isAddTorsion_singularHomology_int_iff
/-- info: 'TopComb.StableTorsion.isAddTorsion_singularHomology_int_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.isAddTorsion_singularHomology_int_iff

#check TopComb.StableTorsion.injective_of_linearIndependent_basis
/-- info: 'TopComb.StableTorsion.injective_of_linearIndependent_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.injective_of_linearIndependent_basis

#check TopComb.StableTorsion.epi_homologyMap_skeletonPair_of_linearIndependent
/-- info: 'TopComb.StableTorsion.epi_homologyMap_skeletonPair_of_linearIndependent'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.epi_homologyMap_skeletonPair_of_linearIndependent

#check TopComb.StableTorsion.linearIndependent_singularHomologyMap_diskBoundaryMap
/-- info: 'TopComb.StableTorsion.linearIndependent_singularHomologyMap_diskBoundaryMap'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.linearIndependent_singularHomologyMap_diskBoundaryMap

#check TopComb.StableTorsion.surjective_singularHomologyMap_cellAttachmentIncl
/-- info: 'TopComb.StableTorsion.surjective_singularHomologyMap_cellAttachmentIncl'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.surjective_singularHomologyMap_cellAttachmentIncl

#check TopComb.StableTorsion.exists_isAddTorsion_homotopyGroup_cellAttachment
/-- info: 'TopComb.StableTorsion.exists_isAddTorsion_homotopyGroup_cellAttachment'
depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.exists_isAddTorsion_homotopyGroup_cellAttachment

#check TopComb.StableTorsion.ConnectedBelow.cellAttachment
/-- info: 'TopComb.StableTorsion.ConnectedBelow.cellAttachment' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.ConnectedBelow.cellAttachment

#check TopComb.StableTorsion.isAddTorsion_homotopyGroup
/-- info: 'TopComb.StableTorsion.isAddTorsion_homotopyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.isAddTorsion_homotopyGroup

#check TopComb.StableTorsion.exists_pow_eq_one_homotopyGroup
/-- info: 'TopComb.StableTorsion.exists_pow_eq_one_homotopyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableTorsion.exists_pow_eq_one_homotopyGroup
