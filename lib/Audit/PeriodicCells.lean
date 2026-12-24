module

import TopComb.ClassifyingSpaces.PeriodicCells.LabelledCells
import TopComb.ClassifyingSpaces.PeriodicCells.PeriodicGenerators
import TopComb.ClassifyingSpaces.PeriodicCells.ContractibleChains
import TopComb.ClassifyingSpaces.PeriodicCells.CyclicChains
import TopComb.ClassifyingSpaces.PeriodicCells.InfiniteSphereCells
import TopComb.ClassifyingSpaces.PeriodicCells.InfiniteSphereChains

/-!
# Audit: periodic cells of the infinite sphere

Labelled cells, the recognition of the periodic complex of a finite cyclic group, the exactness of the
cellular chains of contractible complexes, and the cellular chain complex of the infinite sphere.
Every guarded axiom list is contained in `[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `LabelledCells` -/

/--
info: 'TopComb.CellSectors' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors

/--
info: 'TopComb.CellSectors.label' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.label

/--
info: 'TopComb.CellSectors.mem_sector_label' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.mem_sector_label

/--
info: 'TopComb.CellSectors.label_eq' depends on axioms:
[propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.label_eq

/--
info: 'TopComb.CellSectors.isLocallyConstant_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.isLocallyConstant_label

/--
info: 'TopComb.CellSectors.smul_mem_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.smul_mem_diff

/--
info: 'TopComb.CellSectors.isPreconnected_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.isPreconnected_label

/--
info: 'TopComb.CellSectors.ordMap_mem_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.ordMap_mem_diff

/--
info: 'TopComb.CellSectors.center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.center

/--
info: 'TopComb.CellSectors.label_ordMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.label_ordMap

/--
info: 'TopComb.CellSectors.exists_ordMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.exists_ordMap_eq

/--
info: 'TopComb.CellSectors.cellOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.cellOf

/--
info: 'TopComb.CellSectors.cellOf_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.cellOf_eq

/--
info: 'TopComb.CellSectors.isLocallyConstant_cellOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.isLocallyConstant_cellOf

/--
info: 'TopComb.CellSectors.exists_label' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.exists_label

/--
info: 'TopComb.CellSectors.nonempty_unique_and_isotropy_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.nonempty_unique_and_isotropy_eq_bot

/-! ### `PeriodicGenerators` -/

/--
info: 'TopComb.groupRingAugmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingAugmentation

/--
info: 'TopComb.groupRingAugmentation_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingAugmentation_single

/--
info: 'TopComb.leftRegular_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leftRegular_single

/--
info: 'TopComb.leftRegular_hom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.leftRegular_hom_ext

/--
info: 'TopComb.cyclicDifference_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicDifference_comm

/--
info: 'TopComb.cyclicNorm_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicNorm_comm

/--
info: 'TopComb.cyclicNorm_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cyclicNorm_eq_smul

/--
info: 'TopComb.coeff_cyclicNorm_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coeff_cyclicNorm_one

/--
info: 'TopComb.exists_eq_smul_cyclicDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_smul_cyclicDifference

/--
info: 'TopComb.exists_eq_smul_cyclicNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_smul_cyclicNorm

/--
info: 'TopComb.ker_units_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_units_smul

/--
info: 'TopComb.groupRingBasisEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingBasisEquiv

/--
info: 'TopComb.groupRingBasisEquiv_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingBasisEquiv_single

/--
info: 'TopComb.groupRingBasisEquiv_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingBasisEquiv_comm

/--
info: 'TopComb.groupRingBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingBoundary

/--
info: 'TopComb.groupRingBoundary_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.groupRingBoundary_comm

/--
info: 'TopComb.range_groupRingBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_groupRingBoundary

/--
info: 'TopComb.range_groupRingBoundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_groupRingBoundary_zero

/--
info: 'TopComb.periodicOperator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicOperator

/--
info: 'TopComb.periodicOperator_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicOperator_two_mul

/--
info: 'TopComb.periodicOperator_two_mul_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.periodicOperator_two_mul_add_one

/--
info: 'TopComb.exists_boundary_eq_periodicOperator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_boundary_eq_periodicOperator

/--
info: 'TopComb.exists_periodicGenerators' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_periodicGenerators

/-! ### `ContractibleChains` -/

/--
info: 'TopComb.exists_cellularAugmentation_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cellularAugmentation_exact

/--
info: 'TopComb.RelGCWComplex.exists_augmentation_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_augmentation_exact

/-! ### `CyclicChains` -/

/--
info: 'TopComb.RelGCWComplex.cellularBasis_repr_d_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularBasis_repr_d_eq_zero

/--
info: 'TopComb.RelGCWComplex.exists_iso_periodicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_iso_periodicComplex

/-! ### `InfiniteSphereCells` -/

/--
info: 'TopComb.rootOfUnityHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootOfUnityHom

/--
info: 'TopComb.coe_rootOfUnityHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_rootOfUnityHom

/--
info: 'TopComb.rootAngle_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootAngle_pow

/--
info: 'TopComb.surjective_rootOfUnityHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.surjective_rootOfUnityHom

/--
info: 'TopComb.natCard_circleRoots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCard_circleRoots

/--
info: 'TopComb.rootGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rootGenerator

/--
info: 'TopComb.coe_rootGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_rootGenerator

/--
info: 'TopComb.mem_zpowers_rootGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_zpowers_rootGenerator

/--
info: 'TopComb.InfiniteScalarSphere.continuous_coord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_coord

/--
info: 'TopComb.InfiniteScalarSphere.coord_roots_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_roots_smul

/--
info: 'TopComb.InfiniteScalarSphere.lensIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.lensIncl

/--
info: 'TopComb.InfiniteScalarSphere.coord_lensIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_lensIncl

/--
info: 'TopComb.InfiniteScalarSphere.coord_lensIncl_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_lensIncl_of_le

/--
info: 'TopComb.InfiniteScalarSphere.continuous_lensIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.continuous_lensIncl

/--
info: 'TopComb.InfiniteScalarSphere.lensIncl_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.lensIncl_injective

/--
info: 'TopComb.InfiniteScalarSphere.lensIncl_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.lensIncl_smul

/--
info: 'TopComb.InfiniteScalarSphere.oddSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.oddSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.evenSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.mem_oddSkeleton_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.mem_oddSkeleton_succ

/--
info: 'TopComb.InfiniteScalarSphere.lensIncl_mem_oddSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.lensIncl_mem_oddSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.lensIncl_mem_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.lensIncl_mem_evenSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.smul_mem_oddSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.smul_mem_oddSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.smul_mem_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.smul_mem_evenSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.oddSkeleton_subset_evenSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.oddSkeleton_subset_evenSkeleton

/--
info: 'TopComb.InfiniteScalarSphere.coord_ne_zero_of_mem_diff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coord_ne_zero_of_mem_diff

/--
info: 'TopComb.InfiniteScalarSphere.evenCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.evenCell

/--
info: 'TopComb.InfiniteScalarSphere.oddCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.oddCell

/--
info: 'TopComb.InfiniteScalarSphere.evenCell_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.evenCell_mem

/--
info: 'TopComb.InfiniteScalarSphere.evenCell_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.evenCell_mem_iff

/--
info: 'TopComb.InfiniteScalarSphere.exists_smul_evenCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_smul_evenCell

/--
info: 'TopComb.InfiniteScalarSphere.exists_smul_oddCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_smul_oddCell

/--
info: 'TopComb.InfiniteScalarSphere.oddCell_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.oddCell_mem

/--
info: 'TopComb.InfiniteScalarSphere.oddCell_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.oddCell_notMem

/--
info: 'TopComb.InfiniteScalarSphere.isGCellAttachment_even' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.isGCellAttachment_even

/--
info: 'TopComb.InfiniteScalarSphere.isGCellAttachment_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.isGCellAttachment_odd

/--
info: 'TopComb.InfiniteScalarSphere.skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.skeletonLT

/--
info: 'TopComb.InfiniteScalarSphere.skeletonLT_two_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.skeletonLT_two_mul

/--
info: 'TopComb.InfiniteScalarSphere.skeletonLT_two_mul_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.skeletonLT_two_mul_add_one

/--
info: 'TopComb.InfiniteScalarSphere.skeletonLT_two_mul_add_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.skeletonLT_two_mul_add_two

/--
info: 'TopComb.InfiniteScalarSphere.range_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.range_incl

/--
info: 'TopComb.InfiniteScalarSphere.gcwComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.gcwComplex

/-! ### `InfiniteSphereChains` -/

/--
info: 'TopComb.CellSectors.ofCell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellSectors.ofCell

/--
info: 'TopComb.arcSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcSector

/--
info: 'TopComb.isClosed_arcSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_arcSector

/--
info: 'TopComb.mul_mem_arcSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mul_mem_arcSector

/--
info: 'TopComb.circle_eq_of_eq_norm_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.circle_eq_of_eq_norm_mul

/--
info: 'TopComb.ofReal_mul_mem_arcSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofReal_mul_mem_arcSector

/--
info: 'TopComb.InfiniteScalarSphere.coordSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.coordSector

/--
info: 'TopComb.InfiniteScalarSphere.isClosed_coordSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.isClosed_coordSector

/--
info: 'TopComb.InfiniteScalarSphere.smul_mem_coordSector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.smul_mem_coordSector

/--
info: 'TopComb.InfiniteScalarSphere.roots_eq_of_mul_rootAngle_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.roots_eq_of_mul_rootAngle_eq

/--
info: 'TopComb.InfiniteScalarSphere.evenSectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.evenSectors

/--
info: 'TopComb.InfiniteScalarSphere.mem_Ioo_of_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.mem_Ioo_of_notMem

/--
info: 'TopComb.InfiniteScalarSphere.oddSectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.oddSectors

/--
info: 'TopComb.InfiniteScalarSphere.eq_one_or_eq_rootGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.eq_one_or_eq_rootGenerator

/--
info: 'TopComb.InfiniteScalarSphere.exists_cellSectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_cellSectors

/--
info: 'TopComb.InfiniteScalarSphere.nonempty_unique_cell_and_isotropy_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.nonempty_unique_cell_and_isotropy_eq_bot

/--
info: 'TopComb.InfiniteScalarSphere.exists_iso_periodicComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.InfiniteScalarSphere.exists_iso_periodicComplex
