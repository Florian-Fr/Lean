import TopComb.EquivariantHopf.SimpleDifferences.DifferenceCochain
import TopComb.EquivariantHopf.SimpleDifferences.DifferenceProperties
import TopComb.EquivariantHopf.SimpleDifferences.DifferenceRealization
import TopComb.EquivariantHopf.SimpleDifferences.ObstructionClass
import TopComb.EquivariantHopf.SimpleDifferences.PrismRealization
import TopComb.EquivariantHopf.SimpleDifferences.PrismRelation
import TopComb.EquivariantHopf.SimpleDifferences.PrismSphere
import TopComb.EquivariantHopf.SimpleDifferences.SphereSuspension
import TopComb.EquivariantHopf.SuspendedPairs.EmptyFixedSets
import TopComb.EquivariantHopf.SuspendedPairs.MapCongruences
import TopComb.EquivariantHopf.SuspendedPairs.SuspendedAssumptions
import TopComb.EquivariantHopf.SuspendedPairs.SuspensionComplex
import TopComb.EquivariantHopf.SuspendedPairs.SuspensionHomology
import TopComb.EquivariantHopf.RealSpheres.CharacterCoordinates
import TopComb.EquivariantHopf.RealSpheres.HomotopyTypes
import TopComb.EquivariantHopf.RealSpheres.KernelParts

/-!
Axioms of the library modules on difference cochains for simple targets, suspended pairs
and unit spheres of real representations.
-/

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.isBoundary_prismMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.isBoundary_prismMap

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_bot

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_top

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_side

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_unique

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_precomp

/--
info: 'TopComb.RelGCWComplex.mapsTo_diskRim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.mapsTo_diskRim

/--
info: 'TopComb.RelGCWComplex.liftTruncated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.liftTruncated

/--
info: 'TopComb.RelGCWComplex.liftTruncated_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.liftTruncated_comp

/--
info: 'TopComb.RelGCWComplex.liftTruncated_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.liftTruncated_homology

/--
info: 'TopComb.RelGCWComplex.comp_skelIso_inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.comp_skelIso_inv

/--
info: 'TopComb.RelGCWComplex.prismAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.prismAlong

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_prismValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_prismValue

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_truncation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_truncation

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_prismAlong_lift'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.prismMap_prismAlong_lift

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_disk

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_sphere_of_mem'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_sphere_of_mem

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_sphere

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.coboundary_simpleDifference'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.coboundary_simpleDifference

/--
info: 'TopComb.RelGCWComplex.cellPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellPairMap

/--
info: 'TopComb.RelGCWComplex.cellularBasis_eq_cellPairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cellularBasis_eq_cellPairMap

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_basis

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong_bot

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong_top

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slab_side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slab_side

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong_side' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.slabAlong_side

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_simpleDifference_basis'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.exists_simpleDifference_basis

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_symm

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_trans

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_eq_zero_of_extends'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_eq_zero_of_extends

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_eq_constant'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_eq_constant

/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_constant'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.BelowHomotopy.simpleDifference_constant

/--
info: 'TopComb.RelGCWComplex.simpleDifference_constant_onDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleDifference_constant_onDisk

/--
info: 'TopComb.RelGCWComplex.realize_simpleDifference_constant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.realize_simpleDifference_constant

/--
info: 'TopComb.RelGCWComplex.realize_simpleDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.realize_simpleDifference

/--
info: 'TopComb.RelGCWComplex.exists_primitive_iff_exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_primitive_iff_exists_extension

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass_eq_iff

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass_eq_zero_iff

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass_eq_of_belowHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass_eq_of_belowHomotopy

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass_precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass_precomp

/--
info: 'TopComb.RelGCWComplex.cohomologyCoefficientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cohomologyCoefficientMap

/--
info: 'TopComb.RelGCWComplex.cohomologyCoefficientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.cohomologyCoefficientMap_mk

/--
info: 'TopComb.RelGCWComplex.mapRight_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.mapRight_translation

/--
info: 'TopComb.RelGCWComplex.valueMap_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.valueMap_translation

/--
info: 'TopComb.RelGCWComplex.homotopyRepMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.homotopyRepMap

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass_postcomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass_postcomp

/--
info: 'TopComb.RelGCWComplex.simpleObstructionOnImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionOnImage

/--
info: 'TopComb.RelGCWComplex.simpleObstructionOnRange' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionOnRange

/--
info: 'TopComb.RelGCWComplex.simpleObstructionOnRange_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionOnRange_restriction

/--
info: 'TopComb.RelGCWComplex.simpleObstructionClass_eq_zero_iff_exists_extension'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionClass_eq_zero_iff_exists_extension

/--
info: 'TopComb.RelGCWComplex.simpleObstructionOnRange_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionOnRange_exact

/--
info: 'TopComb.SimpleTarget.diskRim_hep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskRim_hep

/--
info: 'TopComb.SimpleTarget.diskBox' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskBox

/--
info: 'TopComb.SimpleTarget.isClosed_diskRim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.isClosed_diskRim

/--
info: 'TopComb.SimpleTarget.exists_disk_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_disk_realization

/--
info: 'TopComb.SimpleTarget.slab' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.slab

/--
info: 'TopComb.SimpleTarget.edgeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.edgeMap

/--
info: 'TopComb.SimpleTarget.edgeValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.edgeValue

/--
info: 'TopComb.SimpleTarget.edgeValue_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.edgeValue_const

/--
info: 'TopComb.SimpleTarget.edgeValue_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.edgeValue_square

/--
info: 'TopComb.SimpleTarget.slabValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.slabValue

/--
info: 'TopComb.SimpleTarget.edgeValue_eq_slabValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.edgeValue_eq_slabValue

/--
info: 'TopComb.SimpleTarget.slabValue_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.slabValue_symm

/--
info: 'TopComb.SimpleTarget.slabValue_reparametrize' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.slabValue_reparametrize

/--
info: 'TopComb.SimpleTarget.stretchFirst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchFirst

/--
info: 'TopComb.SimpleTarget.stretchSecond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchSecond

/--
info: 'TopComb.SimpleTarget.stretchFirst_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchFirst_zero

/--
info: 'TopComb.SimpleTarget.stretchFirst_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchFirst_one

/--
info: 'TopComb.SimpleTarget.stretchSecond_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchSecond_one

/--
info: 'TopComb.SimpleTarget.stretchFirst_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchFirst_apply

/--
info: 'TopComb.SimpleTarget.stretchSecond_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.stretchSecond_apply

/--
info: 'TopComb.SimpleTarget.slabValue_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.slabValue_trans

/--
info: 'TopComb.SimpleTarget.slabDisk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.slabDisk

/--
info: 'TopComb.SimpleTarget.exists_prismValue_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_prismValue_eq_smul

/--
info: 'TopComb.SimpleTarget.prismValue_of_extends' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismValue_of_extends

/--
info: 'TopComb.SimpleTarget.subsetIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.subsetIso

/--
info: 'TopComb.SimpleTarget.diskRim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskRim

/--
info: 'TopComb.SimpleTarget.diskPrismHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskPrismHomeomorph

/--
info: 'TopComb.SimpleTarget.diskPrismHomeomorph_mem_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskPrismHomeomorph_mem_base

/--
info: 'TopComb.SimpleTarget.diskClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskClass

/--
info: 'TopComb.SimpleTarget.prismClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismClass

/--
info: 'TopComb.SimpleTarget.isometryDiskIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.isometryDiskIso

/--
info: 'TopComb.SimpleTarget.exists_isometry_neg_diskClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_isometry_neg_diskClass

/--
info: 'TopComb.SimpleTarget.exists_prismIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_prismIso

/--
info: 'TopComb.SimpleTarget.prismIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismIso

/--
info: 'TopComb.SimpleTarget.prismIso_diskClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismIso_diskClass

/--
info: 'TopComb.SimpleTarget.prismSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismSphere

/--
info: 'TopComb.SimpleTarget.prismSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismSphereMap

/--
info: 'TopComb.SimpleTarget.prismSphere_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.prismSphere_apply

/--
info: 'TopComb.SimpleTarget.pairValue_suspension_disk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.pairValue_suspension_disk

/--
info: 'TopComb.SimpleTarget.sphereToBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.sphereToBoundary

/--
info: 'TopComb.SimpleTarget.pole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.pole

/--
info: 'TopComb.SimpleTarget.fundamentalLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.fundamentalLoop

/--
info: 'TopComb.SimpleTarget.fundamentalClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.fundamentalClass

/--
info: 'TopComb.SimpleTarget.sphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.sphereClass

/--
info: 'TopComb.SimpleTarget.toSphere_fundamentalLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.toSphere_fundamentalLoop

/--
info: 'TopComb.SimpleTarget.diskBoundaryMap_fundamentalLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.diskBoundaryMap_fundamentalLoop

/--
info: 'TopComb.SimpleTarget.polePair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.polePair

/--
info: 'TopComb.SimpleTarget.polePath' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.polePath

/--
info: 'TopComb.SimpleTarget.endsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.endsClass

/--
info: 'TopComb.SimpleTarget.map_endsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.map_endsClass

/--
info: 'TopComb.SimpleTarget.exists_hurewicz_sphereClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_hurewicz_sphereClass

/--
info: 'TopComb.SimpleTarget.sphereValue_endsClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.sphereValue_endsClass

/--
info: 'TopComb.SimpleTarget.injective_polePair_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.injective_polePair_δ

/--
info: 'TopComb.SimpleTarget.exists_disk_suspension_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_disk_suspension_sphere

/--
info: 'TopComb.SimpleTarget.pairValue_suspension_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.pairValue_suspension_sphere

/--
info: 'TopComb.GSuspension.exists_onePoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.exists_onePoint

/--
info: 'TopComb.exists_onePoint_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_onePoint_iteratedSuspension

/--
info: 'TopComb.iteratedSuspensionMap_comp_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSuspensionMap_comp_apply

/--
info: 'TopComb.injective_iteratedSuspensionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_iteratedSuspensionMap

/--
info: 'TopComb.exists_of_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_of_mem_fixedPoints

/--
info: 'TopComb.nonempty_onePoint_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_onePoint_homeomorph

/--
info: 'TopComb.nonempty_homeomorph_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_iteratedSuspension

/--
info: 'TopComb.nonempty_orientation_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_orientation_of_isEmpty

/--
info: 'TopComb.nonempty_homotopyEquiv_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_of_isEmpty

/--
info: 'TopComb.CohomologyOrientation.cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomologyOrientation.cast

/--
info: 'TopComb.mapDegree_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_cast

/--
info: 'TopComb.exists_rational_congruence_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rational_congruence_union

/--
info: 'TopComb.mapConjSubgroup_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapConjSubgroup_top

/--
info: 'TopComb.suspendedDimension_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedDimension_conj

/--
info: 'TopComb.HopfOrientation.degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrientation.degrees

/--
info: 'TopComb.HopfAssumptions.newGroups' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.newGroups

/--
info: 'TopComb.HopfAssumptions.hopfSupport_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.hopfSupport_iteratedSuspension

/--
info: 'TopComb.HopfAssumptions.suspendedOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.suspendedOrientation

/--
info: 'TopComb.HopfAssumptions.degree_suspendedOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.degree_suspendedOrientation

/--
info: 'TopComb.HopfAssumptions.representatives_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.representatives_iteratedSuspension

/--
info: 'TopComb.HopfAssumptions.exists_suspensionHopf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_suspensionHopf

/--
info: 'TopComb.HopfAssumptions.fixed_iteratedSuspensionMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.fixed_iteratedSuspensionMap_eq

/--
info: 'TopComb.HopfAssumptions.disjoint_newGroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.disjoint_newGroups

/--
info: 'TopComb.HopfAssumptions.exists_rational_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_rational_congruence

/--
info: 'TopComb.HopfAssumptions.exists_index_degree_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_index_degree_sub

/--
info: 'TopComb.WellPointedGSpace.fixedSuspensionIso_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellPointedGSpace.fixedSuspensionIso_translation

/--
info: 'TopComb.iteratedSuspensionIso_translation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSuspensionIso_translation

/--
info: 'TopComb.translation_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.translation_top

/--
info: 'TopComb.suspendedDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedDimension

/--
info: 'TopComb.suspendedDimension_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedDimension_of_isEmpty

/--
info: 'TopComb.suspendedDimension_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedDimension_of_nonempty

/--
info: 'TopComb.nonempty_fixedPoints_of_mem_isotropyTypes' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_fixedPoints_of_mem_isotropyTypes

/--
info: 'TopComb.mem_isotropyTypes_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_isotropyTypes_iteratedSuspension

/--
info: 'TopComb.HopfAssumptions.isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isConnBelow

/--
info: 'TopComb.mem_hopfSupport_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_hopfSupport_iteratedSuspension

/--
info: 'TopComb.suspendedComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedComplex

/--
info: 'TopComb.suspendedComplex_skeletonLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendedComplex_skeletonLT

/--
info: 'TopComb.HopfAssumptions.iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.iteratedSuspension

/--
info: 'TopComb.SuspensionPole.complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionPole.complex

/--
info: 'TopComb.GUSuspension.continuous_suspensionEndsMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.continuous_suspensionEndsMap

/--
info: 'TopComb.GUSuspension.cylBase_eq_suspensionEnds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.cylBase_eq_suspensionEnds

/--
info: 'TopComb.GUSuspension.cylinderComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.cylinderComplex

/--
info: 'TopComb.GUSuspension.complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.complex

/--
info: 'TopComb.GUSuspension.pole_mem_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.pole_mem_complex

/--
info: 'TopComb.GUSuspension.mk_mem_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.mk_mem_complex

/--
info: 'TopComb.GUSuspension.stabilizer_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.stabilizer_mk

/--
info: 'TopComb.GUSuspension.stabilizer_pole' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.stabilizer_pole

/--
info: 'TopComb.GUSuspension.stabilizer_subset_complex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.stabilizer_subset_complex

/--
info: 'TopComb.GUSuspension.isotropyTypes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.isotropyTypes_eq

/--
info: 'TopComb.GSuspension.stabilizer_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.stabilizer_pt

/--
info: 'TopComb.GSuspension.stabilizer_q' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.stabilizer_q

/--
info: 'TopComb.GSuspension.pt_mem_relComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.pt_mem_relComplex

/--
info: 'TopComb.GSuspension.q_mem_relComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.q_mem_relComplex

/--
info: 'TopComb.GSuspension.stabilizer_subset_relComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.stabilizer_subset_relComplex

/--
info: 'TopComb.GSuspension.isotropyTypes_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.isotropyTypes_eq

/--
info: 'TopComb.iteratedSuspensionComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSuspensionComplex

/--
info: 'TopComb.stabilizer_subset_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_subset_iteratedSuspension

/--
info: 'TopComb.isotropyTypes_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isotropyTypes_iteratedSuspension

/--
info: 'TopComb.t2Space_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.t2Space_iteratedSuspension

/--
info: 'TopComb.integralHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.integralHomology

/--
info: 'TopComb.nonempty_homology_of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homology_of_homotopy

/--
info: 'TopComb.GUSuspension.nonempty_homologyIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.nonempty_homologyIso

/--
info: 'TopComb.GUSuspension.isConnBelow_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.isConnBelow_fixedPoints

/--
info: 'TopComb.WellPointedGSpace.nonempty_homologyIso_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellPointedGSpace.nonempty_homologyIso_suspension

/--
info: 'TopComb.WellPointedGSpace.isConnBelow_suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellPointedGSpace.isConnBelow_suspension

/--
info: 'TopComb.isConnBelow_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iteratedSuspension

/--
info: 'TopComb.isConnBelow_iteratedSuspension_of_any' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iteratedSuspension_of_any

/--
info: 'TopComb.nonempty_homologyIso_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homologyIso_iteratedSuspension

/--
info: 'TopComb.nonempty_homotopyEquiv_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homotopyEquiv_iteratedSuspension

/--
info: 'TopComb.RealRep.subRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.subRep

/--
info: 'TopComb.RealRep.coe_subRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.coe_subRep

/--
info: 'TopComb.RealRep.IsIrreducibleSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsIrreducibleSubspace

/--
info: 'TopComb.RealRep.IsIrreducibleSubspace.subRep_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsIrreducibleSubspace.subRep_top

/--
info: 'TopComb.RealRep.exists_isIrreducibleSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.exists_isIrreducibleSubspace

/--
info: 'TopComb.RealRep.IsIrreducibleSubspace.exists_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsIrreducibleSubspace.exists_eq_smul

/--
info: 'TopComb.RealRep.endo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.endo

/--
info: 'TopComb.RealRep.endo_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.endo_apply

/--
info: 'TopComb.RealRep.inner_map_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.inner_map_left

/--
info: 'TopComb.RealRep.inner_map_inv_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.inner_map_inv_left

/--
info: 'TopComb.RealRep.exists_character_of_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.exists_character_of_mul

/--
info: 'TopComb.RealRep.map_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.map_comm

/--
info: 'TopComb.RealRep.IsIrreducibleSubspace.exists_character' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsIrreducibleSubspace.exists_character

/--
info: 'TopComb.RealRep.exists_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.exists_coordinates

/--
info: 'TopComb.unitaryDiagonalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryDiagonalRep

/--
info: 'TopComb.unitaryDiagonalRep_basisFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitaryDiagonalRep_basisFun

/--
info: 'TopComb.gHomotopyEquivalent_unitaryDiagonalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gHomotopyEquivalent_unitaryDiagonalRep

/--
info: 'TopComb.gHomotopyEquivalent_diagonalRep_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gHomotopyEquivalent_diagonalRep_part

/--
info: 'TopComb.RealRep.squareSubgroups' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.squareSubgroups

/--
info: 'TopComb.RealRep.ker_mem_squareSubgroups' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.ker_mem_squareSubgroups

/--
info: 'TopComb.RealRep.IsCoordinates.map_eq_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.map_eq_of_square

/--
info: 'TopComb.RealRep.IsCoordinates.gHomotopyEquivalent_diagonalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.gHomotopyEquivalent_diagonalRep

/--
info: 'TopComb.RealRep.IsCoordinates.gHomotopyEquivalent_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.gHomotopyEquivalent_part

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_partSphere_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_partSphere_of_square

/--
info: 'TopComb.RealRep.kernelPart_eq_bot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.kernelPart_eq_bot

/--
info: 'TopComb.RealRep.isEmpty_partSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.isEmpty_partSphere

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_partSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_partSphere

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_iff

/--
info: 'TopComb.RealRep.kernelOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.kernelOn

/--
info: 'TopComb.RealRep.kernelSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.kernelSum

/--
info: 'TopComb.RealRep.kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.kernelPart

/--
info: 'TopComb.RealRep.map_mem_kernelSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.map_mem_kernelSum

/--
info: 'TopComb.RealRep.SumSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.SumSphere

/--
info: 'TopComb.RealRep.PartSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.PartSphere

/--
info: 'TopComb.RealRep.IsCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates

/--
info: 'TopComb.RealRep.IsCoordinates.ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.ext

/--
info: 'TopComb.RealRep.IsCoordinates.exists_truncation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.exists_truncation

/--
info: 'TopComb.RealRep.IsCoordinates.kernelOn_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.kernelOn_eq

/--
info: 'TopComb.RealRep.IsCoordinates.exists_isIrreducibleSubspace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.exists_isIrreducibleSubspace

/--
info: 'TopComb.RealRep.IsCoordinates.mem_kernelSum_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.mem_kernelSum_iff

/--
info: 'TopComb.RealRep.IsCoordinates.kernelSum_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.kernelSum_univ

/--
info: 'TopComb.RealRep.IsCoordinates.mem_kernelSum_Ici_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.mem_kernelSum_Ici_iff

/--
info: 'TopComb.RealRep.IsCoordinates.inner_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.IsCoordinates.inner_eq_zero

/--
info: 'TopComb.RealRep.exists_isCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.exists_isCoordinates

/--
info: 'TopComb.RealRep.exists_sum_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.exists_sum_isometry

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_join

/--
info: 'TopComb.RealRep.finrank_kernelSum_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.finrank_kernelSum_union

/--
info: 'TopComb.RealRep.kernelSum_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.kernelSum_empty

/--
info: 'TopComb.RealRep.isEmpty_sumSphere_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.isEmpty_sumSphere_empty

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_kernelSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_kernelSum

/--
info: 'TopComb.RealRep.finrank_kernelSum_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.finrank_kernelSum_eq

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_univ

/--
info: 'TopComb.RealRep.gHomotopyEquivalent_of_kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.gHomotopyEquivalent_of_kernelPart

/--
info: 'TopComb.RealRep.nonempty_fixedPoints_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.nonempty_fixedPoints_homeomorph

/--
info: 'TopComb.RealRep.finrank_kernelPart_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RealRep.finrank_kernelPart_eq
